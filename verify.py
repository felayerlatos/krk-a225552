"""Rebuild the Lean proof. Default: run all stages in a Lake environment.
The Python code writes ordinary .lean files. It cannot assert any theorem."""
from pathlib import Path
import argparse,hashlib,os,shutil,subprocess,time,sys,json
from datetime import datetime,timezone
ROOT=Path(__file__).resolve().parent
OUT=ROOT/'_build'
CORE='Rules Symmetry Flee Outer HelmSound Bead Lattice Light PrismMap Drift Meter Reply Choose Center Landing Audit Route'.split()
def stamp(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()
def peak_mib(proc):
    if sys.platform!='win32':return None
    import ctypes
    class PMC(ctypes.Structure):
        _fields_=[('cb',ctypes.c_ulong),('faults',ctypes.c_ulong),('peak',ctypes.c_size_t),('rest',ctypes.c_size_t*8)]
    x=PMC();x.cb=ctypes.sizeof(x)
    if not ctypes.windll.psapi.GetProcessMemoryInfo(ctypes.c_void_p(int(proc._handle)),ctypes.byref(x),x.cb):
        return None
    return x.peak>>20
def run():
    sys.stdout.reconfigure(encoding='utf-8')
    cli=argparse.ArgumentParser(description=__doc__)
    cli.add_argument('--formal',type=Path,help='Reuse a local Lean 4.33.1 Windows runtime and .lake/packages; no project oleans.')
    cli.add_argument('-j',type=int,default=4,help='lean worker threads; Long uses one')
    cli.add_argument('stages',nargs='*',help='optional ordered subset: core 0 1 upper lower exact tempo')
    args=cli.parse_args()
    OUT.mkdir(exist_ok=True)
    if args.formal:
        formal=args.formal.resolve()
        exe=formal/'.runtime/lean-4.33.1-windows/bin/lean.exe'
        paths=[OUT]+sorted((formal/'.lake/packages').glob('*/.lake/build/lib/lean'))
    else:
        exe=shutil.which('lean')
        if not exe: cli.error('Run inside a matching Lean 4.33.1/Mathlib environment.')
        paths=[OUT,*[Path(x).resolve() for x in os.environ.get('LEAN_PATH','').split(os.pathsep) if x]]
    env={**os.environ,'LEAN_PATH':os.pathsep.join(map(str,paths))}
    version=subprocess.check_output([exe,'--version'],cwd=ROOT,env=env).decode().strip()
    print(version,flush=True)
    def check(mod,folder=ROOT):
        j=1 if mod=='Long' else args.j
        src=folder/(mod+'.lean')
        obj=OUT/(mod+'.olean')
        start=datetime.now(timezone.utc).isoformat()
        t=time.monotonic()
        log=OUT/(mod+'.log')
        print(f'{mod}: checking ({src.stat().st_size:,} bytes, j={j})',flush=True)
        # Cover1 has this directive in the file. On the identical Cover0
        # source, avoiding concurrent kernel jobs reduced peak WS by 85%.
        opts=['-DElab.async=false'] if mod=='Cover0' else []
        cmd=[str(exe),'-j',str(j),'-s','32768',*opts,'-o',str(obj),src.name]
        with log.open('wb') as f:
            proc=subprocess.Popen(cmd,cwd=folder,env=env,stdout=f,stderr=subprocess.STDOUT)
            rc=proc.wait()
            peak=peak_mib(proc)
        dt=round(time.monotonic()-t,3)
        info=dict(module=mod,version=version,threads=j,start=start,exit=rc,seconds=dt,peakMiB=peak,
                  sha256=stamp(src),logsha256=stamp(log))
        if opts:info['option']=opts[0]
        (OUT/(mod+'.json')).write_text(json.dumps(info,indent=2)+'\n',encoding='utf8')
        result=log.read_text(encoding='utf8',errors='replace')
        if result:print(result[:8500],end='',flush=True)
        print(f'{mod}: exit={rc} seconds={dt} peak_MiB={peak}',flush=True)
        if rc or 'sorryAx' in result:sys.exit(1)
    for task in args.stages or ['core','0','1','upper','lower','exact','tempo']:
        if task=='core':
            for name in CORE:check(name)
        elif task in ['0','1']:
            subprocess.run([sys.executable,'-X','utf8','-I','-B',str(ROOT/'pages.py'),task],cwd=ROOT,check=True)
            check('Pages'+task,OUT)
            check('Cover'+task,OUT)
        elif task in ['upper','lower','exact','tempo']:
            check({'upper':'Upper','lower':'Long','exact':'Exact','tempo':'Tempo'}[task])
        else:
            cli.error('Unknown stage: '+task)
if __name__=='__main__':
    run()
