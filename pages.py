"""Emit ordinary Lean 4 source from proposed price digits. The generator
and its data are outside the trust boundary. Route.lean proves coverage of
the full 9x9x13 lattice (including the clipped representatives) for any Book.
Standard library only; no engine or tablebase is needed."""
from pathlib import Path
from itertools import product
import sys, zlib

root=Path(__file__).resolve().parent
N=13**2*17**2
zones=[(a,d,g) for a,d,g in product(range(9),range(9),range(13))
       if a==8 or d==8 or g==12 or a+d+g>=12]
assert len(zones)==729
def values(p):
    data=zlib.decompress((root/f'prices{p}.z').read_bytes())
    if len(data)!=N*len(zones): raise ValueError('bad digit count')
    return {z:memoryview(data)[i*N:(i+1)*N] for i,z in enumerate(zones)}
def pack11(digits):
    raw=bytearray()
    end=len(digits)//8*8
    for n in range(0,end,8):
        a,b,c,d,e,f,g,h=digits[n:n+8]
        q=a+(b<<11)+(c<<22)+(d<<33)+(e<<44)+(f<<55)+(g<<66)+(h<<77)
        raw.extend(q.to_bytes(11,'little'))
    q=0
    for d in reversed(digits[end:]): q=q*2048+d
    raw.extend(q.to_bytes((q.bit_length()+7)//8,'little'))
    return int.from_bytes(raw,'little')
def expr(q,bits=0):
    if not bits or q.bit_length()<=bits:
        return f'0x{q:x}'
    sh=((q.bit_length()-1)//bits+1)//2*bits
    return '('+expr(q&((1<<sh)-1),bits)+' ||| ('+expr(q>>sh,bits)+f' <<< {sh}))'
def table(cases,var,default='0'):
    s=default
    for n in reversed(range(max(cases)+1)):
        s=f'Nat.casesOn {var} ({cases.get(n,default)}) (fun {var} => {s})'
    return s
def book(p,blocks,name,bits=0):
    lines=['import Audit','namespace H2Proof.Lantern','set_option maxRecDepth 8000','set_option linter.unusedVariables false']
    group={}
    memo={}
    for (a,d,g),v in sorted(blocks.items()):
        key=bytes(v)
        if key not in memo:
            ident=f'{name}Z{a}_{d}_{g}'
            memo[key]=ident
            lines.append(f'noncomputable def {ident} : ℕ := {expr(pack11(v),bits)}')
        group.setdefault(a,{}).setdefault(d,{})[g]=memo[key]
    top={}
    for a,cols in group.items():
        row={}
        for d,gs in cols.items():
            ident=f'{name}R{a}_{d}'
            row[d]=f'{ident} g'
            lines.append(f'noncomputable def {ident} (g : ℕ) : ℕ := '+table(gs,'g'))
        ident=f'{name}A{a}'
        lines.append(f'noncomputable def {ident} (d g : ℕ) : ℕ := '+table(row,'d'))
        top[a]=f'{ident} d g'
    lines.append(f'noncomputable def {name} (a d g : ℕ) : ℕ := '+table(top,'a'))
    lines.append('end H2Proof.Lantern')
    return '\n'.join(lines)+'\n'
def save(mod,s):
    f=root/'_build'/(mod+'.lean')
    f.write_text(s,encoding='utf8',newline='\n')
    print(f'{mod} {f.stat().st_size} bytes')

def merge(names):
    if len(names)==1:return names[0]
    m=len(names)//2
    return f'(merge {merge(names[:m])} {merge(names[m:])})'
def cover(p,tag):
    lines=[f'import Pages{p}', 'import Route', 'namespace H2Proof.Lantern',
           'set_option maxHeartbeats 90000000', 'set_option maxRecDepth 30000']
    # The second parity is also a lower-memory scheduling example.
    if p==1:lines.append('set_option Elab.async false')
    blocks=[]
    lo=0
    while lo<1053:
        # Bound transient workspace, even in multi-representative zones.
        length=4 if lo<936 else 3
        hi=min(lo+length,1053)
        first=f'local{p}_{lo}'
        lines.append(f'theorem {first} : checkSpan {p} {tag} {lo} {hi-lo} = 0 := by decide +kernel')
        blocks.append(f'(checked {first})')
        lo=hi
    lines.extend([f'theorem cover{p} : Covered {p} {tag} 0 1053 :=', '  '+merge(blocks),
       f'theorem witness{p} : ∃ C : HelmCert {p}, ValidHelmCert {p} C := exists_certificate cover{p}',
       f'#check witness{p}', f'#print axioms witness{p}', 'end H2Proof.Lantern',''])
    return '\n'.join(lines)

if __name__=='__main__':
    p=int(sys.argv[1])
    assert p in (0,1)
    (root/'_build').mkdir(exist_ok=True)
    name=f'book{p}'
    save(f'Pages{p}',book(p,values(p),name,8192))
    save(f'Cover{p}',cover(p,name))
