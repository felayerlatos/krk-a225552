# A225552: King and rook versus king

A Lean 4 proof of the exact worst-case number of White moves to force mate on an $n\times n$ board. For every $n\ge25$,

$$a(n)=2n-3+\left\lfloor\frac{n+1}{2}\right\rfloor-\left\lfloor\frac n6\right\rfloor.$$

Thus $a(25)=56$, $a(30)=67$, $a(75)=173$, and $a(1000)=2331$. The result counts White moves, including mate. White moves first, Black is not already in check in a legal start, and neither stalemate nor loss of the rook is a White win. The model does not use a fifty-move cutoff.

**Read first:** [English proof guide](Method.md) · [Final Lean theorem](Exact.lean) · [Chess rules](Rules.lean) · [Lean verification record](evidence/kernel.log)

## How the bounds meet

- **Lower bound:** With zero-based coordinates and $s=\lfloor(n-1)/2\rfloor$, put the white king at $(0,0)$, the rook at $(s-1,s-1)$, and the black king at $(s,s)$. [Long.lean](Long.lean) checks a defensive strategy that prevents mate in one move fewer than the formula. The defense tracks the tempo spent rescuing the rook and then hands off to a finite local certificate.
- **Upper bound:** [Upper.lean](Upper.lean) proves that **every legal start** reaches mate within the formula, without assuming beforehand that it is winnable. The white king approaches the center and pursues; near contact, symmetry and bounded local coordinates reduce the remaining checks to two finite price tables, one for each board parity. The same chosen White move must work against every legal Black reply.
- **Equality:** [Exact.lean](Exact.lean) combines the two bounds in the same game model and shows that the starting position above attains the bound. The final declaration is `OMA.S_oeis_a225552.main`.

## Reproduce the checks

Clone the repository. With Python 3.11+, elan/Lake, and the toolchain pinned by [lean-toolchain](lean-toolchain), run the following in the repository root. [lakefile.toml](lakefile.toml) pins the Mathlib revision.

```sh
lake update
lake exe cache get
lake env python -I -B -u verify.py
```

The proof sources are browsable here. The two `prices*.z` files are individual numeric certificate inputs needed to rebuild, not downloadable bundles of the source. The generator emits about 160 MB of Lean source under `_build/`; allow additional disk space and memory for compilation. The generated files contain the table data and `decide +kernel` obligations. Python does not supply an axiom or certify the tables. See [SHA256SUMS](SHA256SUMS) for the inputs and the [recorded build details](evidence/summary.json) for measured resource use.

**Verification status:** The included Windows Lean 4.33.1 transcript records successful lower, upper, and final checks. The final theorem's reported axioms are `propext`, `Classical.choice`, and `Quot.sound`. This is the full local proof, not a verdict from Left to Solve. Its [H1 submission](https://github.com/lefttosolve2/open-math-agents/pull/293939) is separate.

## Problem and attribution

[OEIS A225552](https://oeis.org/A225552) · [Left to Solve statement](https://github.com/lefttosolve2/open-math-agents/blob/main/statements/oeis-a225552.lean) · [H1/H2 reduction](https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/oeis-a225552.R1.lean)

The Lean rules and reduction follow the public formalization credited to Sudharsan Rajendiran and mbilenko03, respectively. Their upstream [notice](third_party/open-math-agents/NOTICE) and [license](third_party/open-math-agents/LICENSE) are retained. This proof was developed with AI assistance. Dexiu Zhang maintains the repository and does not claim mathematical credit.
