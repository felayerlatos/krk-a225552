# Lantern: checking a size-independent KRK upper certificate

This is a guide to the proof terms, not a replacement for checking them. Coordinates run from 0 to n−1. White moves first. Capturing the rook or giving stalemate is **not** a White win. Length counts White moves, with no fifty-move cutoff. See `Rules.lean`.

## The number to prove

Write n = 2s + 1 + p, where p ∈ {0,1} and s ≥ 12. Write K = 2 + 5p, C = ⌊(11s+K)/3⌋. Then

    T(n) = 2n − 3 + ⌊(n+1)/2⌋ − ⌊n/6⌋
         = s + C.

The lower argument is in `Long.lean` (Prism). Put White's king at the origin, the rook at (s−1,s−1), and Black's king at (s,s). The rook is hanging. White must address this, and Black can choose a central seat until White reaches the local region. A phase invariant accounts for a tempo that a distance-to-centre bound alone misses. A packed defensive certificate then rules out a win within T−1. The independent original H1 proof also establishes winnability and an interpolation result. With the new upper bound, the explicit starting position itself attains T. We do not need to infer that fact from interpolation.

For the upper bound we prove a stronger statement than the reduction requires: **every legal start** can force mate within T. This is not an equality between two heuristics: it is a bound on the original inductively defined Win predicate.

## From an unbounded board to a finite local problem

1. **March and pursuit** (`Flee.lean`, `Outer.lean`). Let D be Chebyshev distance from the white king to the central square or central 2×2 box. Initially D ≤ s. March costs at most C+D. A rook rescue consumes a move; it has to procure a better subsequent bound. On reaching the centre with a distant enemy king, pursue, staying off the boundary. The coordinate invariants before and after a further rook rescue have different thresholds. A handoff is available at distance at most 4. The nine bounds in InnerOracle include the side condition that prevents wrongly granting a spare move for an arbitrary edge rook.
2. **Fold** (`Symmetry.lean`, `HelmSound.lean`). By a dihedral symmetry put Black at (a,a+d), with a,d ≥ 0 and g=s−a−d ≥ 0. Keep Black's actual potential 11a+3d. For table lookup clip (a,d,g) to (8,8,12) coordinatewise. The 729 valid triples per p include every saturation case. White king offsets u are exact in [−6,6]². Each rook coordinate r is exact through 6, clipped with sign at 7, or a known far edge at 8. An unknown clipped rook may stay clipped or come back into range: both possibilities must work. After every Black reply the orientation is recomputed and a known edge can become exact again.
3. **Ranks**. A price P ≤ 160 offers a win in ⌊(11a+3d+P)/3⌋ White moves. A dearer price offers nothing. For a White action the checker must simultaneously cover all representatives of the saturated coordinates and every legal Black reply and rook re-encoding. If no Black reply exists the position must be check. A reply that captures the rook invalidates the action. In the unsaturated a case, common rounding is available; at a=8 the child price plus 3 plus the change in potential must not exceed the parent price without rounding. The representative lemma preserves these transitions for all n. Entry inequalities guarantee a sufficiently cheap price for every required handoff.
4. **Quantifiers**. The action is chosen before any Black response, not after seeing one. The largest price across replies is pulled back to each White target square. A different action may be chosen for every starting state but must work for *all* of its replies. See `Reply.cost_ok`, `Choose.choose`, and the matching `Audit.Contract` (file names, in namespace H2Proof.Lantern).

## Kernel reflection instead of scalar enumeration

For fixed p and zone, pack the 13×13×17×17 possible offset tuples into **one natural number with 48,841 lanes**. Each lane has 11 bits: 9 payload bits, one gap and a comparison flag. None of this depends on machine endianness in the kernel.

- `Bead.lean` proves column extraction, no carry for the additions and scalar products used here, a comparison, a selector and a maximum. For x,y in [0,511], bit 10 of x + (511−y) + 513 tests x ≥ y. The largest sum is 1535 < 2048. The gap makes isolation of lanes a theorem rather than an assumption.
- `Lattice.lean` and `Light.lean` build geometric masks. `PrismMap.lean` and `Drift.lean` reindex the prices under flips, transpose, displacements, clipping and known-edge reentry. `Meter.lean` decodes a price plus 21: for a < 8 it is 3·(digit mod 64) + a mod 3, otherwise digit mod 256. The congruence at a < 8 is what justifies two spare thirds; saturation has no such credit.
- `Reply.lean` computes the cost after White; `Choose.lean` checks affordable legal displacements. The comparisons include the two king blockers and disallow null motions of an uncertain rook. `Center.lean` and `Landing.lean` certify the entry masks. `Audit.lean` proves that a zero error mask everywhere gives an actual HelmCert via classical choice. It imports the original ValidHelmCert rather than assuming a checker agrees with it.
- `Route.lean` proves coverage by indexing the whole 9×9×13 rectangle, including all boundary triples. Only invalid triples are skipped. For each parity the generator emits 273 small kernel reductions covering all 1,053 indices, then joins adjacent intervals. Omitting a live index would leave a missing proof, not a shorter certificate.

The data files carry prices, **not** trusted truth values. Python is a convenient way to print ordinary numerical Lean declarations. Each closure and entry computation is performed by `decide +kernel`; there is no foreign oracle in the theorems. Inspect the generated `_build/Cover0.lean` and `_build/Cover1.lean`. The program that discovered the prices and the external C++ verifier are not required to check the result.

## Reading the result

`Upper.lean` obtains the two witnesses, applies H2_of_validHelmCert and discharges H2. `Exact.lean` combines H1 and H2 with the least-element and supremum definitions; it also exhibits the hard start directly. `Tempo.lean` uses only two defensive price bits plus the upper oracle to separate two edge-rook positions in an infinite family. The executable examples in `play/` are independent illustrations, not formally extracted programs.
