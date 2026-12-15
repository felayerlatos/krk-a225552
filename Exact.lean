import Upper
import Long

/-! Longest king and rook versus king mate, in White moves.
The two bounds share the same Start and Win, defined once in Rules.lean.
No identification between two different models of chess is postulated. -/
namespace OMA.S_oeis_a225552

/-- An explicit extremal start: W at one corner, R and B on the
diagonal immediately next to each other. No interpolation is needed. -/
theorem hard_start (n : ℕ) (hn : 24 < n) :
    let s : ℤ := ((n-1)/2 : ℕ)
    let L := 2 * n - 3 + (n + 1) / 2 - n / 6
    Start n (0,0) (s-1,s-1) (s,s) ∧
      Win n L (0,0) (s-1,s-1) (s,s) ∧
      ¬ Win n (L-1) (0,0) (s-1,s-1) (s,s) := by
  obtain ⟨legal,_,slow⟩ := KQKLab.Prism.slow (n := n) hn
  exact ⟨legal,H2Proof.allStarts n hn _ _ _ legal,slow⟩

theorem exact_nat (n : ℕ) (hn : 24 < n) :
    a n = 2 * n - 3 + (n + 1) / 2 - n / 6 := by
  let L : ℕ := 2 * n - 3 + (n + 1) / 2 - n / 6
  let S : Set ℕ := {k | ∃ w q b, Start n w q b ∧ IsLeast {j | Win n j w q b} k}
  obtain ⟨w,q,b,st,yes,no⟩ := OMA.solution n hn
  have member : L ∈ S := by
    refine ⟨w,q,b,st,yes,?_⟩
    intro j won
    by_contra tooShort
    have lt : j ≤ L-1 := by omega
    exact no (H2Proof.win_mono won lt)
  have top : ∀ k ∈ S, k ≤ L := by
    rintro k ⟨x,y,z,start,least⟩
    exact least.2 (H2Proof.allStarts n hn x y z start)
  exact le_antisymm (csSup_le ⟨L,member⟩ top) (le_csSup ⟨L,top⟩ member)

theorem main : ∀ n : ℕ, 24 < n → (a n : ℤ) = 2 * n - 3 + (((n + 1) / 2 : ℕ) : ℤ) - ((n / 6 : ℕ) : ℤ) := by
  intro n hn
  rw [exact_nat n hn]
  omega

example : a 25 = 56 := by rw [exact_nat 25 (by decide)]
example : a 30 = 67 := by rw [exact_nat 30 (by decide)]
example : a 75 = 173 := by rw [exact_nat 75 (by decide)]
example : a 1000 = 2331 := by rw [exact_nat 1000 (by decide)]
#check hard_start
#print axioms hard_start
#check exact_nat
#print axioms exact_nat
#check main
#print axioms main
end OMA.S_oeis_a225552
