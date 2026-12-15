import Audit
namespace H2Proof.Lantern
set_option maxHeartbeats 2500000
set_option maxRecDepth 6000
open OMA.S_oeis_a225552

/-! A deterministic cover of every zone. Skipped rectangular slots are
exactly the complement of validZone within 9 × 9 × 13. -/
def visit (p : ℕ) (B : Book) (i : ℕ) :=
  let a := i / 117
  let d := (i / 13) % 9
  let g := i % 13
  if a=8 ∨ d=8 ∨ g=12 ∨ 12≤a+d+g then audit p B a d g else 0

def checkSpan (p : ℕ) (B : Book) (lo : ℕ) : ℕ → ℕ
  | 0 => 0
  | k+1 => visit p B (lo+k) ||| checkSpan p B lo k

def Covered (p : ℕ) (B : Book) (lo hi : ℕ) : Prop :=
  ∀ i, lo≤i → i<hi → visit p B i=0

variable {p lo mid hi k : ℕ} {B : Book}

theorem checked (c : checkSpan p B lo k = 0) : Covered p B lo (lo+k) := by
  induction k with
  | zero => intro i h1 h2;omega
  | succ k ih =>
    rw [checkSpan,Nat.or_eq_zero_iff] at c
    intro i h1 h2
    by_cases edge : i=lo+k
    · rw [edge];exact c.1
    exact ih c.2 i h1 (by omega)

theorem merge (x : Covered p B lo mid) (y : Covered p B mid hi) :
    Covered p B lo hi := by
  intro i h1 h2
  by_cases m : i<mid
  · exact x i h1 m
  exact y i (by omega) h2

theorem finish (cover : Covered p B 0 1053) : Passed p B := by
  intro a d g h
  obtain ⟨ha,hd,hg,adg⟩ := h
  let i := 117*a+13*d+g
  have h0 : i/117=a := by unfold i;omega
  have h1 : (i/13)%9=d := by unfold i;omega
  have h2 : i%13=g := by unfold i;omega
  have c := cover i (by omega) (by unfold i;omega)
  simp only [visit,h0,h1,h2,if_pos adg] at c
  exact c

theorem exists_certificate (cover : Covered p B 0 1053) : ∃ C : HelmCert p, ValidHelmCert p C :=
  certificate (finish cover)

#print axioms exists_certificate
end H2Proof.Lantern
