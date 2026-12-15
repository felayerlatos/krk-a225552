import Cover0
import Cover1

open OMA.S_oeis_a225552
namespace H2Proof

/-- No hypothesis about prior winnability. -/
theorem allStarts (n : ℕ) (hn : 25 ≤ n) (w q b : Pt) (st : Start n w q b) :
    Win n (T n) w q b := by
  have H : ∃ C : HelmCert (parP n), ValidHelmCert (parP n) C := by
    have split : parP n = 0 ∨ parP n = 1 := by unfold parP;omega
    rcases split with e|e
    · rw [e];exact Lantern.witness0
    rw [e];exact Lantern.witness1
  obtain ⟨C,valid⟩ := H
  exact H2_of_validHelmCert n hn C valid w q b st

end H2Proof

namespace OMA.R_oeis_a225552_R1
/-- The H2 reduction target, in the same chess vocabulary as H1. -/
def H2 : Prop := ∀ n : ℕ, 24 < n → ∀ wk q bk, Start n wk q bk →
  ∀ k, Win n k wk q bk → Win n (2 * n - 3 + (n + 1) / 2 - n / 6) wk q bk

theorem upper : H2 := by
  intro n hn wk q bk st _ _
  exact H2Proof.allStarts n hn wk q bk st
end OMA.R_oeis_a225552_R1

#check H2Proof.allStarts
#print axioms H2Proof.allStarts
#check OMA.R_oeis_a225552_R1.upper
#print axioms OMA.R_oeis_a225552_R1.upper
