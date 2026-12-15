import Center
namespace H2Proof.Lantern
set_option maxHeartbeats 2500000
set_option maxRecDepth 6000
open OMA.S_oeis_a225552

/-! All entry conditions of ValidHelmCert, without relaxing SameSide. -/
def allowance (p d g k : ℕ) := 21 + (if p=0 then 2 else 7) + 8*d + 11*g - k
def save (p : ℕ) (B : Book) (a d g k : ℕ) :=
  geq (plus (tile (allowance p d g k)) (times3 (distance p d g))) (pre B a d g)
def spend (p : ℕ) (B : Book) (a d g k : ℕ) :=
  geq (tile (allowance p d g k)) (plus (pre B a d g) (times3 (distance p d g)))

def landing (p : ℕ) (B : Book) (a d g : ℕ) :=
  let e := edge a d
  let b : ℤ := (d:ℤ)+g
  let w := zeroW p d g
  let low := save p B a d g
  let high := spend p B a d g
  let out := outBy p d g
  payable B a d g &&&
  (low 0 &&&
  (need (e &&& (w ||| found (2≤b))) (low 3) &&&
  (need (e &&& (found (b≤1) &&& assist p d g)) (low 3) &&&
  (need (found (3≤b)) (low 6) &&&
  (need (w &&& (e &&& found (2≤b))) (low 6) &&&
  (need (found (4≤b)) (low 9) &&&
  (need (e &&& out 3) (high 9) &&&
  (need (found (p=1) &&& (e &&& (out 2 &&& (found (4≤b) ||| common p d g)))) (high 6) &&&
  (need (found (p=1) &&& (e &&& (found (6≤b) &&& out 2))) (high 9) &&&
   need (e &&& (found (6≤b) &&& out 3)) (high 12))))))))))

variable {u r : Pt} {a d g k : ℕ}
theorem allowance_eq (hz : validZone a d g) (hk : k≤12) (p : ℕ) :
    allowance p d g k < 512 ∧ (allowance p d g k:ℤ) =
      21 + (if p=0 then 2 else 7) + 8*(d:ℤ) + 11*g - k ∧ allowance p d g k ≤ 224 := by
  unfold validZone at hz;unfold allowance;split <;> omega

theorem lit_save (h : Box u r) (hz : validZone a d g) (p : ℕ) (B : Book) (hk : k≤12) :
    lit (save p B a d g k) (idx u r) ↔
    price B a d g u r - 8*(d:ℤ) - 11*g - 3*center p d g u ≤ (if p=0 then 2 else 7) - k := by
  have ⟨small,e,cap⟩ := allowance_eq hz hk p
  have := center_range h hz p
  have := cell_distance h hz p
  have init := tile_cell (pos h) small
  have times := cell_times3 (pos h) (show cell (distance p d g) (idx u r)*3<512 by omega)
  rw [save,lit_geq (pos h),cell_plus (pos h) (by omega),init,times,price];omega

theorem lit_spend (h : Box u r) (hz : validZone a d g) (p : ℕ) (B : Book) (hk : k≤12) :
    lit (spend p B a d g k) (idx u r) ↔
    price B a d g u r - 8*(d:ℤ) - 11*g + 3*center p d g u ≤ (if p=0 then 2 else 7) - k := by
  have ⟨small,e,cap⟩ := allowance_eq hz hk p
  have := center_range h hz p
  have := cell_distance h hz p
  have := pre_lim (pos h) B a d g
  have times := cell_times3 (pos h) (show cell (distance p d g) (idx u r)*3<512 by omega)
  rw [spend,lit_geq (pos h),cell_plus (pos h) (by omega),tile_cell (pos h) small,times,price];omega

def Entry (par : ℕ) (B : Book) (za zd zg : ℕ) (u r : Pt) : Prop :=
    let P := price B za zd zg u r
    let Kp : ℤ := if par = 0 then 2 else 7
    let dcB : ℤ := (zd : ℤ) + (zg : ℤ)
    let dcW : ℤ := max (max 0 (max (dcB - u.1) (u.1 - dcB - par)))
                       (max 0 (max ((zg : ℤ) - u.2) (u.2 - (zg : ℤ) - par)))
    let onE : Prop := |r.1| = 8 ∨ |r.2| = 8 ∨ (za ≤ 7 ∧ r.1 + (za : ℤ) = 0) ∨ (za + zd ≤ 7 ∧ r.2 + ((za + zd : ℕ) : ℤ) = 0)
    P ≤ 160 ∧
    P - 8 * (zd : ℤ) - 11 * (zg : ℤ) - 3 * dcW ≤ Kp ∧
    ((onE ∧ (dcW = 0 ∨ 2 ≤ dcB)) → P - 8 * (zd : ℤ) - 11 * (zg : ℤ) - 3 * dcW ≤ Kp - 3) ∧
    ((onE ∧ dcB ≤ 1 ∧
      ((u.1 > dcB + par ∧ r.1 ≤ -(if dcB = 0 then 6 else 5)) ∨
       (u.1 < dcB ∧ r.1 ≥ (if dcB = 0 then 6 else 5)) ∨
       (u.2 > (zg : ℤ) + par ∧ r.2 ≤ -(if dcB = 0 then 6 else 5)) ∨
       (u.2 < (zg : ℤ) ∧ r.2 ≥ (if dcB = 0 then 6 else 5)))) →
      P - 8 * (zd : ℤ) - 11 * (zg : ℤ) - 3 * dcW ≤ Kp - 3) ∧
    (3 ≤ dcB → P - 8 * (zd : ℤ) - 11 * (zg : ℤ) - 3 * dcW ≤ Kp - 6) ∧
    ((dcW = 0 ∧ onE ∧ 2 ≤ dcB) → P - 8 * (zd : ℤ) - 11 * (zg : ℤ) ≤ Kp - 6) ∧
    (4 ≤ dcB → P - 8 * (zd : ℤ) - 11 * (zg : ℤ) - 3 * dcW ≤ Kp - 9) ∧
    ((onE ∧ dcW + 3 ≤ dcB) → P - 8 * (zd : ℤ) - 11 * (zg : ℤ) + 3 * dcW ≤ Kp - 9) ∧
    ((par = 1 ∧ onE ∧ dcW + 2 ≤ dcB ∧ (4 ≤ dcB ∨ (u.1 ≤ dcB + par ∧ u.2 ≤ (zg : ℤ) + par))) →
      P - 8 * (zd : ℤ) - 11 * (zg : ℤ) + 3 * dcW ≤ Kp - 6) ∧
    ((par = 1 ∧ onE ∧ 6 ≤ dcB ∧ dcW + 2 ≤ dcB) →
      P - 8 * (zd : ℤ) - 11 * (zg : ℤ) + 3 * dcW ≤ Kp - 9) ∧
    ((onE ∧ 6 ≤ dcB ∧ dcW + 3 ≤ dcB) →
      P - 8 * (zd : ℤ) - 11 * (zg : ℤ) + 3 * dcW ≤ Kp - 12)

theorem entry_of_landing (h : Box u r) (hz : validZone a d g) (p : ℕ) (B : Book)
    (mark : lit (landing p B a d g) (idx u r)) : Entry p B a d g u r := by
  simp only [landing,lit_and,lit_or,lit_need (pos h),lit_found (pos h),pay_ok h,
    lit_edge h,lit_assist h,lit_common h,lit_zero h hz,
    lit_out h hz p (show 2≤3 by decide),lit_out h hz p (show 3≤3 by decide),
    lit_save h hz p B (show 0≤12 by decide),lit_save h hz p B (show 3≤12 by decide),
    lit_save h hz p B (show 6≤12 by decide),lit_save h hz p B (show 9≤12 by decide),
    lit_spend h hz p B (show 6≤12 by decide),lit_spend h hz p B (show 9≤12 by decide),
    lit_spend h hz p B (show 12≤12 by decide),Nat.cast_ofNat,Nat.cast_zero,sub_zero] at mark
  obtain ⟨q0,q1,q2,q3,q4,q5,q6,q7,q8,q9,q10⟩ := mark
  refine ⟨q0,q1,q2,q3,q4,?_,q6,q7,q8,q9,q10⟩
  intro e
  have w : center p d g u=0 := e.1
  have r5 := q5 e
  rw [w,mul_zero,sub_zero] at r5
  exact r5

#print axioms entry_of_landing
end H2Proof.Lantern
