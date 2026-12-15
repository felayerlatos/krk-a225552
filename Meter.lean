import Drift
namespace H2Proof.Lantern
set_option maxHeartbeats 2500000
set_option maxRecDepth 6000
open OMA.S_oeis_a225552

/-! Credits are signed thirds of a White move, offset by 21 in the lanes.
Rows below the saturation boundary store a quotient, so the two spare
thirds in floor comparison are justified by construction. -/
abbrev Book := ℕ → ℕ → ℕ → ℕ
def pre (B : Book) (a d g : ℕ) :=
  if a<8 then bump (times3 (B a d g &&& tile 63)) (a%3) else B a d g &&& tile 255
def price (B : Book) (a d g : ℕ) (u r : Pt) : ℤ :=
  (cell (pre B a d g) (idx u r) : ℤ) - 21
def extra (a : ℕ) : ℕ := if a<8 then 10 else 8
def purse (B : Book) (a d g : ℕ) := bump (pre B a d g) (extra a)
def payable (B : Book) (a d g : ℕ) := geq (tile 181) (pre B a d g)
def solvent (B : Book) (a d g : ℕ) := geq (bump (pre B a d g) (11*a+3*d)) (tile 24)
def fare (B : Book) (a d g : ℕ) (step : ℤ) :=
  let k := (8+step).toNat
  if k≤22 then mux (payable B a d g) (bump (pre B a d g) k) (tile 256) else tile 256

variable {u r : Pt} {i a d g : ℕ} {B : Book}

theorem col_cut (hi : i<N) (b w : ℕ) (hw : w≤9) :
    cell (b &&& tile (2^w-1)) i = col b i % 2^w := by
  have lim := Nat.pow_le_pow_right (show 0<2 by decide) hw
  rw [cell,col_take hi w hw]
  exact Nat.mod_eq_of_lt (lt_of_lt_of_le (Nat.mod_lt _ (Nat.two_pow_pos _)) lim)

theorem pre_low (hi : i<N) (lt : a<8) (B : Book) (d g : ℕ) :
    cell (pre B a d g) i = col (B a d g) i % 64 * 3 + a%3 := by
  have eq : cell (B a d g &&& tile 63) i = col (B a d g) i % 64 := col_cut hi _ 6 (by decide)
  have t := cell_times3 hi (show cell (B a d g &&& tile 63) i*3 < 512 by omega)
  rw [pre,if_pos lt,cell_bump hi (by omega),t,eq]

theorem pre_lim (hi : i<N) (B : Book) (a d g : ℕ) :
    cell (pre B a d g) i ≤ 255 := by
  by_cases t : a<8
  · rw [pre_low hi t];omega
  rw [pre,if_neg t]
  have eq : cell (B a d g &&& tile 255) i = col (B a d g) i % 256 := col_cut hi _ 8 (by decide)
  omega

theorem cell_purse (hi : i<N) (B : Book) (a d g : ℕ) :
    cell (purse B a d g) i = cell (pre B a d g) i + extra a := by
  rw [purse,cell_bump hi]
  have := pre_lim hi B a d g;unfold extra;split <;> omega

theorem pay_ok (h : Box u r) (B : Book) (a d g : ℕ) :
    lit (payable B a d g) (idx u r) ↔ price B a d g u r ≤ 160 := by
  rw [payable,lit_geq (pos h),tile_cell (pos h) (by decide),price];omega
theorem solv_ok (h : Box u r) (B : Book) (hz : validZone a d g) :
    lit (solvent B a d g) (idx u r) ↔ 3 ≤ 11*(a:ℤ)+3*d + price B a d g u r := by
  have := pre_lim (pos h) B a d g
  unfold validZone at hz
  rw [solvent,lit_geq (pos h),tile_cell (pos h) (by decide),cell_bump (pos h) (by omega),price];omega

theorem fare_ok {step : ℤ} {bound : ℕ} (h : Box u r) (lim : bound ≤ 191)
    (paid : cell (fare B a d g step) (idx u r) ≤ bound) :
    price B a d g u r ≤ 160 ∧ price B a d g u r + step + 29 ≤ (bound:ℤ) := by
  have high : cell (tile 256) (idx u r) = 256 := tile_cell (pos h) (by decide)
  unfold fare at paid
  dsimp only at paid
  split at paid
  · rw [cell_mux (pos h)] at paid
    split at paid
    · rename_i yes
      have := pre_lim (pos h) B a d g
      rw [cell_bump (pos h) (by omega)] at paid
      refine ⟨(pay_ok h B a d g).mp yes,?_⟩
      unfold price;omega
    omega
  omega

theorem spare (h : Box u r) (v : price B a d g u r ≤ 160) :
    cell (purse B a d g) (idx u r) ≤ 191 := by
  rw [cell_purse (pos h)];unfold price at v;unfold extra;split <;> omega

theorem buy {x step : ℤ} (h : Box u r)
    (paid : x+step+29 ≤ (cell (purse B a d g) (idx u r):ℤ)) :
    if a<8 then
      (11*(a:ℤ)+3*d+x+step)/3 ≤ (11*(a:ℤ)+3*d+price B a d g u r)/3
    else x+step ≤ price B a d g u r := by
  rw [cell_purse (pos h)] at paid
  unfold price
  split
  · rename_i small
    rw [extra,if_pos small,pre_low (pos h) small] at paid
    rw [pre_low (pos h) small];omega
  rename_i notSmall
  rw [extra,if_neg notSmall] at paid;omega

#print axioms buy
end H2Proof.Lantern
