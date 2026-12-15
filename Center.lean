import Choose
namespace H2Proof.Lantern
set_option maxHeartbeats 2500000
set_option maxRecDepth 6000
open OMA.S_oeis_a225552

/-! Entry masks: king offset from the centre, edge rook, useful ray. -/
open Axis
variable {a d g p i : ℕ} {u r : Pt}

def gap (v x : ℤ) (p : ℕ) := max 0 (max (x-v) (v-x-p))
def center (p d g : ℕ) (u : Pt) :=
  max (gap u.1 ((d:ℤ)+g) p) (gap u.2 g p)
def paint (j : Axis) (x : ℤ) (p : ℕ) :=
  selectAt j fun v => tile (gap v x p).toNat
def distance (p d g : ℕ) :=
  biggest (paint ux ((d:ℤ)+g) p) (paint uy g p)

theorem gap_range {v x : ℤ} (hv : -6≤v ∧ v≤6) (hx : 0≤x ∧ x≤20) (p : ℕ) :
    0 ≤ gap v x p ∧ gap v x p ≤ 26 := by unfold gap;omega
theorem center_range (h : Box u r) (hz : validZone a d g) (p : ℕ) :
    0 ≤ center p d g u ∧ center p d g u ≤ 26 := by
  unfold validZone at hz
  have hx := gap_range (coord_cap h ux) (show 0≤(d:ℤ)+g ∧ (d:ℤ)+g≤20 by omega) p
  have hy := gap_range (coord_cap h uy) (show 0≤(g:ℤ) ∧ (g:ℤ)≤20 by omega) p
  simp only [center,coord] at hx hy ⊢;omega
theorem cell_distance (h : Box u r) (hz : validZone a d g) (p : ℕ) :
    (cell (distance p d g) (idx u r):ℤ) = center p d g u := by
  unfold validZone at hz
  have hx := gap_range (coord_cap h ux) (show 0≤(d:ℤ)+g ∧ (d:ℤ)+g≤20 by omega) p
  have hy := gap_range (coord_cap h uy) (show 0≤(g:ℤ) ∧ (g:ℤ)≤20 by omega) p
  simp only [distance,cell_max (pos h),paint,cell_select h,coord,center] at hx hy ⊢
  rw [tile_cell (pos h) (by omega),tile_cell (pos h) (by omega)];omega

def onE (a d : ℕ) (r : Pt) :=
  |r.1| = 8 ∨ |r.2| = 8 ∨ (a ≤ 7 ∧ r.1 + (a:ℤ) = 0) ∨ (a+d ≤ 7 ∧ r.2 + ((a+d:ℕ):ℤ) = 0)
def edge (a d : ℕ) :=
  (eqC rx 8 ||| eqC rx (-8)) ||| (eqC ry 8 ||| eqC ry (-8)) |||
  (found (a≤7) &&& eqC rx (-(a:ℤ))) ||| (found (a+d≤7) &&& eqC ry (-((a+d:ℕ):ℤ)))

theorem lit_edge (h : Box u r) (a d : ℕ) :
    lit (edge a d) (idx u r) ↔ onE a d r := by
  simp only [edge,lit_or,lit_and,lit_found (pos h),flag_eq h,coord,onE,abs];omega

def helpful (p d g : ℕ) (u r : Pt) :=
  let b := (d:ℤ)+g
  let k : ℤ := if b=0 then 6 else 5
  (u.1>b+p ∧ r.1≤ -k) ∨ (u.1<b ∧ r.1≥k) ∨
  (u.2>(g:ℤ)+p ∧ r.2≤ -k) ∨ (u.2<(g:ℤ) ∧ r.2≥k)
def assist (p d g : ℕ) :=
  let b := (d:ℤ)+g
  let k : ℤ := if b=0 then 6 else 5
  (above ux (b+p) &&& below rx (1-k)) ||| (below ux b &&& above rx (k-1)) |||
  (above uy ((g:ℤ)+p) &&& below ry (1-k)) ||| (below uy g &&& above ry (k-1))

theorem lit_assist (h : Box u r) (p d g : ℕ) :
    lit (assist p d g) (idx u r) ↔ helpful p d g u r := by
  simp only [assist,lit_or,lit_and,flag_lt h,flag_gt h,coord,helpful];omega

def common (p d g : ℕ) := neg (above ux ((d:ℤ)+g+p) ||| above uy ((g:ℤ)+p))
theorem lit_common (h : Box u r) (p d g : ℕ) :
    lit (common p d g) (idx u r) ↔ u.1 ≤ (d:ℤ)+g+p ∧ u.2 ≤ (g:ℤ)+p := by
  simp only [common,lit_neg (pos h),lit_or,flag_gt h,coord];omega

def need (m q : ℕ) := neg m ||| q
theorem lit_need (hi : i<N) (m q : ℕ) :
    lit (need m q) i ↔ (lit m i → lit q i) := by rw [need,lit_or,lit_neg hi];tauto

def outBy (p d g k : ℕ) := geq (tile (d+g)) (bump (distance p d g) k)
theorem lit_out (h : Box u r) (hz : validZone a d g) (p : ℕ) {k : ℕ} (hK : k≤3) :
    lit (outBy p d g k) (idx u r) ↔ center p d g u+k ≤ (d:ℤ)+g := by
  have := center_range h hz p
  have := cell_distance h hz p
  unfold validZone at hz
  rw [outBy,lit_geq (pos h),tile_cell (pos h) (by omega),cell_bump (pos h) (by omega)];omega
def zeroW (p d g : ℕ) := geq (tile 0) (distance p d g)
theorem lit_zero (h : Box u r) (hz : validZone a d g) (p : ℕ) :
    lit (zeroW p d g) (idx u r) ↔ center p d g u = 0 := by
  have := cell_distance h hz p
  rw [zeroW,lit_geq (pos h),tile_cell (pos h) (by decide)];omega
#print axioms cell_distance
end H2Proof.Lantern
