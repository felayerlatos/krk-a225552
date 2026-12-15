import PrismMap
namespace H2Proof.Lantern
set_option maxHeartbeats 2500000
set_option maxRecDepth 6000
open OMA.S_oeis_a225552

/-! Black displacement: when an unknown distant rook may either stay
clipped or reappear, take the larger price. An actual edge is different. -/
open Axis
variable {u r e : Pt} {a : ℕ} {x y d c : ℤ}

theorem unit_dir (he : e ∈ kingDirs) : |e.1|≤1 ∧ |e.2|≤1 ∧ e≠(0,0) := by
  simp only [kingDirs,List.mem_cons,List.not_mem_nil,or_false] at he
  rcases he with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide

def put (j : Axis) (r : Pt) (z : ℤ) : Pt := match j with
  | rx => (z,r.2) | _ => (r.1,z)
def RA (j : Axis) : Prop := j=rx ∨ j=ry
theorem put_box {j : Axis} (hj : RA j) (h : Box u r) (hx : |x|≤8) :
    Box u (put j r x) := by
  rcases hj with rfl|rfl <;> simp only [Box,put,pnorm,max_le_iff] at h ⊢ <;> tauto
theorem put_loc {j : Axis} (hj : RA j) (x : ℤ) (u r : Pt) :
    ix u r + (stride j:ℤ)*(x-coord j u r) = ix u (put j r x) := by
  rcases hj with rfl|rfl <;> simp only [ix,coord,stride,put,Nat.cast_ofNat,Nat.cast_one] <;> omega

def unwind (j : Axis) (c : ℤ) (a : ℕ) :=
  if c<7 then mux (eqC j (-8)) (readAt a ((stride j:ℤ)*(-c+8))) a else a

theorem unroll_abs (hx : |x|≤8) (hc : 0≤c) : |unroll1 x c| ≤ 8 := by
  unfold unroll1;split_ifs <;> simp only [abs_le] at * <;> omega
theorem cell_unwind {j : Axis} (hj : RA j) (h : Box u r) (hc : 0≤c) (a : ℕ) :
    cell (unwind j c a) (idx u r) =
    cell a (idx u (put j r (unroll1 (coord j u r) c))) := by
  have same : put j r (coord j u r) = r := by rcases hj with rfl|rfl <;> rfl
  have bound : |coord j u r|≤8 := by
    have z := coord_cap h j;rcases hj with rfl|rfl <;> simp only [cap,abs_le] at z ⊢ <;> omega
  have eq : unroll1 (coord j u r) c =
      if c<7 ∧ coord j u r = -8 then -c else coord j u r := by unfold unroll1;split_ifs <;> simp only [abs] at * <;> omega
  rw [eq,unwind]
  split
  · rename_i lt
    rw [cell_mux (pos h)]
    split
    · rename_i hit
      have e := (flag_eq h _ _).mp hit
      rw [if_pos ⟨lt,e⟩]
      apply cell_away h (put_box hj h (by rw [abs_le];omega))
      rw [←put_loc hj,e,show -c- -8= -c+8 by omega]
    rename_i miss
    rw [if_neg (fun z=>miss ((flag_eq h _ _).mpr z.2)),same]
  rename_i hi;rw [if_neg (fun z=>hi z.1),same]
def liftEdge (b : Pt) (a : ℕ) := unwind rx b.1 (unwind ry b.2 a)
theorem cell_edge {b : Pt} (h : Box u r) (hb : 0≤b.1 ∧ 0≤b.2) (a : ℕ) :
    cell (liftEdge b a) (idx u r) =
    cell a (idx u (unroll1 r.1 b.1, unroll1 r.2 b.2)) := by
  have lim : |coord rx u r|≤8 := (max_le_iff.mp h.2).1
  have v := put_box (j:=rx) (Or.inl rfl) h (unroll_abs lim hb.1)
  rw [liftEdge,cell_unwind (Or.inl rfl : RA rx) h hb.1,
      cell_unwind (Or.inr rfl : RA ry) v hb.2]
  rfl

def pull (j : Axis) (d : ℤ) (a : ℕ) :=
  if d=0 then a else
  let b := readAt a ((stride j:ℤ)*(-d))
  mux (narrow j 0 6) b (mux (eqC j (7*d)) (biggest b a) a)

theorem clip_effect (hx : |x|≤8) (hd : |d|≤1) (hy : y ∈ clip1 x d) :
    |y|≤8 ∧ (|x|≤6 → y=x-d) ∧ (6 < |x| → y=x ∨ (x=7*d ∧ y=x-d)) := by
  simp only [abs] at hx hd ⊢
  unfold clip1 at hy
  split_ifs at hy <;> simp only [List.mem_cons,List.not_mem_nil,or_false,trunc7,abs] at *
  · omega
  · have aux : d = -1 ∨ d=0 ∨ d=1 := by omega
    rcases aux with rfl|rfl|rfl <;> simp only [neg_one_mul,one_mul,zero_mul] at * <;> omega
  omega

theorem cell_pull {j : Axis} (hj : RA j) (h : Box u r) (hd : |d|≤1)
    (hy : y ∈ clip1 (coord j u r) d) (a : ℕ) :
    cell a (idx u (put j r y)) ≤ cell (pull j d a) (idx u r) := by
  have hx : |coord j u r|≤8 := by
    have z := coord_cap h j;rcases hj with rfl|rfl <;> simp only [cap,abs_le] at z ⊢ <;> omega
  obtain ⟨lim,inner,outer⟩ := clip_effect hx hd hy
  have fixed (hy : y=coord j u r) : put j r y = r := by rw [hy];rcases hj with rfl|rfl <;> rfl
  have moved (hy : y=coord j u r-d) :
      cell (readAt a ((stride j:ℤ)*(-d))) (idx u r) = cell a (idx u (put j r y)) := by
    apply cell_away h (put_box hj h lim)
    rw [←put_loc hj,hy,show coord j u r-d-coord j u r= -d by omega]
  rw [pull]
  split
  · rw [fixed (by omega)]
  rw [cell_mux (pos h)]
  split
  · rename_i e
    have v := (lit_narrow h _ _ _).mp e
    rw [sub_zero] at v
    rw [moved (inner v)]
  rename_i e
  have v := mt (lit_narrow h _ _ _).mpr e
  rw [sub_zero] at v
  rw [cell_mux (pos h)]
  rcases outer (by omega) with stay|⟨mark,go⟩
  · rw [fixed stay]
    split
    · rw [cell_max (pos h)];exact le_max_right _ _
    exact le_rfl
  rw [if_pos ((flag_eq h _ _).mpr mark),cell_max (pos h),moved go]
  exact le_max_left _ _

def drift (e : Pt) (a : ℕ) :=
  readAt (pull rx e.1 (pull ry e.2 a)) (-(3757*e.1+289*e.2))

theorem cell_drift (h : Box u r) (he : e ∈ kingDirs)
    (hu : pnorm (u.1-e.1,u.2-e.2) ≤ 6)
    (hx : x ∈ clip1 r.1 e.1) (hy : y ∈ clip1 r.2 e.2) (a : ℕ) :
    Box (u.1-e.1,u.2-e.2) (x,y) ∧
    cell a (idx (u.1-e.1,u.2-e.2) (x,y)) ≤ cell (drift e a) (idx u r) := by
  have h' : Box (u.1-e.1,u.2-e.2) r := ⟨hu,h.2⟩
  rw [drift,cell_away h h' _ (by unfold ix;omega)]
  obtain ⟨ex,ey,_⟩ := unit_dir he
  obtain ⟨rx1,ry1⟩ := max_le_iff.mp h.2
  have xx := (clip_effect rx1 ex hx).1
  have yy := (clip_effect ry1 ey hy).1
  have h'' : Box (u.1-e.1,u.2-e.2) (x,r.2) := ⟨hu,max_le xx ry1⟩
  exact ⟨⟨hu,max_le xx yy⟩,le_trans (cell_pull (Or.inr rfl : RA ry) h'' ey hy _)
    (cell_pull (Or.inl rfl : RA rx) h' ex hx _)⟩

#print axioms cell_drift
end H2Proof.Lantern
