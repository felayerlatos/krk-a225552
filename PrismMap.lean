import Light
namespace H2Proof.Lantern
set_option maxHeartbeats 2500000
set_option maxRecDepth 6000
open OMA.S_oeis_a225552

/-! Pull back a packed price sheet through any symmetry in D4. -/
open Axis
variable {u r : Pt} {i a b : ℕ}

def pick {α} (xs : List α) (mark get : α → ℕ) :=
  xs.foldr (fun x y => mux (mark x) (get x) y) 0
theorem cell_pick {α} (hi : i<N) {xs : List α} {mark get : α → ℕ} {x : α}
    (ex : x ∈ xs) (only : ∀ y, lit (mark y) i ↔ y=x) :
    cell (pick xs mark get) i = cell (get x) i := by
  induction xs with
  | nil => simp at ex
  | cons y ys ih =>
    rw [pick,List.foldr_cons,cell_mux hi]
    split
    · rename_i e;rw [(only y).mp e]
    rename_i ne
    apply ih
    rcases List.mem_cons.mp ex with eq|t
    · exact (ne ((only y).mpr eq.symm)).elim
    exact t

def selectAt (j : Axis) (f : ℤ → ℕ) :=
  pick (rangeZ (-cap j) (cap j)) (eqC j) f

theorem cell_select (h : Box u r) (j : Axis) (f : ℤ → ℕ) :
    cell (selectAt j f) (idx u r) = cell (f (coord j u r)) (idx u r) := by
  apply cell_pick (pos h) (mem_rangeZ.mpr (coord_cap h j))
  intro y;rw [flag_eq h,eq_comm]

def mirror (j : Axis) (a : ℕ) :=
  selectAt j fun z => readAt a (-(2*(stride j:ℤ))*z)
def diag (j k : Axis) (d : ℤ) :=
  anyOf (rangeZ (-cap j) (cap j)) fun x => eqC j x &&& eqC k (x+d)
theorem lit_diag (h : Box u r) (j k : Axis) (d : ℤ) :
    lit (diag j k d) (idx u r) ↔ d = coord k u r-coord j u r := by
  rw [diag,lit_any]
  simp only [lit_and,flag_eq h]
  constructor
  · rintro ⟨x,_,p,q⟩;omega
  intro e;exact ⟨_,mem_rangeZ.mpr (coord_cap h j),rfl,by omega⟩

def transpose (j k : Axis) (a : ℕ) :=
  pick (rangeZ (-(cap j+cap k)) (cap j+cap k)) (diag j k)
    fun d => readAt a (((stride j:ℤ)-stride k)*d)
theorem cell_transpose (h : Box u r) (j k : Axis) (a : ℕ) :
    cell (transpose j k a) (idx u r) =
    cell (readAt a (((stride j:ℤ)-stride k)*(coord k u r-coord j u r))) (idx u r) := by
  apply cell_pick (pos h) _ (lit_diag h j k)
  rw [mem_rangeZ];have := coord_cap h j;have := coord_cap h k;omega

def reflX (a : ℕ) := mirror ux (mirror rx a)
def reflY (a : ℕ) := mirror uy (mirror ry a)
def exchange (a : ℕ) := transpose ux uy (transpose rx ry a)
def orient (t : Fin 8) (a : ℕ) :=
  let x := if t.val / 4 = 1 then exchange a else a
  let y := if (t.val / 2) % 2 = 1 then reflY x else x
  if t.val % 2 = 1 then reflX y else y

theorem cell_away (h : Box u r) {u' r' : Pt} (h' : Box u' r') (a : ℕ) {d : ℤ}
    (e : ix u r + d = ix u' r') :
    cell (readAt a d) (idx u r) = cell a (idx u' r') := by
  apply cell_read;rw [loc h,loc h'];exact e

theorem cell_X (h : Box u r) (a : ℕ) :
    cell (reflX a) (idx u r) = cell a (idx (-u.1,u.2) (-r.1,r.2)) := by
  have h1 : Box (-u.1,u.2) r := by simpa [Box,pnorm] using h
  have h2 : Box (-u.1,u.2) (-r.1,r.2) := by simpa [Box,pnorm] using h
  rw [reflX,mirror,cell_select h,cell_away h h1,mirror,cell_select h1,cell_away h1 h2]
  all_goals simp only [ix,stride,coord,Nat.cast_ofNat];omega
theorem cell_Y (h : Box u r) (a : ℕ) :
    cell (reflY a) (idx u r) = cell a (idx (u.1,-u.2) (r.1,-r.2)) := by
  have h1 : Box (u.1,-u.2) r := by simpa [Box,pnorm] using h
  have h2 : Box (u.1,-u.2) (r.1,-r.2) := by simpa [Box,pnorm] using h
  rw [reflY,mirror,cell_select h,cell_away h h1,mirror,cell_select h1,cell_away h1 h2]
  all_goals simp only [ix,stride,coord,Nat.cast_ofNat];omega

theorem cell_ex (h : Box u r) (a : ℕ) :
    cell (exchange a) (idx u r) = cell a (idx (u.2,u.1) (r.2,r.1)) := by
  have h1 : Box (u.2,u.1) r := by simpa [Box,pnorm,max_comm] using h
  have h2 : Box (u.2,u.1) (r.2,r.1) := by simpa [Box,pnorm,max_comm] using h
  rw [exchange,cell_transpose h,cell_away h h1,cell_transpose h1,cell_away h1 h2]
  all_goals simp only [ix,stride,coord,Nat.cast_ofNat,Nat.cast_one];omega

def xrel (t : Fin 8) (p : Pt) : Pt := if t.val % 2 = 1 then (-p.1,p.2) else p
def yrel (t : Fin 8) (p : Pt) : Pt := if (t.val / 2) % 2 = 1 then (p.1,-p.2) else p
theorem box_rot (h : Box u r) (t : Fin 8) : Box (rotRel t u) (rotRel t r) := by
  simp only [rotRel,Box,pnorm];split_ifs <;> simpa [abs_neg,max_comm] using (show
    max |u.1| |u.2| ≤ 6 ∧ max |r.1| |r.2| ≤ 8 from h)
theorem cell_orient (h : Box u r) (t : Fin 8) (a : ℕ) :
    cell (orient t a) (idx u r) = cell a (idx (rotRel t u) (rotRel t r)) := by
  have first (v : ℕ) : cell (if t.val%2=1 then reflX v else v) (idx u r) =
      cell v (idx (xrel t u) (xrel t r)) := by
    unfold xrel;split
    · exact cell_X h v
    rfl
  have mid : Box (xrel t u) (xrel t r) := by unfold xrel;split <;> simpa [Box,pnorm] using h
  have second (v : ℕ) : cell (if (t.val/2)%2=1 then reflY v else v) (idx (xrel t u) (xrel t r)) =
      cell v (idx (yrel t (xrel t u)) (yrel t (xrel t r))) := by
    unfold yrel;split
    · exact cell_Y mid v
    rfl
  have fin : Box (yrel t (xrel t u)) (yrel t (xrel t r)) := by unfold yrel;split <;> simpa [Box,pnorm] using mid
  rw [orient,first,second]
  split
  · rw [cell_ex fin];simp only [rotRel,xrel,yrel];split_ifs <;> rfl
  simp only [rotRel,xrel,yrel];split_ifs <;> rfl

#print axioms cell_orient
end H2Proof.Lantern
