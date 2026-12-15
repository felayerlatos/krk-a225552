import Lattice
namespace H2Proof.Lantern
set_option maxHeartbeats 2500000
set_option maxRecDepth 6000
open OMA.S_oeis_a225552

/-! Masks for start, check and legal replies.  All are exact, including
screens behind the white king and captures of the rook. -/
open Axis
variable {u r : Pt} {j : Axis} {x : ℤ} {i a : ℕ}

def found (p : Prop) [Decidable p] := if p then tile 1 else 0
theorem lit_found (hi : i<N) (p : Prop) [Decidable p] : lit (found p) i ↔ p := by
  rw [found];split
  · exact iff_of_true (white hi) (by assumption)
  exact iff_of_false dark (by assumption)
def low (j k : Axis) (n : ℕ) :=
  if 7≤n then tile 1 else neg (below j (-(n:ℤ)) ||| below k (-(n:ℤ)))
def fit (a d : ℕ) := low ux rx a &&& low uy ry (a+d)

theorem lit_low (h : Box u r) (j k : Axis) (n : ℕ)
    (lim : -6 ≤ coord j u r) :
    lit (low j k n) (idx u r) ↔
      0 ≤ min (coord j u r) (trunc7 (coord k u r)) + min (n:ℤ) 7 := by
  rw [low,trunc7]
  split
  · exact iff_of_true (white (pos h)) (by omega)
  rw [lit_neg (pos h),lit_or,flag_lt h,flag_lt h];omega
theorem lit_fit (h : Box u r) (a d : ℕ) :
    lit (fit a d) (idx u r) ↔ withinZ u r a d := by
  rw [fit,lit_and,lit_low h _ _ _ (coord_cap h ux).1,lit_low h _ _ _ (coord_cap h uy).1]
  rfl

def narrow (j : Axis) (z k : ℤ) := neg (below j (z-k) ||| above j (z+k))
def close (e : Pt) (k : ℤ) := narrow ux e.1 k &&& narrow uy e.2 k
def catchAt (e : Pt) := eqC rx e.1 &&& eqC ry e.2
def clash := eqPair rx ux &&& eqPair ry uy
def screen (j l : Axis) (v : ℤ) :=
  (ltPair j l &&& below l v) ||| (ltPair l j &&& above l v)
def beam (r0 w0 r1 w1 : Axis) (x y : ℤ) :=
  diff (eqC r0 x) (eqPair r0 w0 &&& screen r1 w1 y)
def fire (e : Pt) :=
  diff (beam rx ux ry uy e.1 e.2 ||| beam ry uy rx ux e.2 e.1) (catchAt e)

theorem lit_narrow (h : Box u r) (j : Axis) (z k : ℤ) :
    lit (narrow j z k) (idx u r) ↔ |coord j u r-z| ≤ k := by
  rw [narrow,lit_neg (pos h),lit_or,flag_lt h,flag_gt h,abs_le];omega
theorem lit_close (h : Box u r) (e : Pt) (k : ℤ) :
    lit (close e k) (idx u r) ↔ pnorm (u.1-e.1,u.2-e.2) ≤ k := by
  rw [close,lit_and,lit_narrow h,lit_narrow h,pnorm,max_le_iff]
  rfl
theorem lit_close0 (h : Box u r) (k : ℤ) :
    lit (close (0,0) k) (idx u r) ↔ pnorm u ≤ k := by
  simpa using lit_close h (0,0) k
theorem lit_catch (h : Box u r) (e : Pt) :
    lit (catchAt e) (idx u r) ↔ r = e := by
  rw [catchAt,lit_and,flag_eq h,flag_eq h,Prod.ext_iff];rfl
theorem lit_clash (h : Box u r) :
    lit clash (idx u r) ↔ r = u := by
  rw [clash,lit_and,flag_eqPair h,flag_eqPair h,Prod.ext_iff];rfl
theorem lit_screen (h : Box u r) (j l : Axis) (v : ℤ) :
    lit (screen j l v) (idx u r) ↔ between (coord j u r) (coord l u r) v := by
  rw [screen,lit_or,lit_and,lit_and,flag_ltPair h,flag_ltPair h,flag_lt h,flag_gt h,between];tauto
theorem lit_beam (h : Box u r) (r0 w0 r1 w1 : Axis) (x y : ℤ) :
    lit (beam r0 w0 r1 w1 x y) (idx u r) ↔
      coord r0 u r = x ∧ ¬ (coord r0 u r = coord w0 u r ∧
        between (coord r1 u r) (coord w1 u r) y) := by
  rw [beam,lit_diff (pos h),flag_eq h,lit_and,flag_eqPair h,lit_screen h]
theorem lit_fire (h : Box u r) (e : Pt) :
    lit (fire e) (idx u r) ↔ ray r e u := by
  rw [fire,lit_diff (pos h),lit_catch h,lit_or,lit_beam h,lit_beam h,and_comm,ray];rfl

def position (a d : ℕ) :=
  diff (fit a d) (close (0,0) 1 ||| catchAt (0,0) ||| clash)
def before (a d : ℕ) := diff (position a d) (fire (0,0))

theorem lit_position (h : Box u r) (a d : ℕ) :
    lit (position a d) (idx u r) ↔
    withinZ u r a d ∧ 2 ≤ pnorm u ∧ r ≠ (0,0) ∧ r ≠ u := by
  rw [position,lit_diff (pos h),lit_fit h,lit_or,lit_or,lit_clash h,lit_catch h,lit_close0 h]
  have q : 2 ≤ pnorm u ↔ ¬pnorm u ≤ 1 := by omega
  rw [q];tauto
theorem lit_before (h : Box u r) (a d : ℕ) :
    lit (before a d) (idx u r) ↔
    (withinZ u r a d ∧ 2 ≤ pnorm u ∧ r ≠ (0,0) ∧ r ≠ u) ∧ ¬ray r (0,0) u := by
  rw [before,lit_diff (pos h),lit_position h,lit_fire h]

def reply (a d : ℕ) (e : Pt) :=
  if 0≤(a:ℤ)+e.1 ∧ 0≤(a:ℤ)+d+e.2 then neg (close e 1 ||| fire e) else 0

theorem lit_reply (h : Box u r) (a d : ℕ) (e : Pt) :
    lit (reply a d e) (idx u r) ↔ (0≤(a:ℤ)+e.1 ∧ 0≤(a:ℤ)+d+e.2) ∧
      2 ≤ pnorm (u.1-e.1,u.2-e.2) ∧ ¬ray r e u := by
  rw [reply]
  split
  · rename_i yes
    rw [lit_neg (pos h),lit_or,lit_close h,lit_fire h,and_iff_right yes,not_or]
    exact and_congr_left' (by omega)
  rename_i no
  exact iff_of_false dark (fun k=>no k.1)

#print axioms lit_reply
end H2Proof.Lantern
