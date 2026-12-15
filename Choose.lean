import Reply
namespace H2Proof.Lantern
set_option maxHeartbeats 2500000
set_option maxRecDepth 6000
open OMA.S_oeis_a225552

/-! A single White action must cover the price of *all* Black replies.
Test translations, not individual positions. A rook step must stay on
one side of both blockers, and cannot be a null move in a clipped lane. -/
open Axis
variable {u r e : Pt} {i j : Axis} {a b : ℕ} {k x : ℤ}

def openAt (fixedAxis side : ℕ) (offset : ℤ) :=
  neg (fixedAxis &&& (side ^^^ readAt side offset))
def realStep (j : Axis) (k : ℤ) :=
  if k=1 then neg (eqC j (-8) ||| eqC j 7)
  else if k= -1 then neg (eqC j 8 ||| eqC j (-7))
  else tile 1

def kingBid (credit postFee : ℕ) (e : Pt) :=
  narrow ux (-e.1) 6 &&& narrow uy (-e.2) 6 &&&
    geq credit (readAt postFee (3757*e.1+289*e.2))
def slideBid (credit postFee : ℕ) (j l m n : Axis) (k : ℤ) :=
  let shift := (stride j:ℤ)*k
  narrow j (-k) 8 &&& realStep j k &&&
    openAt (eqC l 0) (below j 0) shift &&&
    openAt (eqPair l n) (ltPair j m) shift &&&
    geq credit (readAt postFee shift)

def jumps := rangeZ (-16) (-1) ++ rangeZ 1 16
def bids (credit postFee : ℕ) :=
  anyOf kingDirs (kingBid credit postFee) |||
  anyOf jumps (slideBid credit postFee rx ry ux uy) |||
  anyOf jumps (slideBid credit postFee ry rx uy ux)

def Eligible (u r v q : Pt) :=
  (q=r ∧ cheb u v = 1) ∨
  (v=u ∧ realRay r q ∧ ray r q u ∧ ray r q (0,0))

theorem open_ok {v q : Pt} {shift : ℤ} {fixedAxis side : ℕ}
    (h : Box u r) (h' : Box v q) (e : ix u r + shift = ix v q)
    (test : lit (openAt fixedAxis side shift) (idx u r)) :
    lit fixedAxis (idx u r) → (lit side (idx u r) ↔ lit side (idx v q)) := by
  have eq : (idx u r:ℤ)+shift=idx v q := by rw [loc h,loc h',e]
  rw [openAt,lit_neg (pos h),lit_and,lit_xor,lit_read eq] at test;tauto

theorem jumps_ne (m : k ∈ jumps) : k ≠ 0 := by
  rw [jumps,List.mem_append,mem_rangeZ,mem_rangeZ] at m;omega

theorem real_ok (h : Box u r) (hk : k≠0) (mark : lit (realStep j k) (idx u r))
    (lim : |coord j u r+k|≤8) : trunc7 (coord j u r) ≠ trunc7 (coord j u r+k) := by
  have hh : -8≤coord j u r ∧ coord j u r≤8 := by
    have := coord_cap h j;cases j <;> simp only [cap] at * <;> omega
  rw [abs_le] at lim
  unfold realStep at mark
  unfold trunc7
  split_ifs at mark <;> (try simp only [lit_neg (pos h),lit_or,flag_eq h] at mark) <;> omega

theorem king_ok (h : Box u r) (he : e ∈ kingDirs)
    (mark : lit (kingBid a b e) (idx u r)) :
    ∃ v q, Eligible u r v q ∧ Box v q ∧ cell b (idx v q) ≤ cell a (idx u r) := by
  rw [kingBid,lit_and,lit_and,lit_narrow h,lit_narrow h,lit_geq (pos h)] at mark
  simp only [coord,sub_neg_eq_add] at mark
  let v : Pt := (u.1+e.1,u.2+e.2)
  have hh : Box v r := ⟨max_le mark.1.1 mark.1.2,h.2⟩
  have mv : cheb u v = 1 := by
    have := unit_dir he
    simp only [cheb,v,abs,ne_eq,Prod.ext_iff] at this ⊢;omega
  refine ⟨v,r,.inl ⟨rfl,mv⟩,hh,?_⟩
  rw [cell_away h hh _ (by unfold ix v;omega)] at mark
  exact mark.2

theorem cross0 {x y z : ℤ} (e : x<z ↔ y<z) : ¬between x z y := by unfold between;omega
theorem slide_X (h : Box u r) (hk : k ∈ jumps)
    (mark : lit (slideBid a b rx ry ux uy k) (idx u r)) :
    ∃ v q, Eligible u r v q ∧ Box v q ∧ cell b (idx v q) ≤ cell a (idx u r) := by
  simp only [slideBid,lit_and,lit_narrow h,lit_geq (pos h),sub_neg_eq_add] at mark
  obtain ⟨⟨⟨⟨lim,re⟩,ok0⟩,okw⟩,fee⟩ := mark
  have ne := jumps_ne hk
  have step := real_ok h ne re lim
  let q : Pt := (r.1+k,r.2)
  have hh : Box u q := ⟨h.1,max_le lim (max_le_iff.mp h.2).2⟩
  have ixq : ix u r + (stride rx:ℤ)*k = ix u q := by
    simp only [ix,stride,q,Nat.cast_ofNat];omega
  rw [cell_away h hh _ ixq] at fee
  have b0 := open_ok h hh ixq ok0
  have bw := open_ok h hh ixq okw
  rw [flag_eq h,flag_lt h,flag_lt hh] at b0
  rw [flag_eqPair h,flag_ltPair h,flag_ltPair hh] at bw
  have move : r≠q := by simp only [ne_eq,Prod.ext_iff,q];omega
  refine ⟨u,q,.inr ⟨rfl,fun h=>step h.1,⟨move,.inr ⟨rfl,?_⟩⟩,⟨move,.inr ⟨rfl,?_⟩⟩⟩,hh,fee⟩
  · intro p;exact cross0 (bw p.1) p.2
  intro p;exact cross0 (b0 p.1) p.2

theorem slide_Y (h : Box u r) (hk : k ∈ jumps)
    (mark : lit (slideBid a b ry rx uy ux k) (idx u r)) :
    ∃ v q, Eligible u r v q ∧ Box v q ∧ cell b (idx v q) ≤ cell a (idx u r) := by
  simp only [slideBid,lit_and,lit_narrow h,lit_geq (pos h),sub_neg_eq_add] at mark
  obtain ⟨⟨⟨⟨lim,re⟩,ok0⟩,okw⟩,fee⟩ := mark
  have ne := jumps_ne hk
  have step := real_ok h ne re lim
  let q : Pt := (r.1,r.2+k)
  have hh : Box u q := ⟨h.1,max_le (max_le_iff.mp h.2).1 lim⟩
  have ixq : ix u r + (stride ry:ℤ)*k = ix u q := by
    simp only [ix,stride,q,Nat.cast_one];omega
  rw [cell_away h hh _ ixq] at fee
  have b0 := open_ok h hh ixq ok0
  have bw := open_ok h hh ixq okw
  rw [flag_eq h,flag_lt h,flag_lt hh] at b0
  rw [flag_eqPair h,flag_ltPair h,flag_ltPair hh] at bw
  have move : r≠q := by simp only [ne_eq,Prod.ext_iff,q];omega
  refine ⟨u,q,.inr ⟨rfl,fun h=>step h.2,⟨move,.inl ⟨rfl,?_⟩⟩,⟨move,.inl ⟨rfl,?_⟩⟩⟩,hh,fee⟩
  · intro p;exact cross0 (bw p.1) p.2
  intro p;exact cross0 (b0 p.1) p.2

theorem choose (h : Box u r) (mark : lit (bids a b) (idx u r)) :
    ∃ v q, Eligible u r v q ∧ Box v q ∧ cell b (idx v q) ≤ cell a (idx u r) := by
  simp only [bids,lit_or,lit_any] at mark
  rcases mark with ((⟨e,he,t⟩|⟨k,hk,t⟩)|⟨k,hk,t⟩)
  · exact king_ok h he t
  · exact slide_X h hk t
  exact slide_Y h hk t

#print axioms choose
end H2Proof.Lantern
