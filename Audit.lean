import Landing
namespace H2Proof.Lantern
set_option maxHeartbeats 2500000
set_option maxRecDepth 6000
open OMA.S_oeis_a225552

/-! No generated data are trusted. An all-zero error mask yields an
actual witness of the *original*, board-size-independent predicate. -/
def errorMask (p : ℕ) (B : Book) (a d g : ℕ) :=
  let ok := solvent B a d g &&& bids (purse B a d g) (post p B a d g)
  let bad := diff (payable B a d g) ok ||| diff (close (0,0) 4) (landing p B a d g)
  before a d &&& bad
def audit (p : ℕ) (B : Book) (a d g : ℕ) :=
  errorMask p B a d g &&& tile 1
def Passed (p : ℕ) (B : Book) : Prop :=
  ∀ a d g, validZone a d g → audit p B a d g = 0

def Contract (par : ℕ) (B : Book) (za zd zg : ℕ) (u r : Pt) (pickMove : Pt × Pt) : Prop :=
    let v0 := price B za zd zg u r
    let m := pickMove
    let u' := m.1
    let r' := m.2
    ((r' = r ∧ cheb u u' = 1 ∧ 2 ≤ pnorm u' ∧ pnorm u' ≤ 6 ∧ u' ≠ r) ∨
     (u' = u ∧ -8 ≤ r'.1 ∧ r'.1 ≤ 8 ∧ -8 ≤ r'.2 ∧ r'.2 ≤ 8 ∧
      r' ≠ (0, 0) ∧ r' ≠ u ∧ realRay r r' ∧ ray r r' u ∧ ray r r' (0, 0))) ∧
    withinZ u' r' za zd ∧
    3 ≤ 11 * (za : ℤ) + 3 * (zd : ℤ) + v0 ∧
    (∀ ra rd rg, isRep za zd zg ra rd rg →
      (∀ e ∈ kingDirs, (0 ≤ (ra : ℤ) + e.1 ∧ 0 ≤ (ra : ℤ) + (rd : ℤ) + e.2) →
        pnorm (u'.1 - e.1, u'.2 - e.2) ≤ 1 ∨ ray r' e u') →
      ray r' (0, 0) u') ∧
    (∀ ra rd rg, isRep za zd zg ra rd rg →
      ∀ e ∈ kingDirs, 0 ≤ (ra : ℤ) + e.1 → 0 ≤ (ra : ℤ) + (rd : ℤ) + e.2 →
        2 ≤ pnorm (u'.1 - e.1, u'.2 - e.2) → ¬ ray r' e u' →
        e ≠ r' ∧
        pnorm (u'.1 - e.1, u'.2 - e.2) ≤ 6 ∧
        let nRep := 2 * (ra + rd + rg) + 1 + par
        let vRep := ((ra : ℤ) + e.1, (ra : ℤ) + (rd : ℤ) + e.2)
        let t := canonRot nRep vRep
        let b' := applyRot nRep t vRep
        let cz := bucketZ b'.1 (b'.2 - b'.1) ((halfS nRep : ℤ) - b'.2)
        let step : ℤ := 3 + (11 * b'.1 + 3 * (b'.2 - b'.1)) - (11 * (ra : ℤ) + 3 * (rd : ℤ))
        ∀ rx' ∈ clip1 r'.1 e.1, ∀ ry' ∈ clip1 r'.2 e.2,
          let u'' := rotRel t (u'.1 - e.1, u'.2 - e.2)
          let r'' := (unroll1 (rotRel t (rx', ry')).1 b'.1, unroll1 (rotRel t (rx', ry')).2 b'.2)
          withinZ u'' r'' cz.1 cz.2.1 →
          price B cz.1 cz.2.1 cz.2.2 u'' r'' ≤ 160 ∧
          (if za < 8 then
            (11 * (za : ℤ) + 3 * (zd : ℤ) + price B cz.1 cz.2.1 cz.2.2 u'' r'' + step) / 3 ≤
              (11 * (za : ℤ) + 3 * (zd : ℤ) + v0) / 3
           else
            price B cz.1 cz.2.1 cz.2.2 u'' r'' + step ≤ v0))

variable {u r : Pt} {a d g p : ℕ} {B : Book}

theorem both (test : audit p B a d g=0) (h : Box u r) (hz : validZone a d g)
    (ready : lit (before a d) (idx u r)) :
    (price B a d g u r ≤ 160 →
      3≤11*(a:ℤ)+3*d+price B a d g u r ∧
      lit (bids (purse B a d g) (post p B a d g)) (idx u r)) ∧
    (pnorm u ≤ 4 → Entry p B a d g u r) := by
  have clean := lit_clear (pos h) test
  simp only [errorMask,lit_and,lit_or,lit_diff (pos h),pay_ok h,solv_ok h B hz,
    lit_close0 h,ready,true_and] at clean
  constructor
  · tauto
  intro small
  apply entry_of_landing h hz p B
  exact by_contra fun m=>clean (.inr ⟨small,m⟩)

theorem offer (test : audit p B a d g=0) (h : Box u r) (hz : validZone a d g)
    (ready : lit (before a d) (idx u r)) (pay : price B a d g u r ≤ 160) :
    ∃ m, Contract p B a d g u r m := by
  obtain ⟨floor,can⟩ := (both test h hz ready).1 pay
  obtain ⟨v,q,mv,hv,ok⟩ := choose h can
  have lim := spare h pay
  obtain ⟨⟨within,far,nz,ne⟩,stalemate,all⟩ := from_post hv lim ok
  refine ⟨(v,q),?_,within,floor,stalemate,?_⟩
  · rcases mv with ⟨rfl,walk⟩|⟨rfl,real,rayW,rayB⟩
    · exact .inl ⟨rfl,walk,far,hv.1,Ne.symm ne⟩
    have bounds := hv.2
    rw [pnorm,max_le_iff,abs_le,abs_le] at bounds
    exact .inr ⟨rfl,bounds.1.1,bounds.1.2,bounds.2.1,bounds.2.2,nz,ne,real,rayW,rayB⟩
  intro ra rd rg hr e he ex ey dist safe
  have here := (rep_inside hr he).mp ⟨ex,ey⟩
  obtain ⟨nocap,small,child⟩ := cost_ok hv lim he here dist safe (all e he)
  refine ⟨nocap,small,?_⟩
  dsimp only
  intro x hx y hy withinChild
  have pair := child ra rd rg hr x hx y hy withinChild
  exact ⟨pair.1,buy h pair.2⟩

noncomputable def action (p : ℕ) (B : Book) (a d g : ℕ) (u r : Pt) : Pt × Pt := by
  classical
  exact if h : ∃ m, Contract p B a d g u r m then Classical.choose h else (u,r)

theorem action_ok (h : ∃ m, Contract p B a d g u r m) :
    Contract p B a d g u r (action p B a d g u r) := by
  rw [action,dif_pos h]
  exact Classical.choose_spec h

theorem certificate (test : Passed p B) : ∃ C : HelmCert p, ValidHelmCert p C := by
  refine ⟨⟨price B,action p B⟩,?_,?_⟩
  · intro a d g u r hz far small xl xh yl yh nz ne safe within pay
    have h : Box u r := ⟨small,max_le (abs_le.mpr ⟨xl,xh⟩) (abs_le.mpr ⟨yl,yh⟩)⟩
    have ready := (lit_before h a d).mpr ⟨⟨within,far,nz,ne⟩,safe⟩
    exact action_ok (offer (test a d g hz) h hz ready pay)
  intro a d g u r hz far small xl xh yl yh nz ne safe within
  have h : Box u r := ⟨by omega,max_le (abs_le.mpr ⟨xl,xh⟩) (abs_le.mpr ⟨yl,yh⟩)⟩
  have ready := (lit_before h a d).mpr ⟨⟨within,far,nz,ne⟩,safe⟩
  exact (both (test a d g hz) h hz ready).2 small

#check certificate
#print axioms certificate
end H2Proof.Lantern
