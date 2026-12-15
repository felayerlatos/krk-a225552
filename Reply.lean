import Meter
namespace H2Proof.Lantern
set_option maxHeartbeats 2500000
set_option maxRecDepth 6000
open OMA.S_oeis_a225552

/-! Fold the replies of every representative into one price map after White.
511 is a refusal, never an affordable reply. -/
abbrev Zone := ℕ × ℕ × ℕ
abbrev Link := Zone × Fin 8 × Pt × ℤ

def reps (a d g : ℕ) : List Zone :=
  (if a=8 then [8,9] else [a]).flatMap fun x =>
  (if d=8 then [8,9,10] else [d]).flatMap fun y =>
  (if g=12 then [12,13] else [g]).flatMap fun z =>
    if 12≤x+y+z ∨ x>8 ∨ y=10 ∨ z=13 then [(x,y,z)] else []
def link (p : ℕ) (e : Pt) (v : Zone) : Link :=
  let ra := v.1
  let rd := v.2.1
  let rg := v.2.2
  let n := 2*(ra+rd+rg)+1+p
  let spot := ((ra:ℤ)+e.1,(ra:ℤ)+rd+e.2)
  let t := canonRot n spot
  let b := applyRot n t spot
  let zone := bucketZ b.1 (b.2-b.1) ((halfS n:ℤ)-b.2)
  (zone,t,b,3+(11*b.1+3*(b.2-b.1))-(11*(ra:ℤ)+3*rd))

def quoteLink (B : Book) (l : Link) :=
  let z := l.1
  let t := l.2.1
  let b := l.2.2.1
  let step := l.2.2.2
  if 0≤b.1 ∧ 0≤b.2 then
    orient t (liftEdge b (mux (fit z.1 z.2.1) (fare B z.1 z.2.1 z.2.2 step) 0))
  else tile 511

def multiple (B : Book) (xs : List Link) :=
  match xs with
  | [l] => quoteLink B l
  | _ => worst xs (quoteLink B)

def menu (p a d g : ℕ) (e : Pt) :=
  ((reps a d g).map (link p e)).eraseDups

def cost (p : ℕ) (B : Book) (a d g : ℕ) (e : Pt) :=
  if 0≤(a:ℤ)+e.1 ∧ 0≤(a:ℤ)+d+e.2 then
    mux (neg (close e 1 ||| fire e))
      (mux (diff (close e 6) (catchAt e))
        (drift e (multiple B (menu p a d g e))) (tile 511)) 0
  else 0

def live (a d : ℕ) := position a d &&& (fire (0,0) ||| anyOf kingDirs (reply a d))
def post (p : ℕ) (B : Book) (a d g : ℕ) :=
  mux (live a d) (worst kingDirs (cost p B a d g)) (tile 511)

variable {u r e : Pt} {a d g ra rd rg p i L : ℕ} {B : Book} {x y : ℤ}

theorem rep_mem (h : isRep a d g ra rd rg) : (ra,rd,rg) ∈ reps a d g := by
  rcases h with ⟨h1,h2,h3,h4⟩
  rw [reps,List.mem_flatMap]
  refine ⟨ra,?_,List.mem_flatMap.mpr ⟨rd,?_,List.mem_flatMap.mpr ⟨rg,?_,?_⟩⟩⟩
  · split_ifs at * <;> simpa using h1
  · split_ifs at * <;> simpa using h2
  · split_ifs at * <;> simpa using h3
  rw [if_pos h4];simp

theorem rep_inside (h : isRep a d g ra rd rg) (he : e∈kingDirs) :
    (0≤(ra:ℤ)+e.1 ∧ 0≤(ra:ℤ)+rd+e.2) ↔ (0≤(a:ℤ)+e.1 ∧ 0≤(a:ℤ)+d+e.2) := by
  obtain ⟨hx,hy,_⟩ := unit_dir he
  rw [abs_le] at hx hy
  obtain ⟨h1,h2,_⟩ := h
  split_ifs at h1 h2 <;> omega

theorem within_menu (hi : i<N) (hr : isRep a d g ra rd rg)
    (p : ℕ) (B : Book) (e : Pt) :
    cell (quoteLink B (link p e (ra,rd,rg))) i ≤ cell (multiple B (menu p a d g e)) i := by
  have h : link p e (ra,rd,rg) ∈ menu p a d g e :=
    List.mem_eraseDups.mpr (List.mem_map.mpr ⟨_,rep_mem hr,rfl⟩)
  generalize menu p a d g e = xs at h ⊢
  unfold multiple
  split
  · simp only [List.mem_singleton] at h;rw [h]
  exact cell_worst hi h

theorem unroll_box {b : Pt} (h : Box u r) (hb : 0≤b.1 ∧ 0≤b.2) :
    Box u (unroll1 r.1 b.1,unroll1 r.2 b.2) :=
  ⟨h.1,max_le (unroll_abs (max_le_iff.mp h.2).1 hb.1)
    (unroll_abs (max_le_iff.mp h.2).2 hb.2)⟩

theorem quote_ok {l : Link} (h : Box u r) (lim : L ≤ 191)
    (le : cell (quoteLink B l) (idx u r) ≤ L) :
    let z := l.1
    let t := l.2.1
    let b := l.2.2.1
    let v := rotRel t u
    let q := (unroll1 (rotRel t r).1 b.1,unroll1 (rotRel t r).2 b.2)
    withinZ v q z.1 z.2.1 →
      price B z.1 z.2.1 z.2.2 v q ≤ 160 ∧
      price B z.1 z.2.1 z.2.2 v q + l.2.2.2 + 29 ≤ (L:ℤ) := by
  dsimp only [quoteLink] at le
  split at le
  · rename_i hb
    dsimp only
    intro ok
    have h1 := box_rot h l.2.1
    have h2 := unroll_box h1 hb
    rw [cell_orient h,cell_edge h1 hb,cell_mux (pos h2),if_pos ((lit_fit h2 _ _).mpr ok)] at le
    exact fare_ok h2 lim le
  rw [tile_cell (pos h) (by decide)] at le;omega

theorem cost_ok (h : Box u r) (lim : L≤191) (he : e ∈ kingDirs)
    (here : 0≤(a:ℤ)+e.1 ∧ 0≤(a:ℤ)+d+e.2)
    (far : 2 ≤ pnorm (u.1-e.1,u.2-e.2)) (safe : ¬ray r e u)
    (le : cell (cost p B a d g e) (idx u r) ≤ L) :
    e≠r ∧ pnorm (u.1-e.1,u.2-e.2) ≤ 6 ∧
    ∀ ra rd rg, isRep a d g ra rd rg →
    ∀ x ∈ clip1 r.1 e.1, ∀ y ∈ clip1 r.2 e.2,
      let l := link p e (ra,rd,rg)
      let z := l.1
      let t := l.2.1
      let b := l.2.2.1
      let v := rotRel t (u.1-e.1,u.2-e.2)
      let q := (unroll1 (rotRel t (x,y)).1 b.1,unroll1 (rotRel t (x,y)).2 b.2)
      withinZ v q z.1 z.2.1 →
        price B z.1 z.2.1 z.2.2 v q ≤ 160 ∧
        price B z.1 z.2.1 z.2.2 v q + l.2.2.2 + 29 ≤ (L:ℤ) := by
  have darke : lit (neg (close e 1 ||| fire e)) (idx u r) := by
    rw [lit_neg (pos h),lit_or,lit_close h,lit_fire h,not_or];exact ⟨by omega,safe⟩
  rw [cost,if_pos here,cell_mux (pos h),if_pos darke,cell_mux (pos h)] at le
  split at le
  · rename_i ok
    rw [lit_diff (pos h),lit_close h,lit_catch h] at ok
    refine ⟨Ne.symm ok.2,ok.1,?_⟩
    intro ra rd rg hr x hx y hy
    obtain ⟨h2,t⟩ := cell_drift h he ok.1 hx hy (multiple B (menu p a d g e))
    exact quote_ok h2 lim (le_trans (within_menu (pos h2) hr p B e) (le_trans t le))
  rw [tile_cell (pos h) (by decide)] at le;omega

theorem from_post (h : Box u r) (lim : L≤191)
    (le : cell (post p B a d g) (idx u r) ≤ L) :
    (withinZ u r a d ∧ 2 ≤ pnorm u ∧ r ≠ (0,0) ∧ r ≠ u) ∧
    (∀ ra rd rg, isRep a d g ra rd rg →
      (∀ e ∈ kingDirs, (0 ≤ (ra : ℤ) + e.1 ∧ 0 ≤ (ra : ℤ) + (rd : ℤ) + e.2) →
        pnorm (u.1 - e.1, u.2 - e.2) ≤ 1 ∨ ray r e u) → ray r (0,0) u) ∧
    (∀ e ∈ kingDirs, cell (cost p B a d g e) (idx u r) ≤ L) := by
  rw [post,cell_mux (pos h)] at le
  split at le
  · rename_i good
    rw [live,lit_and,lit_position h,lit_or,lit_fire h,lit_any] at good
    refine ⟨good.1,?_,fun e he=>le_trans (cell_worst (pos h) he) le⟩
    intro ra rd rg rep done
    rcases good.2 with win|⟨e,he,t⟩
    · exact win
    rw [lit_reply h] at t
    rcases done e he ((rep_inside rep he).mpr t.1) with near|att
    · have := t.2.1;omega
    exact (t.2.2 att).elim
  rw [tile_cell (pos h) (by decide)] at le;omega

#print axioms from_post
#print axioms cost_ok
end H2Proof.Lantern
