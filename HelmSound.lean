import Outer
import Mathlib.Tactic.IntervalCases

namespace H2Proof

open OMA.S_oeis_a225552

/-! ### Part 1: D4 `applyRot` Invariance & Canonicalization -/

theorem onBoard_applyRot {n : ℕ} (t : Fin 8) (p : Pt) :
    OnBoard n (applyRot n t p) ↔ OnBoard n p := by
  unfold applyRot
  rcases t with ⟨v, hv⟩
  interval_cases v <;> simp [onBoard_flipX, onBoard_flipY, onBoard_swapXY]

theorem cheb_applyRot {n : ℕ} (t : Fin 8) (p q : Pt) :
    cheb (applyRot n t p) (applyRot n t q) = cheb p q := by
  unfold applyRot
  rcases t with ⟨v, hv⟩
  interval_cases v <;> simp [cheb_flipX, cheb_flipY, cheb_swapXY]

theorem dc_applyRot {n : ℕ} (hn : 1 ≤ n) (t : Fin 8) (p : Pt) :
    dc n (applyRot n t p) = dc n p := by
  unfold applyRot
  rcases t with ⟨v, hv⟩
  interval_cases v <;> simp [dc_flipX n hn, dc_flipY n hn, dc_swapXY]

theorem onEdge_applyRot {n : ℕ} (t : Fin 8) (q : Pt) :
    OnEdge n (applyRot n t q) ↔ OnEdge n q := by
  unfold applyRot
  rcases t with ⟨v, hv⟩
  interval_cases v <;> simp [onEdge_flipX, onEdge_flipY, onEdge_swapXY]

theorem goodStage1_flipY {n : ℕ} (hn : 1 ≤ n) {w q : Pt} :
    GoodStage1Rook n (flipY n w) (flipY n q) ↔ GoodStage1Rook n w q := by
  have h : flipY n w = swapXY (flipX n (swapXY w)) := by unfold flipX flipY swapXY; rfl
  have hq : flipY n q = swapXY (flipX n (swapXY q)) := by unfold flipX flipY swapXY; rfl
  rw [h, hq, goodStage1_swapXY, goodStage1_flipX hn, goodStage1_swapXY]

theorem goodStage1_applyRot {n : ℕ} (hn : 1 ≤ n) (t : Fin 8) (w q : Pt) :
    GoodStage1Rook n (applyRot n t w) (applyRot n t q) ↔ GoodStage1Rook n w q := by
  unfold applyRot
  rcases t with ⟨v, hv⟩
  interval_cases v <;> simp [goodStage1_flipX hn, goodStage1_flipY hn, goodStage1_swapXY]

theorem sameSide_flipX {n : ℕ} (hn : 1 ≤ n) {w b : Pt} :
    SameSide n (flipX n w) (flipX n b) ↔ SameSide n w b := by
  unfold SameSide flipX halfS parP
  constructor <;> rintro ⟨h1, h2, h3, h4⟩ <;> refine ⟨?_, ?_, h3, h4⟩ <;> omega

theorem sameSide_swapXY {n : ℕ} {w b : Pt} :
    SameSide n (swapXY w) (swapXY b) ↔ SameSide n w b := by
  unfold SameSide swapXY; tauto

theorem sameSide_flipY {n : ℕ} (hn : 1 ≤ n) {w b : Pt} :
    SameSide n (flipY n w) (flipY n b) ↔ SameSide n w b := by
  have hw : flipY n w = swapXY (flipX n (swapXY w)) := by unfold flipX flipY swapXY; rfl
  have hb : flipY n b = swapXY (flipX n (swapXY b)) := by unfold flipX flipY swapXY; rfl
  rw [hw, hb, sameSide_swapXY, sameSide_flipX hn, sameSide_swapXY]

theorem sameSide_applyRot {n : ℕ} (hn : 1 ≤ n) (t : Fin 8) (w b : Pt) :
    SameSide n (applyRot n t w) (applyRot n t b) ↔ SameSide n w b := by
  unfold applyRot
  rcases t with ⟨v, hv⟩
  interval_cases v <;> simp [sameSide_flipX hn, sameSide_flipY hn, sameSide_swapXY]

theorem start_applyRot {n : ℕ} (t : Fin 8) (w q b : Pt) :
    Start n (applyRot n t w) (applyRot n t q) (applyRot n t b) ↔ Start n w q b := by
  unfold applyRot
  rcases t with ⟨v, hv⟩
  interval_cases v <;> simp [start_flipX, start_flipY, start_swapXY]

theorem win_applyRot {n k : ℕ} (t : Fin 8) (w q b : Pt) :
    Win n k (applyRot n t w) (applyRot n t q) (applyRot n t b) ↔ Win n k w q b := by
  unfold applyRot
  rcases t with ⟨v, hv⟩
  interval_cases v <;> simp [win_flipX, win_flipY, win_swapXY]

/-- Linear D4 rotation on relative offsets (matches `P::rot` in helm.cpp). -/
def rotRel (t : Fin 8) (p : Pt) : Pt :=
  let a := if t.val % 2 = 1 then -p.1 else p.1
  let b := if (t.val / 2) % 2 = 1 then -p.2 else p.2
  if t.val / 4 = 1 then (b, a) else (a, b)

theorem applyRot_sub {n : ℕ} (t : Fin 8) (w b : Pt) :
    ((applyRot n t w).1 - (applyRot n t b).1, (applyRot n t w).2 - (applyRot n t b).2) =
    rotRel t (w.1 - b.1, w.2 - b.2) := by
  unfold applyRot rotRel flipX flipY swapXY
  rcases t with ⟨v, hv⟩
  interval_cases v <;> ext <;> simp

/-- Canonical D4 rotation mapping any on-board square b to 0 ≤ x ≤ y ≤ halfS n. -/
def canonRot (n : ℕ) (b : Pt) : Fin 8 :=
  let s : ℤ := halfS n
  let b0 : ℕ := if b.1 > s then 1 else 0
  let x1 : ℤ := if b.1 > s then (n : ℤ) - 1 - b.1 else b.1
  let b1 : ℕ := if b.2 > s then 2 else 0
  let y1 : ℤ := if b.2 > s then (n : ℤ) - 1 - b.2 else b.2
  let b2 : ℕ := if x1 > y1 then 4 else 0
  ⟨b0 + b1 + b2, by dsimp only [b0, b1, b2]; split_ifs <;> omega⟩

theorem applyRot_canonRot {n : ℕ} (hn : 1 ≤ n) {b : Pt} (hb : OnBoard n b) :
    let b' := applyRot n (canonRot n b) b
    0 ≤ b'.1 ∧ b'.1 ≤ b'.2 ∧ b'.2 ≤ (halfS n : ℤ) := by
  rcases hb with ⟨h1, h2, h3, h4⟩
  have hsp : 2 * (halfS n : ℤ) + parP n = (n : ℤ) - 1 := by unfold halfS parP; omega
  have hp : (parP n : ℤ) = 0 ∨ (parP n : ℤ) = 1 := by unfold parP; omega
  unfold canonRot applyRot flipX flipY swapXY
  dsimp only
  split_ifs <;> simp_all <;> omega

/-! ### Part 2: Abstract Helm Geometry (M = 6, J = 7, L = 8, A = 8, D = 8, G = 12) -/

def pnorm (p : Pt) : ℤ := max |p.1| |p.2|

def trunc7 (x : ℤ) : ℤ := max (-7) (min 7 x)

def realRay (r w : Pt) : Prop :=
  ¬ (trunc7 r.1 = trunc7 w.1 ∧ trunc7 r.2 = trunc7 w.2)

def ray (r b u : Pt) : Prop :=
  r ≠ b ∧
  ((r.1 = b.1 ∧ ¬ (r.1 = u.1 ∧ between r.2 u.2 b.2)) ∨
   (r.2 = b.2 ∧ ¬ (r.2 = u.2 ∧ between r.1 u.1 b.1)))

def unroll1 (ri : ℤ) (bi : ℤ) : ℤ :=
  if |ri| = 8 then (if ri < 0 ∧ bi < 7 then -bi else if ri < 0 then -8 else 8) else ri

def clip1 (x d : ℤ) : List ℤ :=
  if |x| = 8 then [x]
  else if |x| = 7 ∧ d * x > 0 then [trunc7 (x - d), x]
  else [trunc7 (x - d)]

def withinZ (u r : Pt) (za zd : ℕ) : Prop :=
  0 ≤ min u.1 (trunc7 r.1) + min (za : ℤ) 7 ∧
  0 ≤ min u.2 (trunc7 r.2) + min ((za + zd : ℕ) : ℤ) 7

def bucketZ (a d g : ℤ) : ℕ × ℕ × ℕ :=
  (min a.toNat 8, min d.toNat 8, min g.toNat 12)

def validZone (za zd zg : ℕ) : Prop :=
  za ≤ 8 ∧ zd ≤ 8 ∧ zg ≤ 12 ∧ (za = 8 ∨ zd = 8 ∨ zg = 12 ∨ 12 ≤ za + zd + zg)

def isRep (za zd zg ra rd rg : ℕ) : Prop :=
  (if za = 8 then ra = 8 ∨ ra = 9 else ra = za) ∧
  (if zd = 8 then rd = 8 ∨ rd = 9 ∨ rd = 10 else rd = zd) ∧
  (if zg = 12 then rg = 12 ∨ rg = 13 else rg = zg) ∧
  (12 ≤ ra + rd + rg ∨ ra > 8 ∨ rd = 10 ∨ rg = 13)

def kingDirs : List Pt :=
  [(-1,-1), (-1,0), (-1,1), (0,-1), (0,1), (1,-1), (1,0), (1,1)]

/-- Concrete-to-abstract rook matching relation (exact up to ±6, clipped at ±7, edge at ±8). -/
def MatchesCoord (n : ℕ) (bi qi ri : ℤ) : Prop :=
  (ri = -8 ∧ qi = 0 ∧ 7 ≤ bi) ∨
  (ri = 8  ∧ qi = (n : ℤ) - 1) ∨
  (ri = -7 ∧ qi - bi ≤ -7) ∨
  (ri = 7  ∧ 7 ≤ qi - bi) ∨
  (-6 ≤ ri ∧ ri ≤ 6 ∧ qi - bi = ri)

def MatchesRook (n : ℕ) (b q r : Pt) : Prop :=
  MatchesCoord n b.1 q.1 r.1 ∧ MatchesCoord n b.2 q.2 r.2

def encCoord (n : ℕ) (bi qi : ℤ) : ℤ :=
  if qi = 0 ∧ 7 ≤ bi then -8
  else if qi = (n : ℤ) - 1 then 8
  else trunc7 (qi - bi)

def decCoord (n : ℕ) (bi ri : ℤ) : ℤ :=
  if ri = -8 then 0
  else if ri = 8 then (n : ℤ) - 1
  else bi + ri

theorem matchesCoord_encCoord {n : ℕ} (hn : 25 ≤ n) {bi qi : ℤ}
    (_hbi : 0 ≤ bi) (hbs : bi ≤ halfS n) (_hq0 : 0 ≤ qi) (_hqn : qi < n) :
    MatchesCoord n bi qi (encCoord n bi qi) := by
  have hs12 : 12 ≤ (halfS n : ℤ) := by unfold halfS; omega
  have hsp : 2 * (halfS n : ℤ) + parP n = (n : ℤ) - 1 := by unfold halfS parP; omega
  unfold MatchesCoord encCoord trunc7
  split_ifs <;> omega

theorem matchesCoord_decCoord {n : ℕ} (hn : 25 ≤ n) {bi ri : ℤ}
    (hbi : 0 ≤ bi) (hbs : bi ≤ halfS n) (hlo : -8 ≤ ri) (hhi : ri ≤ 8)
    (hwi : 0 ≤ trunc7 ri + min bi 7) :
    MatchesCoord n bi (decCoord n bi ri) ri ∧ 0 ≤ decCoord n bi ri ∧ decCoord n bi ri < n := by
  have hs12 : 12 ≤ (halfS n : ℤ) := by unfold halfS; omega
  have hsp : 2 * (halfS n : ℤ) + parP n = (n : ℤ) - 1 := by unfold halfS parP; omega
  unfold trunc7 at hwi
  unfold MatchesCoord decCoord
  split_ifs <;> omega

theorem matchesCoord_bounds {n : ℕ} (hn : 25 ≤ n) {bi qi ri : ℤ}
    (_hbi : 0 ≤ bi) (hbs : bi ≤ halfS n) (hm : MatchesCoord n bi qi ri) :
    -8 ≤ ri ∧ ri ≤ 8 ∧
    (ri = -8 → qi - bi ≤ -7) ∧
    (ri = 8  → 12 ≤ qi - bi) ∧
    (ri = -7 → qi - bi ≤ -7) ∧
    (ri = 7  → 7 ≤ qi - bi) ∧
    (-6 ≤ ri → ri ≤ 6 → qi - bi = ri) := by
  have hs12 : 12 ≤ (halfS n : ℤ) := by unfold halfS; omega
  have hsp : 2 * (halfS n : ℤ) + parP n = (n : ℤ) - 1 := by unfold halfS parP; omega
  rcases hm with ⟨rfl, hq, hb⟩ | ⟨rfl, hq⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨h1, h2, h3⟩ <;> omega

theorem matchesCoord_within {n : ℕ} {bi qi ri : ℤ} (hq0 : 0 ≤ qi) (hbi : 0 ≤ bi)
    (hm : MatchesCoord n bi qi ri) :
    0 ≤ trunc7 ri + min bi 7 := by
  unfold trunc7; rcases hm with ⟨rfl, _, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨_, _, _⟩ <;> omega

theorem matchesCoord_ne_of_small {n : ℕ} (hn : 25 ≤ n) {bi qi ri ui : ℤ}
    (hbi : 0 ≤ bi) (hbs : bi ≤ halfS n) (hu : |ui| ≤ 6) (hm : MatchesCoord n bi qi ri) :
    (qi - bi = ui ↔ ri = ui) ∧ (qi - bi < ui ↔ ri < ui) ∧ (ui < qi - bi ↔ ui < ri) := by
  obtain ⟨_, _, h1, h2, h3, h4, h5⟩ := matchesCoord_bounds hn hbi hbs hm
  simp only [abs] at hu
  rcases hm with ⟨rfl, _, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨_, _, _⟩ <;> omega

theorem ray_iff_attacked {n : ℕ} (hn : 25 ≤ n) {w q b u r : Pt}
    (hb0 : 0 ≤ b.1) (hb1 : b.1 ≤ b.2) (hbs : b.2 ≤ halfS n)
    (hu : u = (w.1 - b.1, w.2 - b.2)) (hu6 : pnorm u ≤ 6)
    (hm : MatchesRook n b q r) :
    ray r (0, 0) u ↔ Attacked w q b := by
  unfold pnorm at hu6; simp only [abs] at hu6
  have hux : |u.1| ≤ 6 := by simp only [abs]; omega
  have huy : |u.2| ≤ 6 := by simp only [abs]; omega
  have h0x : |(0 : ℤ)| ≤ 6 := by simp
  have h0y : |(0 : ℤ)| ≤ 6 := by simp
  obtain ⟨hx0, hxl0, hxg0⟩ := matchesCoord_ne_of_small hn hb0 (by omega) h0x hm.1
  obtain ⟨hy0, hyl0, hyg0⟩ := matchesCoord_ne_of_small hn (by omega) hbs h0y hm.2
  obtain ⟨hxu, hxlu, hxgu⟩ := matchesCoord_ne_of_small hn hb0 (by omega) hux hm.1
  obtain ⟨hyu, hylu, hygu⟩ := matchesCoord_ne_of_small hn (by omega) hbs huy hm.2
  have hw1 : w.1 - b.1 = u.1 := by rw [hu]
  have hw2 : w.2 - b.2 = u.2 := by rw [hu]
  unfold ray Attacked Reach; rw [slide_iff]
  constructor
  · rintro ⟨hne, ⟨hrx, hnb⟩ | ⟨hry, hnb⟩⟩
    · left
      have hqx : q.1 = b.1 := by omega
      have hqy : q.2 ≠ b.2 := by intro h; exact hne (Prod.ext hrx (hy0.mp (by omega)))
      refine ⟨hqx, hqy, ?_⟩
      intro y hy hwy
      have hw1' : w.1 = q.1 := (congrArg Prod.fst hwy).symm
      have hw2' : w.2 = y := (congrArg Prod.snd hwy).symm
      apply hnb; refine ⟨by omega, ?_⟩
      unfold between at hy ⊢; omega
    · right
      have hqy : q.2 = b.2 := by omega
      have hqx : q.1 ≠ b.1 := by intro h; exact hne (Prod.ext (hx0.mp (by omega)) hry)
      refine ⟨hqy, hqx, ?_⟩
      intro x hx hwx
      have hw1' : w.1 = x := (congrArg Prod.fst hwx).symm
      have hw2' : w.2 = q.2 := (congrArg Prod.snd hwx).symm
      apply hnb; refine ⟨by omega, ?_⟩
      unfold between at hx ⊢; omega
  · rintro (⟨hqx, hqy, hnb⟩ | ⟨hqy, hqx, hnb⟩)
    · have hrx : r.1 = 0 := hx0.mp (by omega)
      have hry : r.2 ≠ 0 := fun h => hqy (by have := hy0.mpr h; omega)
      refine ⟨fun h => hry (congrArg Prod.snd h), Or.inl ⟨hrx, ?_⟩⟩
      rintro ⟨hru, hbet⟩
      have hw1' : w.1 = q.1 := by omega
      apply hnb w.2 ?_ (Prod.ext hw1'.symm rfl)
      unfold between at hbet ⊢; omega
    · have hry : r.2 = 0 := hy0.mp (by omega)
      have hrx : r.1 ≠ 0 := fun h => hqx (by have := hx0.mpr h; omega)
      refine ⟨fun h => hrx (congrArg Prod.fst h), Or.inr ⟨hry, ?_⟩⟩
      rintro ⟨hru, hbet⟩
      have hw2' : w.2 = q.2 := by omega
      apply hnb w.1 ?_ (Prod.ext rfl hw2'.symm)
      unfold between at hbet ⊢; omega

theorem ray_target_iff_attacked {n : ℕ} (hn : 25 ≤ n) {w q b v u r : Pt}
    (hb0 : 0 ≤ b.1) (hb1 : b.1 ≤ b.2) (hbs : b.2 ≤ halfS n)
    (hu : u = (w.1 - b.1, w.2 - b.2)) (hu6 : pnorm u ≤ 6)
    (hvb : cheb (v.1 - b.1, v.2 - b.2) (0, 0) = 1)
    (hm : MatchesRook n b q r) :
    ray r (v.1 - b.1, v.2 - b.2) u ↔ Attacked w q v := by
  unfold pnorm at hu6; unfold cheb at hvb; simp only [abs] at hu6 hvb
  have hux : |u.1| ≤ 6 := by simp only [abs]; omega
  have huy : |u.2| ≤ 6 := by simp only [abs]; omega
  have hvx : |v.1 - b.1| ≤ 6 := by simp only [abs]; omega
  have hvy : |v.2 - b.2| ≤ 6 := by simp only [abs]; omega
  obtain ⟨hx0, hxl0, hxg0⟩ := matchesCoord_ne_of_small hn hb0 (by omega) hvx hm.1
  obtain ⟨hy0, hyl0, hyg0⟩ := matchesCoord_ne_of_small hn (by omega) hbs hvy hm.2
  obtain ⟨hxu, hxlu, hxgu⟩ := matchesCoord_ne_of_small hn hb0 (by omega) hux hm.1
  obtain ⟨hyu, hylu, hygu⟩ := matchesCoord_ne_of_small hn (by omega) hbs huy hm.2
  have hw1 : w.1 - b.1 = u.1 := by rw [hu]
  have hw2 : w.2 - b.2 = u.2 := by rw [hu]
  unfold ray Attacked Reach; rw [slide_iff]
  constructor
  · rintro ⟨hne, ⟨hrx, hnb⟩ | ⟨hry, hnb⟩⟩
    · left
      have hqx : q.1 = v.1 := by have := hx0.mpr hrx; omega
      have hqy : q.2 ≠ v.2 := by intro h; exact hne (Prod.ext hrx (hy0.mp (by omega)))
      refine ⟨hqx, hqy, ?_⟩
      intro y hy hwy
      have hw1' : w.1 = q.1 := (congrArg Prod.fst hwy).symm
      have hw2' : w.2 = y := (congrArg Prod.snd hwy).symm
      apply hnb; refine ⟨by omega, ?_⟩
      unfold between at hy ⊢; omega
    · right
      have hqy : q.2 = v.2 := by have := hy0.mpr hry; omega
      have hqx : q.1 ≠ v.1 := by intro h; exact hne (Prod.ext (hx0.mp (by omega)) hry)
      refine ⟨hqy, hqx, ?_⟩
      intro x hx hwx
      have hw1' : w.1 = x := (congrArg Prod.fst hwx).symm
      have hw2' : w.2 = q.2 := (congrArg Prod.snd hwx).symm
      apply hnb; refine ⟨by omega, ?_⟩
      unfold between at hx ⊢; omega
  · rintro (⟨hqx, hqy, hnb⟩ | ⟨hqy, hqx, hnb⟩)
    · have hrx : r.1 = v.1 - b.1 := hx0.mp (by omega)
      have hry : r.2 ≠ v.2 - b.2 := fun h => hqy (by have := hy0.mpr h; omega)
      refine ⟨fun h => hry (congrArg Prod.snd h), Or.inl ⟨hrx, ?_⟩⟩
      rintro ⟨hru, hbet⟩
      have hw1' : w.1 = q.1 := by omega
      apply hnb w.2 ?_ (Prod.ext hw1'.symm rfl)
      unfold between at hbet ⊢; omega
    · have hry : r.2 = v.2 - b.2 := hy0.mp (by omega)
      have hrx : r.1 ≠ v.1 - b.1 := fun h => hqx (by have := hx0.mpr h; omega)
      refine ⟨fun h => hrx (congrArg Prod.fst h), Or.inr ⟨hry, ?_⟩⟩
      rintro ⟨hru, hbet⟩
      have hw2' : w.2 = q.2 := by omega
      apply hnb w.1 ?_ (Prod.ext rfl hw2'.symm)
      unfold between at hbet ⊢; omega

private theorem decCoord_ne_of_realRay {n : ℕ} (hn : 25 ≤ n) {bi qi ri ri' : ℤ}
    (_hbi : 0 ≤ bi) (hbs : bi ≤ halfS n)
    (hm : MatchesCoord n bi qi ri) (hm' : MatchesCoord n bi (decCoord n bi ri') ri')
    (hne : trunc7 ri ≠ trunc7 ri') :
    decCoord n bi ri' ≠ qi := by
  have hs12 : 12 ≤ (halfS n : ℤ) := by unfold halfS; omega
  have hsp : 2 * (halfS n : ℤ) + parP n = (n : ℤ) - 1 := by unfold halfS parP; omega
  unfold trunc7 at hne
  rcases hm with ⟨rfl, hq, _⟩ | ⟨rfl, hq⟩ | ⟨rfl, hq⟩ | ⟨rfl, hq⟩ | ⟨h1, h2, hq⟩ <;>
    rcases hm' with ⟨rfl, hq', _⟩ | ⟨rfl, hq'⟩ | ⟨rfl, hq'⟩ | ⟨rfl, hq'⟩ | ⟨h1', h2', hq'⟩ <;>
    omega

/-- Concrete legality of a lifted rook slide from r to r'. -/
theorem wmove_of_rook_slide {n : ℕ} (hn : 25 ≤ n) {w q b u r r' : Pt}
    (st : Start n w q b) (hb0 : 0 ≤ b.1) (hb1 : b.1 ≤ b.2) (hbs : b.2 ≤ halfS n)
    (hu : u = (w.1 - b.1, w.2 - b.2)) (hu6 : pnorm u ≤ 6)
    (hm : MatchesRook n b q r)
    (hr'b : -8 ≤ r'.1 ∧ r'.1 ≤ 8 ∧ -8 ≤ r'.2 ∧ r'.2 ≤ 8)
    (hr'ne0 : r' ≠ (0, 0)) (hr'neu : r' ≠ u)
    (hrr : realRay r r') (hru : ray r r' u) (hr0 : ray r r' (0, 0))
    (hwi : 0 ≤ trunc7 r'.1 + min b.1 7 ∧ 0 ≤ trunc7 r'.2 + min b.2 7) :
    let q' := if r'.2 = r.2 then (decCoord n b.1 r'.1, q.2) else (q.1, decCoord n b.2 r'.2)
    WMove n w q b w q' ∧ MatchesRook n b q' r' := by
  have hs12 : 12 ≤ (halfS n : ℤ) := by unfold halfS; omega
  have hsp : 2 * (halfS n : ℤ) + parP n = (n : ℤ) - 1 := by unfold halfS parP; omega
  unfold pnorm at hu6; simp only [abs] at hu6
  have hux : |u.1| ≤ 6 := by simp only [abs]; omega
  have huy : |u.2| ≤ 6 := by simp only [abs]; omega
  have h0x : |(0 : ℤ)| ≤ 6 := by simp
  obtain ⟨hx0, hxl0, hxg0⟩ := matchesCoord_ne_of_small hn hb0 (by omega) h0x hm.1
  obtain ⟨hy0, hyl0, hyg0⟩ := matchesCoord_ne_of_small hn (by omega) hbs h0x hm.2
  obtain ⟨hxu, hxlu, hxgu⟩ := matchesCoord_ne_of_small hn hb0 (by omega) hux hm.1
  obtain ⟨hyu, hylu, hygu⟩ := matchesCoord_ne_of_small hn (by omega) hbs huy hm.2
  have hw1 : w.1 - b.1 = u.1 := by rw [hu]
  have hw2 : w.2 - b.2 = u.2 := by rw [hu]
  rcases hru with ⟨hneq, ⟨hxeq, hnbu⟩ | ⟨hyeq, hnbu⟩⟩
  · -- Vertical slide: r.1 = r'.1, r.2 ≠ r'.2
    have hyne : r'.2 ≠ r.2 := fun h => hneq (Prod.ext hxeq h.symm)
    dsimp only; rw [if_neg hyne]
    obtain ⟨hm2', hlo2, hhi2⟩ := matchesCoord_decCoord hn (by omega) hbs hr'b.2.2.1 hr'b.2.2.2 hwi.2
    have htr_ne : trunc7 r.2 ≠ trunc7 r'.2 := fun h => hrr ⟨by rw [hxeq], h⟩
    have hq2ne : decCoord n b.2 r'.2 ≠ q.2 := decCoord_ne_of_realRay hn (by omega) hbs hm.2 hm2' htr_ne
    have hnb0 : ¬ (r.1 = 0 ∧ between r.2 0 r'.2) := by
      rcases hr0 with ⟨_, ⟨_, h⟩ | ⟨h2, _⟩⟩
      · exact h
      · exfalso; exact hyne h2.symm
    refine ⟨wmove_rook_vert st (decCoord n b.2 r'.2) hlo2 hhi2 hq2ne ?_ ?_, ⟨hxeq ▸ hm.1, hm2'⟩⟩
    · by_cases hwx : w.1 ≠ q.1
      · exact Or.inl hwx
      · right; push Not at hwx
        have hrxu : r.1 = u.1 := hxu.mp (by omega)
        have hne_y : w.2 ≠ decCoord n b.2 r'.2 := by
          intro heq
          obtain ⟨hmu, _, _⟩ := matchesCoord_ne_of_small hn (by omega) hbs huy hm2'
          have : r'.2 = u.2 := hmu.mp (by omega)
          exact hr'neu (Prod.ext (by omega) this)
        refine ⟨hne_y, ?_⟩
        intro hbet; apply hnbu; refine ⟨hrxu, ?_⟩
        obtain ⟨_, hlu', hgu'⟩ := matchesCoord_ne_of_small hn (by omega) hbs huy hm2'
        unfold between at hbet ⊢; omega
    · by_cases hbx : b.1 ≠ q.1
      · exact Or.inl hbx
      · right; push Not at hbx
        have hrx0 : r.1 = 0 := hx0.mp (by omega)
        have hne_y : b.2 ≠ decCoord n b.2 r'.2 := by
          intro heq
          obtain ⟨hm0, _, _⟩ := matchesCoord_ne_of_small hn (by omega) hbs h0x hm2'
          have : r'.2 = 0 := hm0.mp (by omega)
          exact hr'ne0 (Prod.ext (by omega) this)
        refine ⟨hne_y, ?_⟩
        intro hbet; apply hnb0; refine ⟨hrx0, ?_⟩
        obtain ⟨_, hl0', hg0'⟩ := matchesCoord_ne_of_small hn (by omega) hbs h0x hm2'
        unfold between at hbet ⊢; omega
  · -- Horizontal slide: r.2 = r'.2, r.1 ≠ r'.1
    have hxne : r'.1 ≠ r.1 := fun h => hneq (Prod.ext h.symm hyeq)
    dsimp only; rw [if_pos hyeq.symm]
    obtain ⟨hm1', hlo1, hhi1⟩ := matchesCoord_decCoord hn hb0 (by omega) hr'b.1 hr'b.2.1 hwi.1
    have htr_ne : trunc7 r.1 ≠ trunc7 r'.1 := fun h => hrr ⟨h, by rw [hyeq]⟩
    have hq1ne : decCoord n b.1 r'.1 ≠ q.1 := decCoord_ne_of_realRay hn hb0 (by omega) hm.1 hm1' htr_ne
    have hnb0 : ¬ (r.2 = 0 ∧ between r.1 0 r'.1) := by
      rcases hr0 with ⟨_, ⟨h1, _⟩ | ⟨_, h⟩⟩
      · exfalso; exact hxne h1.symm
      · exact h
    refine ⟨wmove_rook_horiz st (decCoord n b.1 r'.1) hlo1 hhi1 hq1ne ?_ ?_, ⟨hm1', hyeq ▸ hm.2⟩⟩
    · by_cases hwy : w.2 ≠ q.2
      · exact Or.inl hwy
      · right; push Not at hwy
        have hryu : r.2 = u.2 := hyu.mp (by omega)
        have hne_x : w.1 ≠ decCoord n b.1 r'.1 := by
          intro heq
          obtain ⟨hmu, _, _⟩ := matchesCoord_ne_of_small hn hb0 (by omega) hux hm1'
          have : r'.1 = u.1 := hmu.mp (by omega)
          exact hr'neu (Prod.ext this (by omega))
        refine ⟨hne_x, ?_⟩
        intro hbet; apply hnbu; refine ⟨hryu, ?_⟩
        obtain ⟨_, hlu', hgu'⟩ := matchesCoord_ne_of_small hn hb0 (by omega) hux hm1'
        unfold between at hbet ⊢; omega
    · by_cases hby : b.2 ≠ q.2
      · exact Or.inl hby
      · right; push Not at hby
        have hry0 : r.2 = 0 := hy0.mp (by omega)
        have hne_x : b.1 ≠ decCoord n b.1 r'.1 := by
          intro heq
          obtain ⟨hm0, _, _⟩ := matchesCoord_ne_of_small hn hb0 (by omega) h0x hm1'
          have : r'.1 = 0 := hm0.mp (by omega)
          exact hr'ne0 (Prod.ext this (by omega))
        refine ⟨hne_x, ?_⟩
        intro hbet; apply hnb0; refine ⟨hry0, ?_⟩
        obtain ⟨_, hl0', hg0'⟩ := matchesCoord_ne_of_small hn hb0 (by omega) h0x hm1'
        unfold between at hbet ⊢; omega

/-- Clipping after a 1-step Black King move preserves MatchesCoord (up to unroll on edge re-entry). -/
theorem exists_clip_matchesCoord {n : ℕ} (_hn : 25 ≤ n) {bi qi ri d : ℤ}
    (_hbi : 0 ≤ bi) (_hbs : bi ≤ halfS n) (hd : -1 ≤ d ∧ d ≤ 1) (_hbi' : 0 ≤ bi + d)
    (hm : MatchesCoord n bi qi ri) :
    ∃ r1 ∈ clip1 ri d,
      (r1 = -8 ∧ qi = 0 ∧ 6 ≤ bi + d) ∨
      (r1 = 8  ∧ qi = (n : ℤ) - 1) ∨
      (r1 = -7 ∧ qi - (bi + d) ≤ -7) ∨
      (r1 = 7  ∧ 7 ≤ qi - (bi + d)) ∨
      (-6 ≤ r1 ∧ r1 ≤ 6 ∧ qi - (bi + d) = r1) := by
  unfold clip1 trunc7
  rcases hm with ⟨rfl, hq, hb⟩ | ⟨rfl, hq⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨h1, h2, h3⟩
  · exact ⟨-8, by simp, Or.inl ⟨rfl, hq, by omega⟩⟩
  · exact ⟨8, by simp, Or.inr (Or.inl ⟨rfl, hq⟩)⟩
  · by_cases hdm : d = -1
    · subst hdm
      by_cases h6 : qi - (bi + (-1)) = -6
      · exact ⟨-6, by decide, Or.inr (Or.inr (Or.inr (Or.inr ⟨by omega, by omega, h6⟩)))⟩
      · exact ⟨-7, by decide, Or.inr (Or.inr (Or.inl ⟨rfl, by omega⟩))⟩
    · refine ⟨-7, ?_, Or.inr (Or.inr (Or.inl ⟨rfl, by omega⟩))⟩
      have hd01 : d = 0 ∨ d = 1 := by omega
      rcases hd01 with rfl | rfl <;> decide
  · by_cases hdp : d = 1
    · subst hdp
      by_cases h6 : qi - (bi + 1) = 6
      · exact ⟨6, by decide, Or.inr (Or.inr (Or.inr (Or.inr ⟨by omega, by omega, h6⟩)))⟩
      · exact ⟨7, by decide, Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, by omega⟩)))⟩
    · refine ⟨7, ?_, Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, by omega⟩)))⟩
      have hd01 : d = 0 ∨ d = -1 := by omega
      rcases hd01 with rfl | rfl <;> decide
  · refine ⟨max (-7) (min 7 (ri - d)), ?_, ?_⟩
    · have hne8 : |ri| ≠ 8 := by simp only [abs]; omega
      have hne7 : |ri| ≠ 7 := by simp only [abs]; omega
      rw [if_neg hne8, if_neg (fun h => hne7 h.1)]; simp
    · by_cases hm7 : ri - d ≤ -7
      · exact Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩))
      · by_cases hp7 : 7 ≤ ri - d
        · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩)))
        · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨by omega, by omega, by omega⟩)))

/-- Unrolling after D4 canonicalization restores exact MatchesCoord! -/
theorem matchesCoord_rot_unroll {n : ℕ} (hn : 25 ≤ n) (t : Fin 8) {b q r : Pt}
    (_hb : OnBoard n b) (hb' : 0 ≤ (applyRot n t b).1 ∧ (applyRot n t b).1 ≤ (applyRot n t b).2 ∧ (applyRot n t b).2 ≤ halfS n)
    (h1 : (r.1 = -8 ∧ q.1 = 0 ∧ 6 ≤ b.1) ∨ (r.1 = 8 ∧ q.1 = (n : ℤ) - 1) ∨
          (r.1 = -7 ∧ q.1 - b.1 ≤ -7) ∨ (r.1 = 7 ∧ 7 ≤ q.1 - b.1) ∨ (-6 ≤ r.1 ∧ r.1 ≤ 6 ∧ q.1 - b.1 = r.1))
    (h2 : (r.2 = -8 ∧ q.2 = 0 ∧ 6 ≤ b.2) ∨ (r.2 = 8 ∧ q.2 = (n : ℤ) - 1) ∨
          (r.2 = -7 ∧ q.2 - b.2 ≤ -7) ∨ (r.2 = 7 ∧ 7 ≤ q.2 - b.2) ∨ (-6 ≤ r.2 ∧ r.2 ≤ 6 ∧ q.2 - b.2 = r.2)) :
    let rr := rotRel t r
    let b' := applyRot n t b
    MatchesRook n b' (applyRot n t q) (unroll1 rr.1 b'.1, unroll1 rr.2 b'.2) := by
  have hs12 : 12 ≤ (halfS n : ℤ) := by unfold halfS; omega
  have hsp : 2 * (halfS n : ℤ) + parP n = (n : ℤ) - 1 := by unfold halfS parP; omega
  -- Helper for 1D flip:
  have hflip : ∀ {bi qi ri : ℤ},
      ((ri = -8 ∧ qi = 0 ∧ 6 ≤ bi) ∨ (ri = 8 ∧ qi = (n : ℤ) - 1) ∨
       (ri = -7 ∧ qi - bi ≤ -7) ∨ (ri = 7 ∧ 7 ≤ qi - bi) ∨ (-6 ≤ ri ∧ ri ≤ 6 ∧ qi - bi = ri)) →
      0 ≤ (n : ℤ) - 1 - bi → (n : ℤ) - 1 - bi ≤ halfS n →
      MatchesCoord n ((n : ℤ) - 1 - bi) ((n : ℤ) - 1 - qi) (unroll1 (-ri) ((n : ℤ) - 1 - bi)) := by
    intro bi qi ri h _ _
    unfold MatchesCoord unroll1; simp only [abs]
    rcases h with ⟨rfl, hq, _⟩ | ⟨rfl, hq⟩ | ⟨rfl, hq⟩ | ⟨rfl, hq⟩ | ⟨_, _, hq⟩ <;> split_ifs <;> omega
  have hkeep : ∀ {bi qi ri : ℤ},
      ((ri = -8 ∧ qi = 0 ∧ 6 ≤ bi) ∨ (ri = 8 ∧ qi = (n : ℤ) - 1) ∨
       (ri = -7 ∧ qi - bi ≤ -7) ∨ (ri = 7 ∧ 7 ≤ qi - bi) ∨ (-6 ≤ ri ∧ ri ≤ 6 ∧ qi - bi = ri)) →
      0 ≤ bi → bi ≤ halfS n →
      MatchesCoord n bi qi (unroll1 ri bi) := by
    intro bi qi ri h _ _
    unfold MatchesCoord unroll1; simp only [abs]
    rcases h with ⟨rfl, hq, _⟩ | ⟨rfl, hq⟩ | ⟨rfl, hq⟩ | ⟨rfl, hq⟩ | ⟨_, _, hq⟩ <;> split_ifs <;> omega
  unfold MatchesRook rotRel
  unfold applyRot flipX flipY swapXY at hb' ⊢
  rcases t with ⟨v, hv⟩
  interval_cases v <;> simp only [Nat.reduceMod, Nat.reduceDiv, Nat.zero_ne_one, ↓reduceIte] at hb' ⊢
  · exact ⟨hkeep h1 hb'.1 (by omega), hkeep h2 (by omega) hb'.2.2⟩
  · exact ⟨hflip h1 hb'.1 (by omega), hkeep h2 (by omega) hb'.2.2⟩
  · exact ⟨hkeep h1 hb'.1 (by omega), hflip h2 (by omega) hb'.2.2⟩
  · exact ⟨hflip h1 hb'.1 (by omega), hflip h2 (by omega) hb'.2.2⟩
  · exact ⟨hkeep h2 hb'.1 (by omega), hkeep h1 (by omega) hb'.2.2⟩
  · exact ⟨hkeep h2 hb'.1 (by omega), hflip h1 (by omega) hb'.2.2⟩
  · exact ⟨hflip h2 hb'.1 (by omega), hkeep h1 (by omega) hb'.2.2⟩
  · exact ⟨hflip h2 hb'.1 (by omega), hflip h1 (by omega) hb'.2.2⟩

private theorem applyRot_canonRot_eq (n : ℕ) (p : Pt) :
    let x1 := if p.1 > (halfS n : ℤ) then (n : ℤ) - 1 - p.1 else p.1
    let y1 := if p.2 > (halfS n : ℤ) then (n : ℤ) - 1 - p.2 else p.2
    applyRot n (canonRot n p) p = if x1 > y1 then (y1, x1) else (x1, y1) := by
  unfold canonRot applyRot flipX flipY swapXY
  dsimp only
  by_cases h1 : p.1 > (halfS n : ℤ) <;> by_cases h2 : p.2 > (halfS n : ℤ) <;>
    simp only [h1, h2, ↓reduceIte]
  · by_cases h3 : (n : ℤ) - 1 - p.1 > (n : ℤ) - 1 - p.2 <;> simp [h3]
  · by_cases h3 : (n : ℤ) - 1 - p.1 > p.2 <;> simp [h3]
  · by_cases h3 : p.1 > (n : ℤ) - 1 - p.2 <;> simp [h3]
  · by_cases h3 : p.1 > p.2 <;> simp [h3]

private theorem fold_coord_bounds {s n c e : ℤ} (hs : 1 ≤ s)
    (hn : 2 * s ≤ n - 1 ∧ n - 1 ≤ 2 * s + 1)
    (_hc0 : 0 ≤ c) (hcs : c ≤ s) (he : -1 ≤ e ∧ e ≤ 1) (hce : 0 ≤ c + e) :
    let x := if c + e > s then n - 1 - (c + e) else c + e
    0 ≤ x ∧ x ≤ s ∧ -1 ≤ x - c ∧ x - c ≤ 1 := by
  dsimp only; split_ifs <;> omega

private theorem rep_step_post {s sR a d g ra rd rg x1 y1 x1R y1R : ℤ}
    (_ha : 0 ≤ a) (_hd : 0 ≤ d) (_hg : 0 ≤ g) (hsum : a + d + g = s) (hsumR : ra + rd + rg = sR)
    (hra : ra ≤ a ∧ (a < 8 → ra = a) ∧ (a = 8 → ra = 8) ∧ (9 ≤ a → ra = 9))
    (hrd : rd ≤ d ∧ (d < 8 → rd = d) ∧ (d = 8 → rd = 8) ∧ (d = 9 → rd = 9) ∧ (10 ≤ d → rd = 10))
    (hrg : rg ≤ g ∧ (g < 12 → rg = g) ∧ (g = 12 → rg = 12) ∧ (13 ≤ g → rg = 13))
    (hxb : 0 ≤ x1 ∧ x1 ≤ s ∧ -1 ≤ x1 - a ∧ x1 - a ≤ 1)
    (hyb : 0 ≤ y1 ∧ y1 ≤ s ∧ -1 ≤ y1 - (a + d) ∧ y1 - (a + d) ≤ 1)
    (hxbR : 0 ≤ x1R ∧ x1R ≤ sR ∧ -1 ≤ x1R - ra ∧ x1R - ra ≤ 1)
    (hybR : 0 ≤ y1R ∧ y1R ≤ sR ∧ -1 ≤ y1R - (ra + rd) ∧ y1R - (ra + rd) ≤ 1)
    (hdx : x1 - a = x1R - ra) (hdy : y1 - (a + d) = y1R - (ra + rd))
    (hgt3 : x1 > y1 ↔ x1R > y1R) :
    let b' := if x1 > y1 then (y1, x1) else (x1, y1)
    let bR := if x1R > y1R then (y1R, x1R) else (x1R, y1R)
    bucketZ b'.1 (b'.2 - b'.1) (s - b'.2) = bucketZ bR.1 (bR.2 - bR.1) (sR - bR.2) ∧
    (11 * b'.1 + 3 * (b'.2 - b'.1)) - (11 * a + 3 * d) =
      (11 * bR.1 + 3 * (bR.2 - bR.1)) - (11 * ra + 3 * rd) ∧
    (b'.1 = 6 ↔ bR.1 = 6) ∧ (b'.2 = 6 ↔ bR.2 = 6) := by
  dsimp only; unfold bucketZ
  by_cases h3 : x1 > y1
  · rw [if_pos h3, if_pos (hgt3.mp h3)]; dsimp only
    have hd1 : d ≤ 1 := by omega
    have hrd_eq : rd = d := hrd.2.1 (by omega)
    clear hrd
    simp only [Prod.mk.injEq]
    refine ⟨⟨by clear hrg; omega, by clear hra hrg; omega, by clear hra; omega⟩,
            by clear hra hrg; omega, by clear hrg; omega, by clear hrg; omega⟩
  · rw [if_neg h3, if_neg (mt hgt3.mpr h3)]; dsimp only
    simp only [Prod.mk.injEq]
    refine ⟨⟨by clear hrd hrg; omega, by clear hra hrg; omega, by clear hra hrd; omega⟩,
            by clear hra hrd hrg; omega, by clear hrd hrg; omega, by clear hrg; omega⟩

set_option maxHeartbeats 400000 in
/-- Representative coverage lemma: every concrete Black step from canonical b = (a, a+d)
    on ANY board n ≥ 25 matches one of the finite `isRep` representatives of `bucketZ a d g`. -/
theorem exists_rep_for_step {n : ℕ} (hn : 25 ≤ n) {a d g : ℤ}
    (ha : 0 ≤ a) (hd : 0 ≤ d) (hg : 0 ≤ g) (hsum : a + d + g = halfS n)
    {e : Pt} (he : e ∈ kingDirs) (hv1 : 0 ≤ a + e.1) (hv2 : 0 ≤ a + d + e.2) :
    let za := min a.toNat 8
    let zd := min d.toNat 8
    let zg := min g.toNat 12
    ∃ ra rd rg : ℕ, isRep za zd zg ra rd rg ∧
      0 ≤ (ra : ℤ) + e.1 ∧ 0 ≤ (ra : ℤ) + (rd : ℤ) + e.2 ∧
      let nRep := 2 * (ra + rd + rg) + 1 + parP n
      let v := (a + e.1, a + d + e.2)
      let vRep := ((ra : ℤ) + e.1, (ra : ℤ) + (rd : ℤ) + e.2)
      let t := canonRot n v
      t = canonRot nRep vRep ∧
      let b' := applyRot n t v
      let bRep' := applyRot nRep t vRep
      bucketZ b'.1 (b'.2 - b'.1) ((halfS n : ℤ) - b'.2) =
        bucketZ bRep'.1 (bRep'.2 - bRep'.1) ((halfS nRep : ℤ) - bRep'.2) ∧
      (11 * b'.1 + 3 * (b'.2 - b'.1)) - (11 * a + 3 * d) =
        (11 * bRep'.1 + 3 * (bRep'.2 - bRep'.1)) - (11 * (ra : ℤ) + 3 * (rd : ℤ)) ∧
      (b'.1 = 6 ↔ bRep'.1 = 6) ∧ (b'.2 = 6 ↔ bRep'.2 = 6) := by
  have hs12 : 12 ≤ (halfS n : ℤ) := by unfold halfS; omega
  have hsp : 2 * (halfS n : ℤ) + parP n = (n : ℤ) - 1 := by unfold halfS parP; omega
  have hp : (parP n : ℤ) = 0 ∨ (parP n : ℤ) = 1 := by unfold parP; omega
  have he_b : -1 ≤ e.1 ∧ e.1 ≤ 1 ∧ -1 ≤ e.2 ∧ e.2 ≤ 1 := by
    simp only [kingDirs, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
  obtain ⟨ra, hra⟩ : ∃ ra : ℕ, (ra : ℤ) ≤ a ∧ (a < 8 → (ra : ℤ) = a) ∧ (a = 8 → (ra : ℤ) = 8) ∧ (9 ≤ a → (ra : ℤ) = 9) :=
    ⟨if a < 8 then a.toNat else if a = 8 then 8 else 9, by split_ifs <;> omega⟩
  obtain ⟨rd, hrd⟩ : ∃ rd : ℕ, (rd : ℤ) ≤ d ∧ (d < 8 → (rd : ℤ) = d) ∧ (d = 8 → (rd : ℤ) = 8) ∧ (d = 9 → (rd : ℤ) = 9) ∧ (10 ≤ d → (rd : ℤ) = 10) :=
    ⟨if d < 8 then d.toNat else if d = 8 then 8 else if d = 9 then 9 else 10, by split_ifs <;> omega⟩
  obtain ⟨rg, hrg⟩ : ∃ rg : ℕ, (rg : ℤ) ≤ g ∧ (g < 12 → (rg : ℤ) = g) ∧ (g = 12 → (rg : ℤ) = 12) ∧ (13 ≤ g → (rg : ℤ) = 13) :=
    ⟨if g < 12 then g.toNat else if g = 12 then 12 else 13, by split_ifs <;> omega⟩
  have hrep : isRep (min a.toNat 8) (min d.toNat 8) (min g.toNat 12) ra rd rg := by
    unfold isRep
    refine ⟨?_, ?_, ?_, ?_⟩
    · clear hrd hrg; split_ifs <;> omega
    · clear hra hrg; split_ifs <;> omega
    · clear hra hrd; split_ifs <;> omega
    · omega
  have hre1 : 0 ≤ (ra : ℤ) + e.1 := by clear hrd hrg; omega
  have hre2 : 0 ≤ (ra : ℤ) + (rd : ℤ) + e.2 := by clear hrg; omega
  set nRep : ℕ := 2 * (ra + rd + rg) + 1 + parP n
  have hs_rep : (halfS nRep : ℤ) = (ra : ℤ) + (rd : ℤ) + (rg : ℤ) := by unfold halfS nRep; omega
  have hsp_rep : (nRep : ℤ) - 1 = 2 * ((ra : ℤ) + (rd : ℤ) + (rg : ℤ)) + parP n := by unfold nRep; omega
  have hs_pos : 1 ≤ (halfS n : ℤ) := by clear hra hrd hrg; omega
  have hsn_b : 2 * (halfS n : ℤ) ≤ (n : ℤ) - 1 ∧ (n : ℤ) - 1 ≤ 2 * (halfS n : ℤ) + 1 := by clear hra hrd hrg; omega
  have ha_le : a ≤ (halfS n : ℤ) := by clear hra hrd hrg; omega
  have had_0 : 0 ≤ a + d := by clear hra hrd hrg; omega
  have had_le : a + d ≤ (halfS n : ℤ) := by clear hra hrd hrg; omega
  have hsR_pos : 1 ≤ (halfS nRep : ℤ) := by clear hra hrd hrg; unfold isRep at hrep; omega
  have hsnR_b : 2 * (halfS nRep : ℤ) ≤ (nRep : ℤ) - 1 ∧ (nRep : ℤ) - 1 ≤ 2 * (halfS nRep : ℤ) + 1 := by clear hra hrd hrg; omega
  have hra_le : (ra : ℤ) ≤ (halfS nRep : ℤ) := by clear hra hrd hrg; omega
  have hrad_le : (ra : ℤ) + (rd : ℤ) ≤ (halfS nRep : ℤ) := by clear hra hrd hrg; omega
  -- Key boolean equivalences (tiny 2-3 branch proof terms for instant kernel checking!):
  have hdg0 : (d + g = 0) ↔ ((rd : ℤ) + (rg : ℤ) = 0) := by clear hra; omega
  have hgt1 : (a + e.1 > (halfS n : ℤ)) ↔ ((ra : ℤ) + e.1 > (halfS nRep : ℤ)) := by
    clear hra hrd hrg; omega
  have hgt2 : (a + d + e.2 > (halfS n : ℤ)) ↔ ((ra : ℤ) + (rd : ℤ) + e.2 > (halfS nRep : ℤ)) := by
    clear hra hrd; omega
  set x1 : ℤ := if a + e.1 > (halfS n : ℤ) then (n : ℤ) - 1 - (a + e.1) else a + e.1
  set y1 : ℤ := if a + d + e.2 > (halfS n : ℤ) then (n : ℤ) - 1 - (a + d + e.2) else a + d + e.2
  set x1R : ℤ := if (ra : ℤ) + e.1 > (halfS nRep : ℤ) then (nRep : ℤ) - 1 - ((ra : ℤ) + e.1) else (ra : ℤ) + e.1
  set y1R : ℤ := if (ra : ℤ) + (rd : ℤ) + e.2 > (halfS nRep : ℤ) then (nRep : ℤ) - 1 - ((ra : ℤ) + (rd : ℤ) + e.2) else (ra : ℤ) + (rd : ℤ) + e.2
  have hdx : x1 - a = x1R - (ra : ℤ) := by
    dsimp only [x1, x1R]; clear hra hrd hrg
    by_cases h : a + e.1 > (halfS n : ℤ)
    · rw [if_pos h, if_pos (hgt1.mp h)]; omega
    · rw [if_neg h, if_neg (mt hgt1.mpr h)]; omega
  have hdy : y1 - (a + d) = y1R - ((ra : ℤ) + (rd : ℤ)) := by
    dsimp only [y1, y1R]; clear hra hrd hrg
    by_cases h : a + d + e.2 > (halfS n : ℤ)
    · rw [if_pos h, if_pos (hgt2.mp h)]; omega
    · rw [if_neg h, if_neg (mt hgt2.mpr h)]; omega
  have hxb : 0 ≤ x1 ∧ x1 ≤ (halfS n : ℤ) ∧ -1 ≤ x1 - a ∧ x1 - a ≤ 1 :=
    fold_coord_bounds hs_pos hsn_b ha ha_le ⟨he_b.1, he_b.2.1⟩ hv1
  have hyb : 0 ≤ y1 ∧ y1 ≤ (halfS n : ℤ) ∧ -1 ≤ y1 - (a + d) ∧ y1 - (a + d) ≤ 1 :=
    fold_coord_bounds hs_pos hsn_b had_0 had_le ⟨he_b.2.2.1, he_b.2.2.2⟩ hv2
  have hxbR : 0 ≤ x1R ∧ x1R ≤ (halfS nRep : ℤ) ∧ -1 ≤ x1R - (ra : ℤ) ∧ x1R - (ra : ℤ) ≤ 1 :=
    fold_coord_bounds hsR_pos hsnR_b (Int.natCast_nonneg ra) hra_le ⟨he_b.1, he_b.2.1⟩ hre1
  have hybR : 0 ≤ y1R ∧ y1R ≤ (halfS nRep : ℤ) ∧ -1 ≤ y1R - ((ra : ℤ) + (rd : ℤ)) ∧ y1R - ((ra : ℤ) + (rd : ℤ)) ≤ 1 :=
    fold_coord_bounds hsR_pos hsnR_b (add_nonneg (Int.natCast_nonneg ra) (Int.natCast_nonneg rd)) hrad_le ⟨he_b.2.2.1, he_b.2.2.2⟩ hre2
  have hgt3 : (x1 > y1) ↔ (x1R > y1R) := by
    clear hra hrg
    have h1 := hxb.2.2; have h2 := hyb.2.2; have h3 := hxbR.2.2; have h4 := hybR.2.2
    clear_value x1 y1 x1R y1R
    omega
  have ht_eq : canonRot n (a + e.1, a + d + e.2) = canonRot nRep ((ra : ℤ) + e.1, (ra : ℤ) + (rd : ℤ) + e.2) := by
    apply Fin.ext; unfold canonRot; dsimp only
    have h1 : (if a + e.1 > (halfS n : ℤ) then (1 : ℕ) else 0) =
              (if (ra : ℤ) + e.1 > (halfS nRep : ℤ) then 1 else 0) := by
      by_cases h : a + e.1 > (halfS n : ℤ)
      · rw [if_pos h, if_pos (hgt1.mp h)]
      · rw [if_neg h, if_neg (mt hgt1.mpr h)]
    have h2 : (if a + d + e.2 > (halfS n : ℤ) then (2 : ℕ) else 0) =
              (if (ra : ℤ) + (rd : ℤ) + e.2 > (halfS nRep : ℤ) then 2 else 0) := by
      by_cases h : a + d + e.2 > (halfS n : ℤ)
      · rw [if_pos h, if_pos (hgt2.mp h)]
      · rw [if_neg h, if_neg (mt hgt2.mpr h)]
    have h3 : (if x1 > y1 then (4 : ℕ) else 0) = (if x1R > y1R then 4 else 0) := by
      by_cases h : x1 > y1
      · rw [if_pos h, if_pos (hgt3.mp h)]
      · rw [if_neg h, if_neg (mt hgt3.mpr h)]
    change _ + _ + (if x1 > y1 then 4 else 0) = _ + _ + (if x1R > y1R then 4 else 0)
    rw [h1, h2, h3]
  have hrot_v : applyRot n (canonRot n (a + e.1, a + d + e.2)) (a + e.1, a + d + e.2) =
      if x1 > y1 then (y1, x1) else (x1, y1) := applyRot_canonRot_eq n (a + e.1, a + d + e.2)
  have hrot_r : applyRot nRep (canonRot nRep ((ra : ℤ) + e.1, (ra : ℤ) + (rd : ℤ) + e.2)) ((ra : ℤ) + e.1, (ra : ℤ) + (rd : ℤ) + e.2) =
      if x1R > y1R then (y1R, x1R) else (x1R, y1R) := applyRot_canonRot_eq nRep ((ra : ℤ) + e.1, (ra : ℤ) + (rd : ℤ) + e.2)
  have hpost := rep_step_post ha hd hg hsum hs_rep.symm hra hrd hrg hxb hyb hxbR hybR hdx hdy hgt3
  have hrot_r' : applyRot nRep (canonRot n (a + e.1, a + d + e.2)) ((ra : ℤ) + e.1, (ra : ℤ) + (rd : ℤ) + e.2) =
      if x1R > y1R then (y1R, x1R) else (x1R, y1R) := by rw [ht_eq]; exact hrot_r
  refine ⟨ra, rd, rg, hrep, hre1, hre2, ht_eq, ?_⟩
  dsimp only
  rw [hrot_v, hrot_r']
  exact hpost

/-! ### Part 3: Finite Certificate Specification & Cross-Size Soundness Lifting -/

/-- A finite helm certificate for parity `par ∈ {0, 1}`:
    maps `(za, zd, zg, u, r)` to `(price, chosen_post_state)`. -/
structure HelmCert (par : ℕ) where
  val : ℕ → ℕ → ℕ → Pt → Pt → ℤ
  move : ℕ → ℕ → ℕ → Pt → Pt → Pt × Pt

/-- Purely finite validity condition on `HelmCert par` (independent of board size n!). -/
structure ValidHelmCert (par : ℕ) (cert : HelmCert par) : Prop where
  /-- Local DP closure on all reachable finite abstract states with val ≤ 160. -/
  closed : ∀ za zd zg u r,
    validZone za zd zg →
    2 ≤ pnorm u → pnorm u ≤ 6 →
    -8 ≤ r.1 → r.1 ≤ 8 → -8 ≤ r.2 → r.2 ≤ 8 →
    r ≠ (0, 0) → r ≠ u → ¬ ray r (0, 0) u →
    withinZ u r za zd →
    cert.val za zd zg u r ≤ 160 →
    let v0 := cert.val za zd zg u r
    let m := cert.move za zd zg u r
    let u' := m.1
    let r' := m.2
    -- (1) Legal abstract White move (King or Rook)
    ((r' = r ∧ cheb u u' = 1 ∧ 2 ≤ pnorm u' ∧ pnorm u' ≤ 6 ∧ u' ≠ r) ∨
     (u' = u ∧ -8 ≤ r'.1 ∧ r'.1 ≤ 8 ∧ -8 ≤ r'.2 ∧ r'.2 ≤ 8 ∧
      r' ≠ (0, 0) ∧ r' ≠ u ∧ realRay r r' ∧ ray r r' u ∧ ray r r' (0, 0))) ∧
    withinZ u' r' za zd ∧
    -- (2) Floor ensures at least 1 move budget (k ≥ 1)
    3 ≤ 11 * (za : ℤ) + 3 * (zd : ℤ) + v0 ∧
    -- (3) Checkmate if no legal Black reply exists in some representative
    (∀ ra rd rg, isRep za zd zg ra rd rg →
      (∀ e ∈ kingDirs, (0 ≤ (ra : ℤ) + e.1 ∧ 0 ≤ (ra : ℤ) + (rd : ℤ) + e.2) →
        pnorm (u'.1 - e.1, u'.2 - e.2) ≤ 1 ∨ ray r' e u') →
      ray r' (0, 0) u') ∧
    -- (4) Every legal Black reply shrinks budget strictly by ≥ 1 full move!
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
          cert.val cz.1 cz.2.1 cz.2.2 u'' r'' ≤ 160 ∧
          (if za < 8 then
            (11 * (za : ℤ) + 3 * (zd : ℤ) + cert.val cz.1 cz.2.1 cz.2.2 u'' r'' + step) / 3 ≤
              (11 * (za : ℤ) + 3 * (zd : ℤ) + v0) / 3
           else
            cert.val cz.1 cz.2.1 cz.2.2 u'' r'' + step ≤ v0))
  /-- Finite entry inequalities for all legal 2 ≤ pnorm u ≤ 4 entries (independent of n!). -/
  entry_bounds : ∀ za zd zg u r,
    validZone za zd zg →
    2 ≤ pnorm u → pnorm u ≤ 4 →
    -8 ≤ r.1 → r.1 ≤ 8 → -8 ≤ r.2 → r.2 ≤ 8 →
    r ≠ (0, 0) → r ≠ u → ¬ ray r (0, 0) u →
    withinZ u r za zd →
    let P := cert.val za zd zg u r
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

private theorem validZone_bucketZ {a d g s : ℤ} (hs : 12 ≤ s) (ha : 0 ≤ a) (hd : 0 ≤ d) (hg : 0 ≤ g)
    (hsum : a + d + g = s) :
    let z := bucketZ a d g
    validZone z.1 z.2.1 z.2.2 := by
  unfold validZone bucketZ; dsimp only; omega

private theorem withinZ_of_start {n : ℕ} {w q b u r : Pt}
    (hw1 : 0 ≤ w.1) (hw2 : 0 ≤ w.2) (hq1 : 0 ≤ q.1) (hq2 : 0 ≤ q.2)
    (hb0 : 0 ≤ b.1) (hb1 : b.1 ≤ b.2) (hu : u = (w.1 - b.1, w.2 - b.2))
    (hu6 : pnorm u ≤ 6) (hmr : MatchesRook n b q r) :
    let z := bucketZ b.1 (b.2 - b.1) ((halfS n : ℤ) - b.2)
    withinZ u r z.1 z.2.1 := by
  have h1 := matchesCoord_within hq1 hb0 hmr.1
  have h2 := matchesCoord_within hq2 (by omega) hmr.2
  unfold pnorm at hu6; simp only [abs] at hu6
  unfold withinZ bucketZ; rw [hu] at hu6 ⊢; dsimp only at hu6 ⊢; omega

private theorem unroll1_eq_of_lt7 {c x y : ℤ} (hiff : x < 7 ↔ y < 7) (heq : x < 7 → x = y) :
    unroll1 c x = unroll1 c y := by
  unfold unroll1; split_ifs <;> first | rfl | omega

private theorem pnorm_rotRel (t : Fin 8) (p : Pt) : pnorm (rotRel t p) = pnorm p := by
  unfold pnorm rotRel; rcases t with ⟨tv, htv⟩
  interval_cases tv <;> simp only [Nat.reduceMod, Nat.reduceDiv, Nat.zero_ne_one, ↓reduceIte, abs] <;> omega

private theorem step_div3_le_lt8 {a d za zd v0 v1 rent' step : ℤ} {k : ℕ}
    (ha : za = a) (_hd : zd ≤ d) (hrent : rent' - (11 * a + 3 * d) = step - 3)
    (hdec : (11 * za + 3 * zd + v1 + step) / 3 ≤ (11 * za + 3 * zd + v0) / 3)
    (hk : ((11 * a + 3 * d + v0) / 3).toNat ≤ k + 1) :
    ((rent' + v1) / 3).toNat ≤ k := by omega

private theorem step_div3_le_ge8 {a d v0 v1 rent' step : ℤ} {k : ℕ}
    (hrent : rent' - (11 * a + 3 * d) = step - 3)
    (hdec : v1 + step ≤ v0)
    (hk : ((11 * a + 3 * d + v0) / 3).toNat ≤ k + 1) :
    ((rent' + v1) / 3).toNat ≤ k := by omega

private theorem cheb_zero_eq_one_bounds {p : Pt} (h : cheb p (0, 0) = 1) :
    |p.1| ≤ 6 ∧ |p.2| ≤ 6 ∧ (-1 ≤ p.1 ∧ p.1 ≤ 1) ∧ (-1 ≤ p.2 ∧ p.2 ≤ 1) := by
  unfold cheb at h; simp only [abs] at h ⊢; omega

private theorem pnorm_sub_ge_two {w' v b : Pt} (hne : v ≠ w') (hnk : ¬ KAdj v w') :
    2 ≤ pnorm ((w'.1 - b.1) - (v.1 - b.1), (w'.2 - b.2) - (v.2 - b.2)) := by
  rw [kadj_iff_cheb] at hnk
  unfold cheb at hnk; unfold pnorm; simp only [abs] at hnk ⊢
  have : v.1 ≠ w'.1 ∨ v.2 ≠ w'.2 := by by_contra h; push Not at h; exact hne (Prod.ext h.1 h.2)
  omega

set_option maxHeartbeats 800000 in
/-- CORE SOUNDNESS THEOREM: Any valid finite HelmCert implies Win n k on EVERY board n ≥ 25! -/
theorem helm_win_of_valid {n : ℕ} (hn : 25 ≤ n) (cert : HelmCert (parP n))
    (hvalid : ValidHelmCert (parP n) cert)
    (k : ℕ) :
    ∀ w q b u r,
      Start n w q b →
      0 ≤ b.1 → b.1 ≤ b.2 → b.2 ≤ (halfS n : ℤ) →
      u = (w.1 - b.1, w.2 - b.2) →
      2 ≤ pnorm u → pnorm u ≤ 6 →
      MatchesRook n b q r →
      cert.val (bucketZ b.1 (b.2 - b.1) ((halfS n : ℤ) - b.2)).1
               (bucketZ b.1 (b.2 - b.1) ((halfS n : ℤ) - b.2)).2.1
               (bucketZ b.1 (b.2 - b.1) ((halfS n : ℤ) - b.2)).2.2 u r ≤ 160 →
      ((11 * b.1 + 3 * (b.2 - b.1) +
        cert.val (bucketZ b.1 (b.2 - b.1) ((halfS n : ℤ) - b.2)).1
                 (bucketZ b.1 (b.2 - b.1) ((halfS n : ℤ) - b.2)).2.1
                 (bucketZ b.1 (b.2 - b.1) ((halfS n : ℤ) - b.2)).2.2 u r) / 3).toNat ≤ k →
      Win n k w q b := by
  induction k with
  | zero =>
    intro w q b u r st hb0 hb1 hbs hu hu2 hu6 hmr hcap hk
    exfalso
    have hs12 : 12 ≤ (halfS n : ℤ) := by unfold halfS; omega
    set a := b.1; set d := b.2 - b.1; set g := (halfS n : ℤ) - b.2
    set z := bucketZ a d g
    have hz : validZone z.1 z.2.1 z.2.2 := validZone_bucketZ hs12 hb0 (by omega) (by omega) (by omega)
    obtain ⟨hr1l, hr1h, _, _, _, _, _⟩ := matchesCoord_bounds hn hb0 (by omega) hmr.1
    obtain ⟨hr2l, hr2h, _, _, _, _, _⟩ := matchesCoord_bounds hn (by omega) hbs hmr.2
    have h0x : |(0 : ℤ)| ≤ 6 := by simp
    have hux : |u.1| ≤ 6 := le_trans (le_max_left _ _) hu6
    have huy : |u.2| ≤ 6 := le_trans (le_max_right _ _) hu6
    have hrne0 : r ≠ (0, 0) := by
      intro heq
      obtain ⟨hx0, _, _⟩ := matchesCoord_ne_of_small hn hb0 (by omega) h0x hmr.1
      obtain ⟨hy0, _, _⟩ := matchesCoord_ne_of_small hn (by omega) hbs h0x hmr.2
      have h1 : q.1 = b.1 := by have := hx0.mpr (congrArg Prod.fst heq); omega
      have h2 : q.2 = b.2 := by have := hy0.mpr (congrArg Prod.snd heq); omega
      exact st.2.2.2.2.1 (Prod.ext h1 h2)
    have hrneu : r ≠ u := by
      intro heq
      obtain ⟨hxu, _, _⟩ := matchesCoord_ne_of_small hn hb0 (by omega) hux hmr.1
      obtain ⟨hyu, _, _⟩ := matchesCoord_ne_of_small hn (by omega) hbs huy hmr.2
      have h1 : q.1 = w.1 := by have := hxu.mpr (congrArg Prod.fst heq); rw [hu] at this; omega
      have h2 : q.2 = w.2 := by have := hyu.mpr (congrArg Prod.snd heq); rw [hu] at this; omega
      exact st.2.2.2.1 (Prod.ext h1.symm h2.symm)
    have hnray : ¬ ray r (0, 0) u := by
      rw [ray_iff_attacked hn hb0 hb1 hbs hu hu6 hmr]; exact st.2.2.2.2.2.2.2
    have hwi : withinZ u r z.1 z.2.1 := withinZ_of_start st.1.1 st.1.2.2.1 st.2.1.1 st.2.1.2.2.1 hb0 hb1 hu hu6 hmr
    obtain ⟨_, _, hflr, _, _⟩ := hvalid.closed z.1 z.2.1 z.2.2 u r hz hu2 hu6 hr1l hr1h hr2l hr2h hrne0 hrneu hnray hwi hcap
    set v0 := cert.val z.1 z.2.1 z.2.2 u r
    have hflr' : 3 ≤ 11 * (z.1 : ℤ) + 3 * (z.2.1 : ℤ) + v0 := hflr
    have hk' : ((11 * a + 3 * d + v0) / 3).toNat ≤ 0 := hk
    have hzle : (z.1 : ℤ) ≤ a ∧ (z.2.1 : ℤ) ≤ d := by dsimp only [z, bucketZ]; omega
    omega
  | succ k ih =>
    intro w q b u r st hb0 hb1 hbs hu hu2 hu6 hmr hcap hk
    have hs12 : 12 ≤ (halfS n : ℤ) := by unfold halfS; omega
    have hsp : 2 * (halfS n : ℤ) + parP n = (n : ℤ) - 1 := by unfold halfS parP; omega
    set a := b.1; set d := b.2 - b.1; set g := (halfS n : ℤ) - b.2
    set z := bucketZ a d g
    have hz : validZone z.1 z.2.1 z.2.2 := validZone_bucketZ hs12 hb0 (by omega) (by omega) (by omega)
    obtain ⟨hr1l, hr1h, _, _, _, _, _⟩ := matchesCoord_bounds hn hb0 (by omega) hmr.1
    obtain ⟨hr2l, hr2h, _, _, _, _, _⟩ := matchesCoord_bounds hn (by omega) hbs hmr.2
    have h0x : |(0 : ℤ)| ≤ 6 := by simp
    have hux : |u.1| ≤ 6 := le_trans (le_max_left _ _) hu6
    have huy : |u.2| ≤ 6 := le_trans (le_max_right _ _) hu6
    have hrne0 : r ≠ (0, 0) := by
      intro heq
      obtain ⟨hx0, _, _⟩ := matchesCoord_ne_of_small hn hb0 (by omega) h0x hmr.1
      obtain ⟨hy0, _, _⟩ := matchesCoord_ne_of_small hn (by omega) hbs h0x hmr.2
      exact st.2.2.2.2.1 (Prod.ext (by have := hx0.mpr (congrArg Prod.fst heq); omega)
                                   (by have := hy0.mpr (congrArg Prod.snd heq); omega))
    have hrneu : r ≠ u := by
      intro heq
      obtain ⟨hxu, _, _⟩ := matchesCoord_ne_of_small hn hb0 (by omega) hux hmr.1
      obtain ⟨hyu, _, _⟩ := matchesCoord_ne_of_small hn (by omega) hbs huy hmr.2
      exact st.2.2.2.1 (Prod.ext (by have := hxu.mpr (congrArg Prod.fst heq); rw [hu] at this; omega)
                                 (by have := hyu.mpr (congrArg Prod.snd heq); rw [hu] at this; omega))
    have hnray : ¬ ray r (0, 0) u := by
      rw [ray_iff_attacked hn hb0 hb1 hbs hu hu6 hmr]; exact st.2.2.2.2.2.2.2
    have hwi : withinZ u r z.1 z.2.1 := withinZ_of_start st.1.1 st.1.2.2.1 st.2.1.1 st.2.1.2.2.1 hb0 hb1 hu hu6 hmr
    obtain ⟨hmv_abs, hwi', hflr, hmate, hreplies⟩ :=
      hvalid.closed z.1 z.2.1 z.2.2 u r hz hu2 hu6 hr1l hr1h hr2l hr2h hrne0 hrneu hnray hwi hcap
    set u' := (cert.move z.1 z.2.1 z.2.2 u r).1
    set r' := (cert.move z.1 z.2.1 z.2.2 u r).2
    -- Construct concrete White move (w', q') matching (u', r'):
    have hlift : ∃ w' q', WMove n w q b w' q' ∧
        u' = (w'.1 - b.1, w'.2 - b.2) ∧ 2 ≤ pnorm u' ∧ pnorm u' ≤ 6 ∧ MatchesRook n b q' r' := by
      rcases hmv_abs with ⟨hr_eq, hka, hu'2, hu'6, hu'ner⟩ | ⟨hu_eq, hr'1l, hr'1h, hr'2l, hr'2h, hr'ne0, hr'neu, hrr, hru, hr0⟩
      · -- King move
        refine ⟨(b.1 + u'.1, b.2 + u'.2), q, Or.inl ⟨rfl, ?_, ?_, ?_, ?_, ?_⟩, by ext <;> dsimp <;> omega, hu'2, hu'6, hr_eq ▸ hmr⟩
        · unfold OnBoard; dsimp only [z, bucketZ] at hwi'; unfold withinZ at hwi'; unfold pnorm at hu'6; simp only [abs] at hu'6; omega
        · rw [kadj_iff_cheb]; unfold cheb at hka ⊢; rw [hu] at hka; dsimp at hka ⊢
          have hsub : ∀ x y c : ℤ, x - (y + c) = x - y - c := fun _ _ _ => by omega
          rw [hsub, hsub]; exact hka
        · intro heq
          have hu'x : |u'.1| ≤ 6 := by unfold pnorm at hu'6; simp only [abs] at hu'6 ⊢; omega
          have hu'y : |u'.2| ≤ 6 := by unfold pnorm at hu'6; simp only [abs] at hu'6 ⊢; omega
          obtain ⟨hx, _, _⟩ := matchesCoord_ne_of_small hn hb0 (by omega) hu'x hmr.1
          obtain ⟨hy, _, _⟩ := matchesCoord_ne_of_small hn (by omega) hbs hu'y hmr.2
          have h1 : r.1 = u'.1 := hx.mp (by have := congrArg Prod.fst heq; dsimp at this; omega)
          have h2 : r.2 = u'.2 := hy.mp (by have := congrArg Prod.snd heq; dsimp at this; omega)
          exact hu'ner (Prod.ext h1.symm h2.symm)
        · intro heq
          have h1 := congrArg Prod.fst heq; have h2 := congrArg Prod.snd heq; dsimp at h1 h2
          unfold pnorm at hu'2; simp only [abs] at hu'2; omega
        · rw [kadj_iff_cheb]; unfold cheb; unfold pnorm at hu'2; simp only [abs] at hu'2 ⊢; omega
      · -- Rook move
        have hwi_r' : 0 ≤ trunc7 r'.1 + min b.1 7 ∧ 0 ≤ trunc7 r'.2 + min b.2 7 := by
          dsimp only [z, bucketZ] at hwi'; unfold withinZ at hwi'; omega
        have hres := wmove_of_rook_slide hn st hb0 hb1 hbs hu hu6 hmr
          ⟨hr'1l, hr'1h, hr'2l, hr'2h⟩ hr'ne0 hr'neu hrr hru hr0 hwi_r'
        dsimp only at hres
        exact ⟨w, _, hres.1, hu_eq.trans hu, hu_eq ▸ hu2, hu_eq ▸ hu6, hres.2⟩
    obtain ⟨w', q', hwm, hu', hu'2, hu'6, hmr'⟩ := hlift
    refine ⟨w', q', hwm, ?_, ?_⟩
    · -- Live: Attacked w' q' b ∨ ∃ v, BMove n w' q' b v
      by_cases hbm : ∃ v, BMove n w' q' b v
      · exact Or.inr hbm
      · left
        rw [← ray_iff_attacked hn hb0 hb1 hbs hu' hu'6 hmr']
        -- Use a valid representative (ra, rd, rg) where every available dir is illegal!
        let ra : ℕ := if a < 8 then a.toNat else if a = 8 then 8 else 9
        let rd : ℕ := if d < 8 then d.toNat else if d = 8 then 8 else if d = 9 then 9 else 10
        let rg : ℕ := if g < 12 then g.toNat else if g = 12 then 12 else 13
        have hrep : isRep z.1 z.2.1 z.2.2 ra rd rg := by
          dsimp only [z, bucketZ]; unfold isRep; dsimp only [ra, rd, rg]
          refine ⟨?_, ?_, ?_, ?_⟩
          · split_ifs <;> omega
          · split_ifs <;> omega
          · split_ifs <;> omega
          · split_ifs <;> omega
        apply hmate ra rd rg hrep
        intro e he ⟨he1, he2⟩
        have hb'1 : 0 ≤ b.1 + e.1 := by
          simp only [kingDirs, List.mem_cons, List.not_mem_nil, or_false] at he
          dsimp only [ra] at he1; rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> split_ifs at he1 <;> omega
        have hb'2 : 0 ≤ b.2 + e.2 := by
          simp only [kingDirs, List.mem_cons, List.not_mem_nil, or_false] at he
          dsimp only [ra, rd] at he2; rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> split_ifs at he2 <;> omega
        by_contra hcon; push Not at hcon
        rcases hcon with ⟨hdist, hnr⟩
        set v : Pt := (b.1 + e.1, b.2 + e.2)
        have hvb : cheb (v.1 - b.1, v.2 - b.2) (0, 0) = 1 := by
          simp only [kingDirs, List.mem_cons, List.not_mem_nil, or_false] at he
          unfold cheb; simp only [abs]; rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> dsimp [v] <;> omega
        have hna : ¬ Attacked w' q' v := by
          rw [← ray_target_iff_attacked hn hb0 hb1 hbs hu' hu'6 hvb hmr']
          simpa [v] using hnr
        apply hbm; refine ⟨v, ?_, ?_, ?_, ?_, Or.inr hna⟩
        · unfold OnBoard; simp only [kingDirs, List.mem_cons, List.not_mem_nil, or_false] at he
          rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> dsimp [v] <;> omega
        · rw [kadj_iff_cheb]; unfold cheb at hvb ⊢; simp only [abs] at hvb ⊢; omega
        · intro heq; have h1 := congrArg Prod.fst heq; have h2 := congrArg Prod.snd heq
          rw [hu'] at hdist; unfold pnorm at hdist; simp only [abs] at hdist; dsimp [v] at h1 h2; omega
        · rw [kadj_iff_cheb]; unfold cheb; rw [hu'] at hdist; unfold pnorm at hdist; simp only [abs] at hdist ⊢; dsimp [v]; omega
    · -- All Black replies v: BMove n w' q' b v → v ≠ q' ∧ Win n k w' q' v
      intro v bm
      set e : Pt := (v.1 - b.1, v.2 - b.2)
      have hka_b := (kadj_iff_cheb b v).mp bm.2.1
      have he_mem : e ∈ kingDirs := by
        unfold cheb at hka_b; simp only [abs] at hka_b
        simp only [kingDirs, List.mem_cons, List.not_mem_nil, or_false]
        have he1 : e.1 = -1 ∨ e.1 = 0 ∨ e.1 = 1 := by dsimp [e]; omega
        have he2 : e.2 = -1 ∨ e.2 = 0 ∨ e.2 = 1 := by dsimp [e]; omega
        have he0 : e.1 ≠ 0 ∨ e.2 ≠ 0 := by dsimp [e]; omega
        rcases he1 with h1 | h1 | h1 <;> rcases he2 with h2 | h2 | h2
        all_goals simp [Prod.ext_iff, h1, h2]
        omega
      have hvb : cheb (v.1 - b.1, v.2 - b.2) (0, 0) = 1 := by
        unfold cheb at hka_b ⊢; simp only [abs] at hka_b ⊢; omega
      obtain ⟨h1x, h1y, he_b1, he_b2⟩ := cheb_zero_eq_one_bounds (p := e) hvb
      have hdist2 : 2 ≤ pnorm (u'.1 - e.1, u'.2 - e.2) := by
        rw [hu']; exact pnorm_sub_ge_two bm.2.2.1 bm.2.2.2.1
      have hnray_e : ¬ ray r' e u' := by
        have hray_iff := ray_target_iff_attacked hn hb0 hb1 hbs hu' hu'6 hvb hmr'
        rcases bm.2.2.2.2 with hcap_v | hna_v
        · -- If v = q', then e = r', so ray r' e u' is false by r' ≠ e!
          intro hray_e
          obtain ⟨hx, _, _⟩ := matchesCoord_ne_of_small hn hb0 (by omega) h1x hmr'.1
          obtain ⟨hy, _, _⟩ := matchesCoord_ne_of_small hn (by omega) hbs h1y hmr'.2
          have : r' = e := Prod.ext (hx.mp (by rw [← hcap_v])) (hy.mp (by rw [← hcap_v]))
          exact hray_e.1 this
        · intro h; exact hna_v (hray_iff.mp h)
      obtain ⟨ra, rd, rg, hrep, hre1, hre2, ht_eq, hbz_eq, hrent_eq, h6x, h6y⟩ :=
        exists_rep_for_step (a := b.1) (d := b.2 - b.1) (g := (halfS n : ℤ) - b.2) hn hb0 (by omega) (by omega) (by omega) he_mem (by dsimp [e]; have := bm.1.1; omega) (by dsimp [e]; have := bm.1.2.2.1; omega)
      obtain ⟨hne_r', hle6, hclips⟩ := hreplies ra rd rg hrep e he_mem hre1 hre2 hdist2 hnray_e
      -- v ≠ q' (rook NOT captured!)
      have hne_q' : v ≠ q' := by
        intro heq
        obtain ⟨hx, _, _⟩ := matchesCoord_ne_of_small hn hb0 (by omega) h1x hmr'.1
        obtain ⟨hy, _, _⟩ := matchesCoord_ne_of_small hn (by omega) hbs h1y hmr'.2
        exact hne_r' (Prod.ext (hx.mp (by rw [← heq])).symm (hy.mp (by rw [← heq])).symm)
      refine ⟨hne_q', ?_⟩
      have st' : Start n w' q' v := nextStart st hwm bm hne_q'
      -- Canonicalize v via t = canonRot n v!
      set t := canonRot n v
      rw [← win_applyRot t w' q' v]
      have st_rot : Start n (applyRot n t w') (applyRot n t q') (applyRot n t v) := (start_applyRot t w' q' v).mpr st'
      have hb_rot := applyRot_canonRot (by omega) st'.2.2.1
      dsimp only at hb_rot
      -- Clip r' along e!
      obtain ⟨rx', hrx'_mem, hrx'_m⟩ := exists_clip_matchesCoord hn hb0 (by omega) he_b1 (by dsimp [e]; have := bm.1.1; omega) hmr'.1
      obtain ⟨ry', hry'_mem, hry'_m⟩ := exists_clip_matchesCoord hn (by omega) hbs he_b2 (by dsimp [e]; have := bm.1.2.2.1; omega) hmr'.2
      have hmr_rot := matchesCoord_rot_unroll hn t (q := q') (r := (rx', ry')) st'.2.2.1 hb_rot
        (by simpa [a, e] using hrx'_m) (by simpa [e] using hry'_m)
      dsimp only at hmr_rot
      -- Connect u'' and r'' to hclips!
      have hu_rot_eq : rotRel t (u'.1 - e.1, u'.2 - e.2) =
          ((applyRot n t w').1 - (applyRot n t v).1, (applyRot n t w').2 - (applyRot n t v).2) := by
        rw [applyRot_sub, hu']; congr 1; ext <;> dsimp [e] <;> omega
      have hb1_lt7 : ∀ (x y : ℤ), 0 ≤ x → 0 ≤ y → min x.toNat 8 = min y.toNat 8 →
          (x < 7 ↔ y < 7) ∧ (x < 7 → x = y) := by intro x y _ _ h; omega
      have hb2_lt7 : ∀ (x1 y1 x2 y2 : ℤ), 0 ≤ x1 → x1 ≤ y1 → 0 ≤ x2 → x2 ≤ y2 →
          min x1.toNat 8 = min x2.toNat 8 → min (y1 - x1).toNat 8 = min (y2 - x2).toNat 8 →
          (y1 < 7 ↔ y2 < 7) ∧ (y1 < 7 → y1 = y2) := by intro x1 y1 x2 y2 _ _ _ _ h1 h2; omega
      set nRep := 2 * (ra + rd + rg) + 1 + parP n
      set vRep : Pt := ((ra : ℤ) + e.1, (ra : ℤ) + (rd : ℤ) + e.2)
      set bRep' := applyRot nRep t vRep
      have ht_eq' : t = canonRot nRep vRep := by simpa [t, e, nRep, vRep] using ht_eq
      have hbRep_on : OnBoard nRep vRep := by
        unfold OnBoard; dsimp only [vRep, nRep]
        have hrep' := hrep; unfold isRep at hrep'
        have : (parP n : ℤ) = 0 ∨ (parP n : ℤ) = 1 := by unfold parP; omega
        omega
      have hbRep_c := applyRot_canonRot (n := nRep) (by unfold nRep; omega) hbRep_on
      rw [← ht_eq'] at hbRep_c; dsimp only at hbRep_c
      have hbz_eq' : bucketZ (applyRot n t v).1 ((applyRot n t v).2 - (applyRot n t v).1) ((halfS n : ℤ) - (applyRot n t v).2) =
                     bucketZ bRep'.1 (bRep'.2 - bRep'.1) ((halfS nRep : ℤ) - bRep'.2) := by
        simpa [e, t, nRep, vRep, bRep'] using hbz_eq
      have hba_eq : min (applyRot n t v).1.toNat 8 = min bRep'.1.toNat 8 := congrArg Prod.fst hbz_eq'
      have hbd_eq : min ((applyRot n t v).2 - (applyRot n t v).1).toNat 8 = min (bRep'.2 - bRep'.1).toNat 8 :=
        congrArg (fun p => p.2.1) hbz_eq'
      have hunr1 : unroll1 (rotRel t (rx', ry')).1 (applyRot n t v).1 = unroll1 (rotRel t (rx', ry')).1 bRep'.1 := by
        obtain ⟨hiff, heq⟩ := hb1_lt7 _ _ hb_rot.1 hbRep_c.1 hba_eq
        exact unroll1_eq_of_lt7 hiff heq
      have hunr2 : unroll1 (rotRel t (rx', ry')).2 (applyRot n t v).2 = unroll1 (rotRel t (rx', ry')).2 bRep'.2 := by
        obtain ⟨hiff, heq⟩ := hb2_lt7 _ _ _ _ hb_rot.1 hb_rot.2.1 hbRep_c.1 hbRep_c.2.1 hba_eq hbd_eq
        exact unroll1_eq_of_lt7 hiff heq
      have hwi_rot : withinZ (rotRel t (u'.1 - e.1, u'.2 - e.2))
          (unroll1 (rotRel t (rx', ry')).1 bRep'.1, unroll1 (rotRel t (rx', ry')).2 bRep'.2)
          (bucketZ bRep'.1 (bRep'.2 - bRep'.1) ((halfS nRep : ℤ) - bRep'.2)).1
          (bucketZ bRep'.1 (bRep'.2 - bRep'.1) ((halfS nRep : ℤ) - bRep'.2)).2.1 := by
        rw [← hbz_eq', ← hunr1, ← hunr2, hu_rot_eq]
        exact withinZ_of_start st_rot.1.1 st_rot.1.2.2.1 st_rot.2.1.1 st_rot.2.1.2.2.1 hb_rot.1 hb_rot.2.1 rfl
          (by rw [← hu_rot_eq, pnorm_rotRel]; exact hle6) hmr_rot
      have hstep_res := hclips rx' hrx'_mem ry' hry'_mem
      rw [← ht_eq'] at hstep_res
      obtain ⟨hcap', hdec⟩ := hstep_res hwi_rot
      rw [← hbz_eq', ← hunr1, ← hunr2] at hcap' hdec
      -- Apply IH!
      have hrent_eq' : (11 * (applyRot n t v).1 + 3 * ((applyRot n t v).2 - (applyRot n t v).1)) - (11 * a + 3 * d) =
                       (3 + (11 * bRep'.1 + 3 * (bRep'.2 - bRep'.1)) - (11 * (ra : ℤ) + 3 * (rd : ℤ))) - 3 := by
        have h1 : (11 * (applyRot n t v).1 + 3 * ((applyRot n t v).2 - (applyRot n t v).1)) - (11 * a + 3 * d) =
                  (11 * bRep'.1 + 3 * (bRep'.2 - bRep'.1)) - (11 * (ra : ℤ) + 3 * (rd : ℤ)) := by
          simpa [e, t, nRep, vRep, bRep'] using hrent_eq
        omega
      have hk' : ((11 * (applyRot n t v).1 + 3 * ((applyRot n t v).2 - (applyRot n t v).1) +
                  cert.val (bucketZ (applyRot n t v).1 ((applyRot n t v).2 - (applyRot n t v).1) ((halfS n : ℤ) - (applyRot n t v).2)).1
                           (bucketZ (applyRot n t v).1 ((applyRot n t v).2 - (applyRot n t v).1) ((halfS n : ℤ) - (applyRot n t v).2)).2.1
                           (bucketZ (applyRot n t v).1 ((applyRot n t v).2 - (applyRot n t v).1) ((halfS n : ℤ) - (applyRot n t v).2)).2.2
                           (rotRel t (u'.1 - e.1, u'.2 - e.2))
                           (unroll1 (rotRel t (rx', ry')).1 (applyRot n t v).1, unroll1 (rotRel t (rx', ry')).2 (applyRot n t v).2)) / 3).toNat ≤ k := by
        split_ifs at hdec with hza8
        · have ha_eq : (z.1 : ℤ) = a := by dsimp only [z, bucketZ] at hza8 ⊢; omega
          have hzd_le : (z.2.1 : ℤ) ≤ d := by dsimp only [z, bucketZ]; omega
          exact step_div3_le_lt8 ha_eq hzd_le hrent_eq' hdec hk
        · exact step_div3_le_ge8 hrent_eq' hdec hk
      exact ih (applyRot n t w') (applyRot n t q') (applyRot n t v)
        (rotRel t (u'.1 - e.1, u'.2 - e.2))
        (unroll1 (rotRel t (rx', ry')).1 (applyRot n t v).1, unroll1 (rotRel t (rx', ry')).2 (applyRot n t v).2)
        st_rot hb_rot.1 hb_rot.2.1 hb_rot.2.2 hu_rot_eq
        (by rw [pnorm_rotRel]; exact hdist2) (by rw [pnorm_rotRel]; exact hle6)
        hmr_rot hcap' hk'

/-- Helper: monotonic shift when real (d, g) ≥ bucket (zd, zg). -/
private theorem dcW_shift_le {p d g zd zg ux uy : ℤ} (_hp : p = 0 ∨ p = 1)
    (hd : zd ≤ d) (hg : zg ≤ g) :
    let dcB := d + g
    let zdcB := zd + zg
    let dcW := max (max 0 (max (dcB - ux) (ux - dcB - p))) (max 0 (max (g - uy) (uy - g - p)))
    let zdcW := max (max 0 (max (zdcB - ux) (ux - zdcB - p))) (max 0 (max (zg - uy) (uy - zg - p)))
    8 * zd + 11 * zg + 3 * zdcW ≤ 8 * d + 11 * g + 3 * dcW ∧
    8 * zd + 11 * zg - 3 * zdcW ≤ 8 * d + 11 * g - 3 * dcW ∧
    8 * zd + 11 * zg ≤ 8 * d + 11 * g := by
  omega

private theorem inner_arith_plus {s b1 b2 P zd zg zdcW dcW Kp c : ℤ}
    (h1 : P - 8 * zd - 11 * zg - 3 * zdcW ≤ Kp - c)
    (h2 : 8 * zd + 11 * zg + 3 * zdcW ≤ 8 * (b2 - b1) + 11 * (s - b2) + 3 * dcW) :
    ((11 * b1 + 3 * (b2 - b1) + P) / 3).toNat ≤ ((11 * s + 3 * dcW + Kp - c) / 3).toNat := by
  omega

private theorem inner_arith_plus0 {s b1 b2 P zd zg zdcW dcW Kp : ℤ}
    (h1 : P - 8 * zd - 11 * zg - 3 * zdcW ≤ Kp)
    (h2 : 8 * zd + 11 * zg + 3 * zdcW ≤ 8 * (b2 - b1) + 11 * (s - b2) + 3 * dcW) :
    ((11 * b1 + 3 * (b2 - b1) + P) / 3).toNat ≤ ((11 * s + 3 * dcW + Kp) / 3).toNat := by
  omega

private theorem inner_arith_zero {s b1 b2 P zd zg Kp c : ℤ}
    (h1 : P - 8 * zd - 11 * zg ≤ Kp - c)
    (h2 : 8 * zd + 11 * zg ≤ 8 * (b2 - b1) + 11 * (s - b2)) :
    ((11 * b1 + 3 * (b2 - b1) + P) / 3).toNat ≤ ((11 * s + Kp - c) / 3).toNat := by
  omega

private theorem inner_arith_minus {s b1 b2 P zd zg zdcW dcW Kp c : ℤ}
    (h1 : P - 8 * zd - 11 * zg + 3 * zdcW ≤ Kp - c)
    (h2 : 8 * zd + 11 * zg - 3 * zdcW ≤ 8 * (b2 - b1) + 11 * (s - b2) - 3 * dcW) :
    ((11 * b1 + 3 * (b2 - b1) + P) / 3).toNat ≤ ((11 * s - 3 * dcW + Kp - c) / 3).toNat := by
  omega

private theorem inner_arith_dcw0_from_dcB4 {s b1 b2 P zd zg zdcW Kp : ℤ}
    (h1 : P - 8 * zd - 11 * zg - 3 * zdcW ≤ Kp - 9)
    (h2 : 8 * zd + 11 * zg + 3 * zdcW ≤ 8 * (b2 - b1) + 11 * (s - b2) + 3 * 0) :
    ((11 * b1 + 3 * (b2 - b1) + P) / 3).toNat ≤ ((11 * s + Kp - 6) / 3).toNat := by
  omega

private theorem max5_le_elim {a b c d M : ℤ}
    (h : max (max 0 (max a b)) (max 0 (max c d)) ≤ M) :
    0 ≤ M ∧ a ≤ M ∧ b ≤ M ∧ c ≤ M ∧ d ≤ M := by
  exact ⟨le_trans (le_max_left _ _) (le_trans (le_max_left _ _) h),
         le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) h)),
         le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) h)),
         le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) h)),
         le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) h))⟩

private theorem hzgap_of_gap {p d g u1 u2 gap : ℤ} (hp : p = 0 ∨ p = 1)
    (hd : 0 ≤ d) (hg : 0 ≤ g) (hu4 : pnorm (u1, u2) ≤ 4)
    (hgap : max (max 0 (max ((d + g) - u1) (u1 - (d + g) - p)))
                (max 0 (max (g - u2) (u2 - g - p))) + gap ≤ d + g)
    (hgap_le : gap ≤ 3) :
    let zd : ℤ := ((min d.toNat 8 : ℕ) : ℤ)
    let zg : ℤ := ((min g.toNat 12 : ℕ) : ℤ)
    max (max 0 (max ((zd + zg) - u1) (u1 - (zd + zg) - p)))
        (max 0 (max (zg - u2) (u2 - zg - p))) + gap ≤ zd + zg := by
  unfold pnorm at hu4; simp only [abs] at hu4
  have hle : max (max 0 (max ((d + g) - u1) (u1 - (d + g) - p)))
                 (max 0 (max (g - u2) (u2 - g - p))) ≤ d + g - gap := by omega
  obtain ⟨h1, h2, h3, h4, h5⟩ := max5_le_elim hle
  dsimp only
  set zd : ℤ := ((min d.toNat 8 : ℕ) : ℤ)
  set zg : ℤ := ((min g.toNat 12 : ℕ) : ℤ)
  have hzd : zd = d ∨ (8 < d ∧ zd = 8) := by dsimp only [zd]; omega
  have hzg : zg = g ∨ (12 < g ∧ zg = 12) := by dsimp only [zg]; omega
  clear_value zd zg
  have g1 : 0 ≤ zd + zg - gap := by omega
  have g2 : zd + zg - u1 ≤ zd + zg - gap := by omega
  have g3 : u1 - (zd + zg) - p ≤ zd + zg - gap := by omega
  have g4 : zg - u2 ≤ zd + zg - gap := by omega
  have g5 : u2 - zg - p ≤ zd + zg - gap := by omega
  have hall : max (max 0 (max ((zd + zg) - u1) (u1 - (zd + zg) - p)))
                  (max 0 (max (zg - u2) (u2 - zg - p))) ≤ zd + zg - gap :=
    max_le (max_le g1 (max_le g2 g3)) (max_le g1 (max_le g4 g5))
  omega

private theorem bucketZ_eq_of_sum_lt4 {a d g : ℤ} (hd : 0 ≤ d) (hg : 0 ≤ g)
    (hlt : ¬ 4 ≤ ((bucketZ a d g).2.1 : ℤ) + ((bucketZ a d g).2.2 : ℤ)) :
    ((bucketZ a d g).2.1 : ℤ) = d ∧ ((bucketZ a d g).2.2 : ℤ) = g := by
  unfold bucketZ at hlt ⊢; dsimp only at hlt ⊢; omega

private theorem encCoord_good_le {n : ℕ} (hn : 25 ≤ n) {bi qi dcB : ℤ}
    (hbs : bi ≤ halfS n) (hlo : (halfS n : ℤ) - dcB ≤ bi) (hdc : 0 ≤ dcB ∧ dcB ≤ 1)
    (hq : qi ≤ 6) :
    encCoord n bi qi ≤ -(if dcB = 0 then 6 else 5) := by
  have hs12 : 12 ≤ (halfS n : ℤ) := by unfold halfS; omega
  have hsp : 2 * (halfS n : ℤ) + parP n = (n : ℤ) - 1 := by unfold halfS parP; omega
  unfold encCoord trunc7; split_ifs <;> omega

private theorem encCoord_good_ge {n : ℕ} (hn : 25 ≤ n) {bi qi dcB : ℤ}
    (hbs : bi ≤ halfS n) (hlo : (halfS n : ℤ) - dcB ≤ bi) (hdc : 0 ≤ dcB ∧ dcB ≤ 1)
    (hq : (n : ℤ) - 7 ≤ qi) :
    encCoord n bi qi ≥ (if dcB = 0 then 6 else 5) := by
  have hs12 : 12 ≤ (halfS n : ℤ) := by unfold halfS; omega
  have hsp : 2 * (halfS n : ℤ) + parP n = (n : ℤ) - 1 := by unfold halfS parP; omega
  unfold encCoord trunc7; split_ifs <;> omega

set_option maxHeartbeats 800000 in
/-- MAIN LIFTING THEOREM: Any valid finite HelmCert implies InnerOracle n for ALL n ≥ 25! -/
theorem innerOracle_of_validHelmCert (n : ℕ) (hn : 25 ≤ n)
    (cert : HelmCert (parP n)) (hvalid : ValidHelmCert (parP n) cert) :
    InnerOracle n := by
  have hs12 : 12 ≤ (halfS n : ℤ) := by unfold halfS; omega
  have hsp : 2 * (halfS n : ℤ) + parP n = (n : ℤ) - 1 := by unfold halfS parP; omega
  have hp : (parP n : ℤ) = 0 ∨ (parP n : ℤ) = 1 := by unfold parP; omega
  have hKp : (Kp n : ℤ) = if parP n = 0 then 2 else 7 := by unfold Kp; split_ifs <;> rfl
  -- Common reduction: canonicalize (w, q, b) and instantiate helm_win_of_valid + entry_bounds!
  have hcanon : ∀ (w q b : Pt), Start n w q b → cheb w b ≤ 4 →
      ∃ (w' q' b' u r : Pt),
        Start n w' q' b' ∧
        (∀ k, Win n k w' q' b' → Win n k w q b) ∧
        0 ≤ b'.1 ∧ b'.1 ≤ b'.2 ∧ b'.2 ≤ (halfS n : ℤ) ∧
        dc n w' = dc n w ∧ dc n b' = dc n b ∧
        (OnEdge n q' ↔ OnEdge n q) ∧
        (GoodStage1Rook n w' q' ↔ GoodStage1Rook n w q) ∧
        (SameSide n w' b' ↔ SameSide n w b) ∧
        u = (w'.1 - b'.1, w'.2 - b'.2) ∧
        2 ≤ pnorm u ∧ pnorm u ≤ 4 ∧
        r = (encCoord n b'.1 q'.1, encCoord n b'.2 q'.2) ∧
        MatchesRook n b' q' r := by
    intro w q b st h4
    set t := canonRot n b
    set w' := applyRot n t w
    set q' := applyRot n t q
    set b' := applyRot n t b
    have st' : Start n w' q' b' := (start_applyRot t w q b).mpr st
    have hb' : 0 ≤ b'.1 ∧ b'.1 ≤ b'.2 ∧ b'.2 ≤ (halfS n : ℤ) := applyRot_canonRot (by omega) st.2.2.1
    have hwb2 : 2 ≤ cheb w' b' := cheb_ge_two_of_start st'
    have hwb4 : cheb w' b' ≤ 4 := by rw [cheb_applyRot]; exact h4
    have hmr : MatchesRook n b' q' (encCoord n b'.1 q'.1, encCoord n b'.2 q'.2) :=
      ⟨matchesCoord_encCoord hn hb'.1 (by omega) st'.2.1.1 st'.2.1.2.1,
       matchesCoord_encCoord hn (by omega) hb'.2.2 st'.2.1.2.2.1 st'.2.1.2.2.2⟩
    refine ⟨w', q', b', (w'.1 - b'.1, w'.2 - b'.2), (encCoord n b'.1 q'.1, encCoord n b'.2 q'.2),
      st', fun k hw => (win_applyRot t w q b).mp hw, hb'.1, hb'.2.1, hb'.2.2,
      dc_applyRot (by omega) t w, dc_applyRot (by omega) t b,
      onEdge_applyRot t q, goodStage1_applyRot (by omega) t w q, sameSide_applyRot (by omega) t w b,
      rfl, by unfold pnorm; unfold cheb at hwb2; exact hwb2, by unfold pnorm; unfold cheb at hwb4; exact hwb4,
      rfl, hmr⟩
  -- Helper that extracts entry_bounds & proves Win n k from any bound on P - 8d - 11g ± 3dcW:
  have hprep : ∀ (w' q' b' u r : Pt),
      Start n w' q' b' →
      0 ≤ b'.1 → b'.1 ≤ b'.2 → b'.2 ≤ (halfS n : ℤ) →
      u = (w'.1 - b'.1, w'.2 - b'.2) → 2 ≤ pnorm u → pnorm u ≤ 4 →
      r = (encCoord n b'.1 q'.1, encCoord n b'.2 q'.2) →
      MatchesRook n b' q' r →
      let a := b'.1; let d := b'.2 - b'.1; let g := (halfS n : ℤ) - b'.2
      let z := bucketZ a d g
      validZone z.1 z.2.1 z.2.2 ∧
      (-8 ≤ r.1 ∧ r.1 ≤ 8 ∧ -8 ≤ r.2 ∧ r.2 ≤ 8) ∧
      r ≠ (0, 0) ∧ r ≠ u ∧ ¬ ray r (0, 0) u ∧ withinZ u r z.1 z.2.1 ∧
      dc n b' = d + g ∧
      dc n w' = max (max 0 (max ((d + g) - u.1) (u.1 - (d + g) - parP n)))
                    (max 0 (max (g - u.2) (u.2 - g - parP n))) ∧
      (OnEdge n q' → |r.1| = 8 ∨ |r.2| = 8 ∨ (z.1 ≤ 7 ∧ r.1 + (z.1 : ℤ) = 0) ∨ (z.1 + z.2.1 ≤ 7 ∧ r.2 + ((z.1 + z.2.1 : ℕ) : ℤ) = 0)) := by
    intro w' q' b' u r st' hb0 hb1 hbs hu hu2 hu4 hr_eq hmr
    set a := b'.1; set d := b'.2 - b'.1; set g := (halfS n : ℤ) - b'.2
    set z := bucketZ a d g
    obtain ⟨hr1l, hr1h, _, _, _, _, _⟩ := matchesCoord_bounds hn hb0 (by omega) hmr.1
    obtain ⟨hr2l, hr2h, _, _, _, _, _⟩ := matchesCoord_bounds hn (by omega) hbs hmr.2
    have h0x : |(0 : ℤ)| ≤ 6 := by simp
    have hux : |u.1| ≤ 6 := by unfold pnorm at hu4; simp only [abs] at hu4 ⊢; omega
    have huy : |u.2| ≤ 6 := by unfold pnorm at hu4; simp only [abs] at hu4 ⊢; omega
    refine ⟨validZone_bucketZ hs12 hb0 (by omega) (by omega) (by omega), ⟨hr1l, hr1h, hr2l, hr2h⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro heq
      obtain ⟨hx0, _, _⟩ := matchesCoord_ne_of_small hn hb0 (by omega) h0x hmr.1
      obtain ⟨hy0, _, _⟩ := matchesCoord_ne_of_small hn (by omega) hbs h0x hmr.2
      exact st'.2.2.2.2.1 (Prod.ext (by have := hx0.mpr (congrArg Prod.fst heq); omega)
                                    (by have := hy0.mpr (congrArg Prod.snd heq); omega))
    · intro heq
      obtain ⟨hxu, _, _⟩ := matchesCoord_ne_of_small hn hb0 (by omega) hux hmr.1
      obtain ⟨hyu, _, _⟩ := matchesCoord_ne_of_small hn (by omega) hbs huy hmr.2
      exact st'.2.2.2.1 (Prod.ext (by have := hxu.mpr (congrArg Prod.fst heq); rw [hu] at this; omega)
                                  (by have := hyu.mpr (congrArg Prod.snd heq); rw [hu] at this; omega))
    · rw [ray_iff_attacked hn hb0 hb1 hbs hu (by omega) hmr]; exact st'.2.2.2.2.2.2.2
    · exact withinZ_of_start st'.1.1 st'.1.2.2.1 st'.2.1.1 st'.2.1.2.2.1 hb0 hb1 hu (by omega) hmr
    · unfold dc dist1; split_ifs <;> omega
    · unfold dc dist1; rw [hu]; dsimp only; split_ifs <;> omega
    · intro hed
      rcases hed with h | h | h | h
      · rw [hr_eq]; dsimp only [z, bucketZ]; unfold encCoord trunc7; simp only [abs]
        by_cases h7 : 7 ≤ b'.1
        · left; split_ifs <;> omega
        · right; right; left; split_ifs <;> omega
      · rw [hr_eq]; dsimp only; unfold encCoord; simp only [abs]; left; split_ifs <;> omega
      · rw [hr_eq]; dsimp only [z, bucketZ]; unfold encCoord trunc7; simp only [abs]
        by_cases h7 : 7 ≤ b'.2
        · right; left; split_ifs <;> omega
        · right; right; right; split_ifs <;> omega
      · rw [hr_eq]; dsimp only; unfold encCoord; simp only [abs]; right; left; split_ifs <;> omega
  -- Now instantiate all 9 fields of InnerOracle n!
  constructor
  · -- 1. bound_all
    intro w q b st h4
    obtain ⟨w', q', b', u, r, st', hback, hb0, hb1, hbs, hdw, _, _, _, _, hu, hu2, hu4, hreq, hmr⟩ := hcanon w q b st h4
    obtain ⟨hz, hrb, hr0, hru, hnr, hwi, _, hdw', _⟩ := hprep w' q' b' u r st' hb0 hb1 hbs hu hu2 hu4 hreq hmr
    set z := bucketZ b'.1 (b'.2 - b'.1) ((halfS n : ℤ) - b'.2)
    obtain ⟨hcap, hall, _⟩ := hvalid.entry_bounds z.1 z.2.1 z.2.2 u r hz hu2 hu4 hrb.1 hrb.2.1 hrb.2.2.1 hrb.2.2.2 hr0 hru hnr hwi
    have hsh := (dcW_shift_le (p := parP n) (d := b'.2 - b'.1) (g := (halfS n : ℤ) - b'.2)
      (zd := (z.2.1 : ℤ)) (zg := (z.2.2 : ℤ)) (ux := u.1) (uy := u.2) hp
      (by dsimp only [z, bucketZ]; omega) (by dsimp only [z, bucketZ]; omega)).1
    apply hback
    refine helm_win_of_valid hn cert hvalid _ w' q' b' u r st' hb0 hb1 hbs hu hu2 (by omega) hmr hcap ?_
    rw [← hdw, hdw', hKp]; exact inner_arith_plus0 hall hsh
  · -- 2. bound_good
    intro w q b st h4 hgood
    obtain ⟨w', q', b', u, r, st', hback, hb0, hb1, hbs, hdw, hdb, hed_iff, hg_iff, _, hu, hu2, hu4, hreq, hmr⟩ := hcanon w q b st h4
    obtain ⟨hz, hrb, hr0, hru, hnr, hwi, hdb', hdw', hed_imp⟩ := hprep w' q' b' u r st' hb0 hb1 hbs hu hu2 hu4 hreq hmr
    set z := bucketZ b'.1 (b'.2 - b'.1) ((halfS n : ℤ) - b'.2)
    obtain ⟨hcap, _, hbg1, hbg2, _⟩ := hvalid.entry_bounds z.1 z.2.1 z.2.2 u r hz hu2 hu4 hrb.1 hrb.2.1 hrb.2.2.1 hrb.2.2.2 hr0 hru hnr hwi
    have hsh := (dcW_shift_le (p := parP n) (d := b'.2 - b'.1) (g := (halfS n : ℤ) - b'.2)
      (zd := (z.2.1 : ℤ)) (zg := (z.2.2 : ℤ)) (ux := u.1) (uy := u.2) hp
      (by dsimp only [z, bucketZ]; omega) (by dsimp only [z, bucketZ]; omega)).1
    have hbound : cert.val z.1 z.2.1 z.2.2 u r - 8 * (z.2.1 : ℤ) - 11 * (z.2.2 : ℤ) -
        3 * max (max 0 (max (((z.2.1 : ℤ) + (z.2.2 : ℤ)) - u.1) (u.1 - ((z.2.1 : ℤ) + (z.2.2 : ℤ)) - parP n)))
                (max 0 (max ((z.2.2 : ℤ) - u.2) (u.2 - (z.2.2 : ℤ) - parP n))) ≤ (Kp n : ℤ) - 3 := by
      rw [hKp]
      rcases hgood with hg | ⟨hed, h0 | h2⟩
      · have hg' := hg_iff.mpr hg
        have honE := hed_imp hg'.1
        by_cases h2 : 2 ≤ (z.2.1 : ℤ) + (z.2.2 : ℤ)
        · exact hbg1 ⟨honE, Or.inr h2⟩
        · have hz_eq : (z.2.1 : ℤ) = b'.2 - b'.1 ∧ (z.2.2 : ℤ) = (halfS n : ℤ) - b'.2 := by
            dsimp only [z, bucketZ] at h2 ⊢; omega
          apply hbg2; refine ⟨honE, by omega, ?_⟩
          rcases hg'.2 with ⟨hw1, hq1⟩ | ⟨hw1, hq1⟩ | ⟨hw2, hq2⟩ | ⟨hw2, hq2⟩
          · left; refine ⟨by rw [hu]; omega, ?_⟩
            rw [hreq]; exact encCoord_good_le hn (by omega) (by omega) (by omega) hq1
          · right; left; refine ⟨by rw [hu]; omega, ?_⟩
            rw [hreq]; exact encCoord_good_ge hn (by omega) (by omega) (by omega) hq1
          · right; right; left; refine ⟨by rw [hu]; omega, ?_⟩
            rw [hreq]; exact encCoord_good_le hn hbs (by omega) (by omega) hq2
          · right; right; right; refine ⟨by rw [hu]; omega, ?_⟩
            rw [hreq]; exact encCoord_good_ge hn hbs (by omega) (by omega) hq2
      · have honE := hed_imp (hed_iff.mpr hed)
        by_cases h2 : 2 ≤ (z.2.1 : ℤ) + (z.2.2 : ℤ)
        · exact hbg1 ⟨honE, Or.inr h2⟩
        · have hz_eq : (z.2.1 : ℤ) = b'.2 - b'.1 ∧ (z.2.2 : ℤ) = (halfS n : ℤ) - b'.2 := by
            dsimp only [z, bucketZ] at h2 ⊢; omega
          exact hbg1 ⟨honE, Or.inl (by rw [hz_eq.1, hz_eq.2, ← hdw', hdw]; exact h0)⟩
      · have honE := hed_imp (hed_iff.mpr hed)
        have h2' : 2 ≤ (z.2.1 : ℤ) + (z.2.2 : ℤ) := by dsimp only [z, bucketZ]; omega
        exact hbg1 ⟨honE, Or.inr h2'⟩
    apply hback
    refine helm_win_of_valid hn cert hvalid _ w' q' b' u r st' hb0 hb1 hbs hu hu2 (by omega) hmr hcap ?_
    rw [← hdw, hdw']; exact inner_arith_plus hbound hsh
  · -- 3. bound_dcB3
    intro w q b st h4 h3
    obtain ⟨w', q', b', u, r, st', hback, hb0, hb1, hbs, hdw, hdb, _, _, _, hu, hu2, hu4, hreq, hmr⟩ := hcanon w q b st h4
    obtain ⟨hz, hrb, hr0, hru, hnr, hwi, hdb', hdw', _⟩ := hprep w' q' b' u r st' hb0 hb1 hbs hu hu2 hu4 hreq hmr
    set z := bucketZ b'.1 (b'.2 - b'.1) ((halfS n : ℤ) - b'.2)
    obtain ⟨hcap, _, _, _, hb3, _⟩ := hvalid.entry_bounds z.1 z.2.1 z.2.2 u r hz hu2 hu4 hrb.1 hrb.2.1 hrb.2.2.1 hrb.2.2.2 hr0 hru hnr hwi
    have hsh := (dcW_shift_le (p := parP n) (d := b'.2 - b'.1) (g := (halfS n : ℤ) - b'.2)
      (zd := (z.2.1 : ℤ)) (zg := (z.2.2 : ℤ)) (ux := u.1) (uy := u.2) hp
      (by dsimp only [z, bucketZ]; omega) (by dsimp only [z, bucketZ]; omega)).1
    have h3z : 3 ≤ (z.2.1 : ℤ) + (z.2.2 : ℤ) := by dsimp only [z, bucketZ]; omega
    have hres := hb3 h3z
    apply hback
    refine helm_win_of_valid hn cert hvalid _ w' q' b' u r st' hb0 hb1 hbs hu hu2 (by omega) hmr hcap ?_
    rw [← hdw, hdw', hKp]; exact inner_arith_plus hres hsh
  · -- 4. bound_dcW0_edge_dcB2
    intro w q b st h4 hdw0 hed h2
    obtain ⟨w', q', b', u, r, st', hback, hb0, hb1, hbs, hdw, hdb, hed_iff, _, _, hu, hu2, hu4, hreq, hmr⟩ := hcanon w q b st h4
    obtain ⟨hz, hrb, hr0, hru, hnr, hwi, hdb', hdw', hed_imp⟩ := hprep w' q' b' u r st' hb0 hb1 hbs hu hu2 hu4 hreq hmr
    set z := bucketZ b'.1 (b'.2 - b'.1) ((halfS n : ℤ) - b'.2)
    obtain ⟨hcap, _, _, _, _, hbw0, hb4, _⟩ := hvalid.entry_bounds z.1 z.2.1 z.2.2 u r hz hu2 hu4 hrb.1 hrb.2.1 hrb.2.2.1 hrb.2.2.2 hr0 hru hnr hwi
    have hsh_all := dcW_shift_le (p := parP n) (d := b'.2 - b'.1) (g := (halfS n : ℤ) - b'.2)
      (zd := (z.2.1 : ℤ)) (zg := (z.2.2 : ℤ)) (ux := u.1) (uy := u.2) hp
      (by dsimp only [z, bucketZ]; omega) (by dsimp only [z, bucketZ]; omega)
    apply hback
    refine helm_win_of_valid hn cert hvalid _ w' q' b' u r st' hb0 hb1 hbs hu hu2 (by omega) hmr hcap ?_
    by_cases h4b : 4 ≤ (z.2.1 : ℤ) + (z.2.2 : ℤ)
    · have hle := hb4 h4b
      have hsh1 := hsh_all.1
      rw [← hdw', hdw, hdw0] at hsh1
      rw [hKp]
      exact inner_arith_dcw0_from_dcB4 hle hsh1
    · have hz_eq := bucketZ_eq_of_sum_lt4 (a := b'.1) (d := b'.2 - b'.1) (g := (halfS n : ℤ) - b'.2) (by omega) (by omega) h4b
      have hres := hbw0 ⟨by rw [hz_eq.1, hz_eq.2, ← hdw', hdw]; exact hdw0,
                         hed_imp (hed_iff.mpr hed), by rw [hz_eq.1, hz_eq.2, ← hdb', hdb]; exact h2⟩
      rw [hKp]
      exact inner_arith_zero hres hsh_all.2.2
  · -- 5. bound_dcB4
    intro w q b st h4 h4b
    obtain ⟨w', q', b', u, r, st', hback, hb0, hb1, hbs, hdw, hdb, _, _, _, hu, hu2, hu4, hreq, hmr⟩ := hcanon w q b st h4
    obtain ⟨hz, hrb, hr0, hru, hnr, hwi, hdb', hdw', _⟩ := hprep w' q' b' u r st' hb0 hb1 hbs hu hu2 hu4 hreq hmr
    set z := bucketZ b'.1 (b'.2 - b'.1) ((halfS n : ℤ) - b'.2)
    obtain ⟨hcap, _, _, _, _, _, hb4, _⟩ := hvalid.entry_bounds z.1 z.2.1 z.2.2 u r hz hu2 hu4 hrb.1 hrb.2.1 hrb.2.2.1 hrb.2.2.2 hr0 hru hnr hwi
    have hsh := (dcW_shift_le (p := parP n) (d := b'.2 - b'.1) (g := (halfS n : ℤ) - b'.2)
      (zd := (z.2.1 : ℤ)) (zg := (z.2.2 : ℤ)) (ux := u.1) (uy := u.2) hp
      (by dsimp only [z, bucketZ]; omega) (by dsimp only [z, bucketZ]; omega)).1
    have h4z : 4 ≤ (z.2.1 : ℤ) + (z.2.2 : ℤ) := by dsimp only [z, bucketZ]; omega
    have hres := hb4 h4z
    apply hback
    refine helm_win_of_valid hn cert hvalid _ w' q' b' u r st' hb0 hb1 hbs hu hu2 (by omega) hmr hcap ?_
    rw [← hdw, hdw', hKp]; exact inner_arith_plus hres hsh
  · -- 6. bound_s2_out3_edge
    intro w q b st h4 hed hgap
    obtain ⟨w', q', b', u, r, st', hback, hb0, hb1, hbs, hdw, hdb, hed_iff, _, _, hu, hu2, hu4, hreq, hmr⟩ := hcanon w q b st h4
    obtain ⟨hz, hrb, hr0, hru, hnr, hwi, hdb', hdw', hed_imp⟩ := hprep w' q' b' u r st' hb0 hb1 hbs hu hu2 hu4 hreq hmr
    set z := bucketZ b'.1 (b'.2 - b'.1) ((halfS n : ℤ) - b'.2)
    obtain ⟨hcap, _, _, _, _, _, _, hs2o3, _⟩ := hvalid.entry_bounds z.1 z.2.1 z.2.2 u r hz hu2 hu4 hrb.1 hrb.2.1 hrb.2.2.1 hrb.2.2.2 hr0 hru hnr hwi
    have hsh := (dcW_shift_le (p := parP n) (d := b'.2 - b'.1) (g := (halfS n : ℤ) - b'.2)
      (zd := (z.2.1 : ℤ)) (zg := (z.2.2 : ℤ)) (ux := u.1) (uy := u.2) hp
      (by dsimp only [z, bucketZ]; omega) (by dsimp only [z, bucketZ]; omega)).2.1
    have hzgap : max (max 0 (max (((z.2.1 : ℤ) + (z.2.2 : ℤ)) - u.1) (u.1 - ((z.2.1 : ℤ) + (z.2.2 : ℤ)) - parP n)))
                     (max 0 (max ((z.2.2 : ℤ) - u.2) (u.2 - (z.2.2 : ℤ) - parP n))) + 3 ≤ (z.2.1 : ℤ) + (z.2.2 : ℤ) :=
      hzgap_of_gap hp (by omega) (by omega) hu4 (by rw [← hdw', hdw, ← hdb', hdb]; exact hgap) (by omega)
    have hres := hs2o3 ⟨hed_imp (hed_iff.mpr hed), hzgap⟩
    apply hback
    refine helm_win_of_valid hn cert hvalid _ w' q' b' u r st' hb0 hb1 hbs hu hu2 (by omega) hmr hcap ?_
    rw [← hdw, hdw', hKp]; exact inner_arith_minus hres hsh
  · -- 7. bound_s2_p1_out2_edge_strong
    intro w q b st h4 hp1 hed hgap hstrong
    obtain ⟨w', q', b', u, r, st', hback, hb0, hb1, hbs, hdw, hdb, hed_iff, _, hss_iff, hu, hu2, hu4, hreq, hmr⟩ := hcanon w q b st h4
    obtain ⟨hz, hrb, hr0, hru, hnr, hwi, hdb', hdw', hed_imp⟩ := hprep w' q' b' u r st' hb0 hb1 hbs hu hu2 hu4 hreq hmr
    set z := bucketZ b'.1 (b'.2 - b'.1) ((halfS n : ℤ) - b'.2)
    obtain ⟨hcap, _, _, _, _, _, _, _, hs2p1, _⟩ := hvalid.entry_bounds z.1 z.2.1 z.2.2 u r hz hu2 hu4 hrb.1 hrb.2.1 hrb.2.2.1 hrb.2.2.2 hr0 hru hnr hwi
    have hsh := (dcW_shift_le (p := parP n) (d := b'.2 - b'.1) (g := (halfS n : ℤ) - b'.2)
      (zd := (z.2.1 : ℤ)) (zg := (z.2.2 : ℤ)) (ux := u.1) (uy := u.2) hp
      (by dsimp only [z, bucketZ]; omega) (by dsimp only [z, bucketZ]; omega)).2.1
    have hzgap : max (max 0 (max (((z.2.1 : ℤ) + (z.2.2 : ℤ)) - u.1) (u.1 - ((z.2.1 : ℤ) + (z.2.2 : ℤ)) - parP n)))
                     (max 0 (max ((z.2.2 : ℤ) - u.2) (u.2 - (z.2.2 : ℤ) - parP n))) + 2 ≤ (z.2.1 : ℤ) + (z.2.2 : ℤ) :=
      hzgap_of_gap hp (by omega) (by omega) hu4 (by rw [← hdw', hdw, ← hdb', hdb]; exact hgap) (by omega)
    have hzstrong : 4 ≤ (z.2.1 : ℤ) + (z.2.2 : ℤ) ∨
        (u.1 ≤ (z.2.1 : ℤ) + (z.2.2 : ℤ) + parP n ∧ u.2 ≤ (z.2.2 : ℤ) + parP n) := by
      rcases hstrong with h4b | hss
      · left; dsimp only [z, bucketZ]; omega
      · by_cases h4z : 4 ≤ (z.2.1 : ℤ) + (z.2.2 : ℤ)
        · exact Or.inl h4z
        · right
          have hz_eq : (z.2.1 : ℤ) = b'.2 - b'.1 ∧ (z.2.2 : ℤ) = (halfS n : ℤ) - b'.2 := by
            dsimp only [z, bucketZ] at h4z ⊢; omega
          have hss' := hss_iff.mpr hss
          unfold SameSide at hss'; rw [hu]; dsimp only; omega
    have hres := hs2p1 ⟨hp1, hed_imp (hed_iff.mpr hed), hzgap, hzstrong⟩
    apply hback
    refine helm_win_of_valid hn cert hvalid _ w' q' b' u r st' hb0 hb1 hbs hu hu2 (by omega) hmr hcap ?_
    rw [← hdw, hdw', hKp]; exact inner_arith_minus hres hsh
  · -- 8. bound_s2_p1_dcB6_out2_edge
    intro w q b st h4 hp1 hed h6 hgap
    obtain ⟨w', q', b', u, r, st', hback, hb0, hb1, hbs, hdw, hdb, hed_iff, _, _, hu, hu2, hu4, hreq, hmr⟩ := hcanon w q b st h4
    obtain ⟨hz, hrb, hr0, hru, hnr, hwi, hdb', hdw', hed_imp⟩ := hprep w' q' b' u r st' hb0 hb1 hbs hu hu2 hu4 hreq hmr
    set z := bucketZ b'.1 (b'.2 - b'.1) ((halfS n : ℤ) - b'.2)
    obtain ⟨hcap, _, _, _, _, _, _, _, _, hs2p1b6, _⟩ := hvalid.entry_bounds z.1 z.2.1 z.2.2 u r hz hu2 hu4 hrb.1 hrb.2.1 hrb.2.2.1 hrb.2.2.2 hr0 hru hnr hwi
    have hsh := (dcW_shift_le (p := parP n) (d := b'.2 - b'.1) (g := (halfS n : ℤ) - b'.2)
      (zd := (z.2.1 : ℤ)) (zg := (z.2.2 : ℤ)) (ux := u.1) (uy := u.2) hp
      (by dsimp only [z, bucketZ]; omega) (by dsimp only [z, bucketZ]; omega)).2.1
    have h6z : 6 ≤ (z.2.1 : ℤ) + (z.2.2 : ℤ) := by dsimp only [z, bucketZ]; omega
    have hzgap : max (max 0 (max (((z.2.1 : ℤ) + (z.2.2 : ℤ)) - u.1) (u.1 - ((z.2.1 : ℤ) + (z.2.2 : ℤ)) - parP n)))
                     (max 0 (max ((z.2.2 : ℤ) - u.2) (u.2 - (z.2.2 : ℤ) - parP n))) + 2 ≤ (z.2.1 : ℤ) + (z.2.2 : ℤ) :=
      hzgap_of_gap hp (by omega) (by omega) hu4 (by rw [← hdw', hdw, ← hdb', hdb]; exact hgap) (by omega)
    have hres := hs2p1b6 ⟨hp1, hed_imp (hed_iff.mpr hed), h6z, hzgap⟩
    apply hback
    refine helm_win_of_valid hn cert hvalid _ w' q' b' u r st' hb0 hb1 hbs hu hu2 (by omega) hmr hcap ?_
    rw [← hdw, hdw', hKp]; exact inner_arith_minus hres hsh
  · -- 9. bound_s2_dcB6_out3_edge
    intro w q b st h4 hed h6 hgap
    obtain ⟨w', q', b', u, r, st', hback, hb0, hb1, hbs, hdw, hdb, hed_iff, _, _, hu, hu2, hu4, hreq, hmr⟩ := hcanon w q b st h4
    obtain ⟨hz, hrb, hr0, hru, hnr, hwi, hdb', hdw', hed_imp⟩ := hprep w' q' b' u r st' hb0 hb1 hbs hu hu2 hu4 hreq hmr
    set z := bucketZ b'.1 (b'.2 - b'.1) ((halfS n : ℤ) - b'.2)
    obtain ⟨hcap, _, _, _, _, _, _, _, _, _, hs2b6o3⟩ := hvalid.entry_bounds z.1 z.2.1 z.2.2 u r hz hu2 hu4 hrb.1 hrb.2.1 hrb.2.2.1 hrb.2.2.2 hr0 hru hnr hwi
    have hsh := (dcW_shift_le (p := parP n) (d := b'.2 - b'.1) (g := (halfS n : ℤ) - b'.2)
      (zd := (z.2.1 : ℤ)) (zg := (z.2.2 : ℤ)) (ux := u.1) (uy := u.2) hp
      (by dsimp only [z, bucketZ]; omega) (by dsimp only [z, bucketZ]; omega)).2.1
    have h6z : 6 ≤ (z.2.1 : ℤ) + (z.2.2 : ℤ) := by dsimp only [z, bucketZ]; omega
    have hzgap : max (max 0 (max (((z.2.1 : ℤ) + (z.2.2 : ℤ)) - u.1) (u.1 - ((z.2.1 : ℤ) + (z.2.2 : ℤ)) - parP n)))
                     (max 0 (max ((z.2.2 : ℤ) - u.2) (u.2 - (z.2.2 : ℤ) - parP n))) + 3 ≤ (z.2.1 : ℤ) + (z.2.2 : ℤ) :=
      hzgap_of_gap hp (by omega) (by omega) hu4 (by rw [← hdw', hdw, ← hdb', hdb]; exact hgap) (by omega)
    have hres := hs2b6o3 ⟨hed_imp (hed_iff.mpr hed), h6z, hzgap⟩
    apply hback
    refine helm_win_of_valid hn cert hvalid _ w' q' b' u r st' hb0 hb1 hbs hu hu2 (by omega) hmr hcap ?_
    rw [← hdw, hdw', hKp]; exact inner_arith_minus hres hsh

/-- END-TO-END REDUCTION THEOREM FOR A225552 H2 (ALL n ≥ 25):
    Given a single finite ValidHelmCert for parity `parP n`, EVERY legal starting position
    on an n × n board (n ≥ 25) is a forced White win within T(n) moves. -/
theorem H2_of_validHelmCert (n : ℕ) (hn : 25 ≤ n)
    (cert : HelmCert (parP n)) (hvalid : ValidHelmCert (parP n) cert)
    (w q b : Pt) (st : Start n w q b) :
    Win n (T n) w q b :=
  H2_of_innerOracle n hn (innerOracle_of_validHelmCert n hn cert hvalid) w q b st

end H2Proof
