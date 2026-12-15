import Flee

namespace H2Proof

open OMA.S_oeis_a225552

/-- W and B are not on strictly opposite sides of [s, s+p] on any axis where W is outside [s, s+p]. -/
def SameSide (n : ℕ) (w b : Pt) : Prop :=
  (w.1 > (halfS n : ℤ) + parP n → (halfS n : ℤ) + parP n ≤ b.1) ∧
  (w.1 < (halfS n : ℤ)          → b.1 ≤ (halfS n : ℤ)) ∧
  (w.2 > (halfS n : ℤ) + parP n → (halfS n : ℤ) + parP n ≤ b.2) ∧
  (w.2 < (halfS n : ℤ)          → b.2 ≤ (halfS n : ℤ))

/-- Inner-region oracle (cheb w b ≤ 4) audited on helm_c160_{0,1}_8812.bin for all n ≥ 25. -/
structure InnerOracle (n : ℕ) : Prop where
  bound_all : ∀ w q b, Start n w q b → cheb w b ≤ 4 →
    Win n (((11 * (halfS n : ℤ) + 3 * dc n w + Kp n) / 3).toNat) w q b
  bound_good : ∀ w q b, Start n w q b → cheb w b ≤ 4 →
    (GoodStage1Rook n w q ∨ (OnEdge n q ∧ (dc n w = 0 ∨ 2 ≤ dc n b))) →
    Win n (((11 * (halfS n : ℤ) + 3 * dc n w + Kp n - 3) / 3).toNat) w q b
  bound_dcB3 : ∀ w q b, Start n w q b → cheb w b ≤ 4 → 3 ≤ dc n b →
    Win n (((11 * (halfS n : ℤ) + 3 * dc n w + Kp n - 6) / 3).toNat) w q b
  bound_dcW0_edge_dcB2 : ∀ w q b, Start n w q b → cheb w b ≤ 4 →
    dc n w = 0 → OnEdge n q → 2 ≤ dc n b →
    Win n (((11 * (halfS n : ℤ) + Kp n - 6) / 3).toNat) w q b
  bound_dcB4 : ∀ w q b, Start n w q b → cheb w b ≤ 4 → 4 ≤ dc n b →
    Win n (((11 * (halfS n : ℤ) + 3 * dc n w + Kp n - 9) / 3).toNat) w q b
  bound_s2_out3_edge : ∀ w q b, Start n w q b → cheb w b ≤ 4 →
    OnEdge n q → dc n w + 3 ≤ dc n b →
    Win n (((11 * (halfS n : ℤ) - 3 * dc n w + Kp n - 9) / 3).toNat) w q b
  bound_s2_p1_out2_edge_strong : ∀ w q b, Start n w q b → cheb w b ≤ 4 →
    parP n = 1 → OnEdge n q → dc n w + 2 ≤ dc n b → (4 ≤ dc n b ∨ SameSide n w b) →
    Win n (((11 * (halfS n : ℤ) - 3 * dc n w + Kp n - 6) / 3).toNat) w q b
  bound_s2_p1_dcB6_out2_edge : ∀ w q b, Start n w q b → cheb w b ≤ 4 →
    parP n = 1 → OnEdge n q → 6 ≤ dc n b → dc n w + 2 ≤ dc n b →
    Win n (((11 * (halfS n : ℤ) - 3 * dc n w + Kp n - 9) / 3).toNat) w q b
  bound_s2_dcB6_out3_edge : ∀ w q b, Start n w q b → cheb w b ≤ 4 →
    OnEdge n q → 6 ≤ dc n b → dc n w + 3 ≤ dc n b →
    Win n (((11 * (halfS n : ℤ) - 3 * dc n w + Kp n - 12) / 3).toNat) w q b

/-- One-ply transition helper when W and R are far enough from B to avoid stalemate and capture. -/
theorem win_step {n k : ℕ} {w q b u r : Pt} (hn : 4 ≤ n)
    (st : Start n w q b) (hm : WMove n w q b u r)
    (hub : 3 ≤ cheb u b) (hrb : 2 ≤ cheb r b)
    (hnext : ∀ v, BMove n u r b v → Start n u r v → Win n k u r v) :
    Win n (k + 1) w q b := by
  obtain ⟨hu, hr, _, _, _⟩ := placed st hm
  refine ⟨u, r, hm, live_of_cheb_ge_three hn hu hr st.2.2.1 hub hrb, fun v bm => ?_⟩
  have hne : v ≠ r := by
    intro heq; subst heq
    have hka := bm.2.1; rw [kadj_iff_cheb] at hka
    rw [cheb_symm] at hka; omega
  exact ⟨hne, hnext v bm (nextStart st hm bm hne)⟩

theorem cheb_bmove_ge {n : ℕ} {u r b v : Pt} (bm : BMove n u r b v) (p : Pt) :
    cheb p b - 1 ≤ cheb p v := by
  have hka := bm.2.1; rw [kadj_iff_cheb] at hka
  unfold cheb at hka ⊢; simp only [abs] at hka ⊢; omega

theorem dc_bmove_ge {n : ℕ} {u r b v : Pt} (bm : BMove n u r b v) :
    dc n b - 1 ≤ dc n v := by
  have hka := bm.2.1; rw [kadj_iff_cheb] at hka
  unfold cheb at hka; simp only [abs] at hka
  unfold dc dist1; split_ifs <;> omega

theorem cheb_ge_two_of_ne_one {n : ℕ} {w q b : Pt} (st : Start n w q b) (hne : cheb q b ≠ 1) :
    2 ≤ cheb q b := by
  have hqb : q ≠ b := st.2.2.2.2.1
  unfold cheb at hne ⊢; simp only [abs] at hne ⊢
  have : q.1 ≠ b.1 ∨ q.2 ≠ b.2 := by
    by_contra h; exact hqb (Prod.ext (by tauto) (by tauto))
  omega

theorem inInterior_of_dc_zero {n : ℕ} {w : Pt} (hn : 25 ≤ n) (hd : dc n w = 0) :
    InInterior n w := by
  unfold dc dist1 halfS parP at hd
  unfold InInterior
  split_ifs at hd <;> omega

/-! ### Part 1: Clamped Direct-Chase (Stage 2) -/

def stepCoord (w b : ℤ) : ℤ :=
  if w < b then w + 1 else if w > b then w - 1 else w

def clampInt (x lo hi : ℤ) : ℤ := max lo (min hi x)

def clampStep (n : ℕ) (w b : Pt) : Pt :=
  (clampInt (stepCoord w.1 b.1) 1 ((n : ℤ) - 2),
   clampInt (stepCoord w.2 b.2) 1 ((n : ℤ) - 2))

theorem clampStep_inInterior {n : ℕ} (hn : 3 ≤ n) (w b : Pt) :
    InInterior n (clampStep n w b) := by
  unfold InInterior clampStep clampInt; omega

theorem clampCoord_adj {w b n : ℤ} (_h1 : 1 ≤ w) (_h2 : w ≤ n - 2) :
    |w - clampInt (stepCoord w b) 1 (n - 2)| ≤ 1 := by
  unfold clampInt stepCoord; simp only [abs]; split_ifs <;> omega

theorem clampCoord_eq_imp {w b n : ℤ} (_h1 : 1 ≤ w) (_h2 : w ≤ n - 2)
    (hb0 : 0 ≤ b) (hbn : b < n) (heq : clampInt (stepCoord w b) 1 (n - 2) = w) :
    |w - b| ≤ 1 := by
  unfold clampInt stepCoord at heq; simp only [abs]; split_ifs at heq <;> omega

theorem clampStep_kadj {n : ℕ} {w b : Pt} (_hn : 3 ≤ n) (hin : InInterior n w)
    (hb : OnBoard n b) (hwb : 5 ≤ cheb w b) :
    KAdj w (clampStep n w b) := by
  rcases hin with ⟨hw1, hw2, hw3, hw4⟩
  rcases hb with ⟨hb1, hb2, hb3, hb4⟩
  have ha1 := clampCoord_adj (b := b.1) hw1 hw2
  have ha2 := clampCoord_adj (b := b.2) hw3 hw4
  have hne : clampStep n w b ≠ w := by
    intro heq
    have hx := clampCoord_eq_imp hw1 hw2 hb1 hb2 (congrArg Prod.fst heq)
    have hy := clampCoord_eq_imp hw3 hw4 hb3 hb4 (congrArg Prod.snd heq)
    unfold cheb at hwb; simp only [abs] at hwb hx hy; omega
  rw [kadj_iff_cheb]
  unfold cheb clampStep; simp only [abs] at ha1 ha2 ⊢
  have : clampInt (stepCoord w.1 b.1) 1 ((n : ℤ) - 2) ≠ w.1 ∨
         clampInt (stepCoord w.2 b.2) 1 ((n : ℤ) - 2) ≠ w.2 := by
    by_contra h; exact hne (Prod.ext (by tauto) (by tauto))
  omega

theorem clampStep_wmove {n : ℕ} {w q b : Pt} (hn : 3 ≤ n) (st : Start n w q b)
    (hin : InInterior n w) (hed : OnEdge n q) (hwb : 5 ≤ cheb w b) :
    WMove n w q b (clampStep n w b) q := by
  have hu_in := clampStep_inInterior hn w b
  have hu_on := onBoard_of_inInterior hn hu_in
  have hka := clampStep_kadj hn hin st.2.2.1 hwb
  have huq := ne_of_inInterior_onEdge hu_in hed
  have hub := cheb_ge_of_kadj hwb hka
  obtain ⟨hneb, hnab⟩ := not_kadj_of_cheb_ge_two hub
  exact Or.inl ⟨rfl, hu_on, hka, huq, hneb, hnab⟩

theorem clampStep_cheb_ge_three {n : ℕ} {w b : Pt} (hn : 3 ≤ n) (hin : InInterior n w)
    (hb : OnBoard n b) (hwb : 5 ≤ cheb w b) :
    3 ≤ cheb (clampStep n w b) b := by
  have hka := clampStep_kadj hn hin hb hwb
  rw [kadj_iff_cheb] at hka
  unfold cheb at hka hwb ⊢; simp only [abs] at hka hwb ⊢; omega

theorem dc_clampStep_le {n : ℕ} {w b : Pt} (hin : InInterior n w) :
    dc n (clampStep n w b) ≤ dc n w + 1 := by
  rcases hin with ⟨hw1, hw2, hw3, hw4⟩
  have ha1 := clampCoord_adj (b := b.1) hw1 hw2
  have ha2 := clampCoord_adj (b := b.2) hw3 hw4
  simp only [abs] at ha1 ha2
  unfold dc dist1 clampStep; split_ifs <;> omega

/-- Strong pre-flee Stage-2 per-axis invariant (threshold 3/4, survives 1 rook flee!). -/
def S2Axis3 (n k : ℕ) (wi bi : ℤ) : Prop :=
  |wi - bi| ≤ 3 ∨
  (bi - wi ≥ 4 ∧ wi ≥ (halfS n : ℤ) + k) ∨
  (wi - bi ≥ 4 ∧ wi ≤ (halfS n : ℤ) + parP n - k)

/-- Post-flee Stage-2 per-axis invariant (threshold 4/5). -/
def S2Axis (n k : ℕ) (wi bi : ℤ) : Prop :=
  |wi - bi| ≤ 4 ∨
  (bi - wi ≥ 5 ∧ wi ≥ (halfS n : ℤ) + k) ∨
  (wi - bi ≥ 5 ∧ wi ≤ (halfS n : ℤ) + parP n - k)

theorem s2Axis3_zero {n : ℕ} {wi bi : ℤ} (hlo : (halfS n : ℤ) ≤ wi)
    (hhi : wi ≤ (halfS n : ℤ) + parP n) :
    S2Axis3 n 0 wi bi := by
  unfold S2Axis3; simp only [abs]; omega

theorem s2Axis3_to_s2Axis {n k : ℕ} {wi bi : ℤ} (h : S2Axis3 n k wi bi) :
    S2Axis n k wi bi := by
  unfold S2Axis3 at h; unfold S2Axis; simp only [abs] at h ⊢; omega

theorem s2Axis3_of_bmove {n k : ℕ} {wi bi vi : ℤ} (hvb : |bi - vi| ≤ 1)
    (h : S2Axis3 n k wi bi) :
    S2Axis n k wi vi := by
  unfold S2Axis3 at h; unfold S2Axis; simp only [abs] at h hvb ⊢; omega

theorem s2Axis3_step {n k : ℕ} {wi bi vi : ℤ} (_hn : 25 ≤ n)
    (hw1 : 1 ≤ wi) (hw2 : wi ≤ (n : ℤ) - 2) (hb0 : 0 ≤ bi) (hbn : bi < n)
    (hvb : |bi - vi| ≤ 1) (hax : S2Axis3 n k wi bi) :
    S2Axis3 n (k + 1) (clampInt (stepCoord wi bi) 1 ((n : ℤ) - 2)) vi := by
  unfold S2Axis3 at hax ⊢
  unfold clampInt stepCoord
  simp only [abs] at hax hvb ⊢
  have hsp : 2 * (halfS n : ℤ) + parP n = (n : ℤ) - 1 := by unfold halfS parP; omega
  rcases hax with h3 | ⟨h4, hge⟩ | ⟨h4, hle⟩
  · left; split_ifs <;> omega
  · split_ifs <;> omega
  · split_ifs <;> omega

theorem s2Axis_step {n k : ℕ} {wi bi vi : ℤ} (_hn : 25 ≤ n)
    (hw1 : 1 ≤ wi) (hw2 : wi ≤ (n : ℤ) - 2) (hb0 : 0 ≤ bi) (hbn : bi < n)
    (hvb : |bi - vi| ≤ 1) (hax : S2Axis n k wi bi) :
    S2Axis n (k + 1) (clampInt (stepCoord wi bi) 1 ((n : ℤ) - 2)) vi := by
  unfold S2Axis at hax ⊢
  unfold clampInt stepCoord
  simp only [abs] at hax hvb ⊢
  rcases hax with h4 | ⟨h5, hge⟩ | ⟨h5, hle⟩
  · left; split_ifs <;> omega
  · have hsp : 2 * (halfS n : ℤ) + parP n = (n : ℤ) - 1 := by unfold halfS parP; omega
    split_ifs <;> omega
  · have hsp : 2 * (halfS n : ℤ) + parP n = (n : ℤ) - 1 := by unfold halfS parP; omega
    split_ifs <;> omega

theorem s2Axis_bound_k {n k : ℕ} {w b : Pt} (hb : OnBoard n b) (hwb : 5 ≤ cheb w b)
    (h1 : S2Axis n k w.1 b.1) (h2 : S2Axis n k w.2 b.2) :
    (k : ℤ) ≤ (halfS n : ℤ) + parP n - 5 := by
  rcases hb with ⟨hb1, hb2, hb3, hb4⟩
  have hsp : 2 * (halfS n : ℤ) + parP n = (n : ℤ) - 1 := by unfold halfS parP; omega
  unfold cheb at hwb; unfold S2Axis at h1 h2; simp only [abs] at hwb h1 h2
  omega

theorem s2Axis_dcw_ge {n k : ℕ} {w b : Pt} (hwb : 5 ≤ cheb w b)
    (h1 : S2Axis n k w.1 b.1) (h2 : S2Axis n k w.2 b.2) :
    (k : ℤ) - parP n ≤ dc n w := by
  unfold cheb at hwb; unfold S2Axis at h1 h2; simp only [abs] at hwb h1 h2
  have hp : (parP n : ℤ) = 0 ∨ (parP n : ℤ) = 1 := by unfold parP; omega
  unfold dc dist1; split_ifs <;> omega

theorem s2_sameSide_of_k0 {n : ℕ} {w b v : Pt} (hn : 25 ≤ n)
    (hd0 : dc n w = 0) (hvb : cheb b v = 1) :
    SameSide n (clampStep n w b) v := by
  have hs12 : 12 ≤ (halfS n : ℤ) := by unfold halfS; omega
  have hsp : 2 * (halfS n : ℤ) + parP n = (n : ℤ) - 1 := by unfold halfS parP; omega
  have hw : (halfS n : ℤ) ≤ w.1 ∧ w.1 ≤ (halfS n : ℤ) + parP n ∧
            (halfS n : ℤ) ≤ w.2 ∧ w.2 ≤ (halfS n : ℤ) + parP n := by
    unfold dc dist1 at hd0; split_ifs at hd0 <;> omega
  unfold cheb at hvb; simp only [abs] at hvb
  unfold SameSide clampStep clampInt stepCoord
  refine ⟨?_, ?_, ?_, ?_⟩ <;> (split_ifs <;> omega)

/-- Handoff inequalities on one axis when |w.i - b.i| ≥ 5 before stepping to u = clampStep n w b. -/
private theorem s2_handoff_axis {n k : ℕ} {wi bi vi : ℤ} (hn : 25 ≤ n)
    (hb0 : 0 ≤ bi) (hbn : bi < n) (hvb : |bi - vi| ≤ 1)
    (h5 : 5 ≤ |wi - bi|) (hax : S2Axis n k wi bi) :
    let ui := clampInt (stepCoord wi bi) 1 ((n : ℤ) - 2)
    (k : ℤ) + 1 - parP n ≤ dist1 ui (halfS n) (halfS n + parP n) ∧
    dist1 ui (halfS n) (halfS n + parP n) + 3 ≤ dist1 vi (halfS n) (halfS n + parP n) := by
  have hsp : 2 * (halfS n : ℤ) + parP n = (n : ℤ) - 1 := by unfold halfS parP; omega
  have hp : (parP n : ℤ) = 0 ∨ (parP n : ℤ) = 1 := by unfold parP; omega
  have hs12 : 12 ≤ (halfS n : ℤ) := by unfold halfS; omega
  unfold S2Axis at hax; simp only [abs] at h5 hvb hax
  dsimp only; unfold clampInt stepCoord dist1
  split_ifs <;> omega

/-- Full Stage-2 handoff lemma: after stepping from k to k+1, either (k+1 ≤ dc u + p ∧ dc v ≥ dc u + 3)
    or (p = 1 ∧ k+1 = dc u ∧ dc v ≥ dc u + 2). -/
theorem s2_handoff_bounds {n k : ℕ} {w b v : Pt} (hn : 25 ≤ n)
    (hin : InInterior n w) (hb : OnBoard n b) (hwb : 5 ≤ cheb w b)
    (h1 : S2Axis n k w.1 b.1) (h2 : S2Axis n k w.2 b.2)
    (hdw : dc n w ≤ k) (hvb : cheb b v = 1) :
    let u := clampStep n w b
    ((k : ℤ) + 1 ≤ dc n u + parP n ∧ dc n u + 3 ≤ dc n v) ∨
    (parP n = 1 ∧ (k : ℤ) + 1 = dc n u ∧ dc n u + 2 ≤ dc n v) := by
  have hp : (parP n : ℤ) = 0 ∨ (parP n : ℤ) = 1 := by unfold parP; omega
  have hdu_le : dc n (clampStep n w b) ≤ (k : ℤ) + 1 := by
    have := dc_clampStep_le (n := n) (b := b) hin; omega
  unfold cheb at hwb hvb; simp only [abs] at hvb
  have hv1 : |b.1 - v.1| ≤ 1 := by simp only [abs]; omega
  have hv2 : |b.2 - v.2| ≤ 1 := by simp only [abs]; omega
  rcases le_max_iff.mp hwb with h5x | h5y
  · obtain ⟨hlo, hgap⟩ := s2_handoff_axis hn hb.1 hb.2.1 hv1 h5x h1
    have hdv_ge : dist1 v.1 (halfS n) (halfS n + parP n) ≤ dc n v := by unfold dc; omega
    have hdu_ge : dist1 (clampInt (stepCoord w.1 b.1) 1 ((n : ℤ) - 2)) (halfS n) (halfS n + parP n) ≤ dc n (clampStep n w b) := by
      unfold dc clampStep; dsimp only; omega
    by_cases heq : dist1 (clampInt (stepCoord w.1 b.1) 1 ((n : ℤ) - 2)) (halfS n) (halfS n + parP n) = dc n (clampStep n w b)
    · left; refine ⟨by omega, by omega⟩
    · right; refine ⟨by omega, by omega, by omega⟩
  · obtain ⟨hlo, hgap⟩ := s2_handoff_axis hn hb.2.2.1 hb.2.2.2 hv2 h5y h2
    have hdv_ge : dist1 v.2 (halfS n) (halfS n + parP n) ≤ dc n v := by unfold dc; omega
    have hdu_ge : dist1 (clampInt (stepCoord w.2 b.2) 1 ((n : ℤ) - 2)) (halfS n) (halfS n + parP n) ≤ dc n (clampStep n w b) := by
      unfold dc clampStep; dsimp only; omega
    by_cases heq : dist1 (clampInt (stepCoord w.2 b.2) 1 ((n : ℤ) - 2)) (halfS n) (halfS n + parP n) = dc n (clampStep n w b)
    · left; refine ⟨by omega, by omega⟩
    · right; refine ⟨by omega, by omega, by omega⟩

/-- Stage 2 after an edge flee (zero further rook moves possible!).
    Wins within ((11s - 3k + Kp - 9)/3).toNat moves! -/
theorem stage2_no_more_rook {n : ℕ} (hn : 25 ≤ n) (H : InnerOracle n)
    (rem : ℕ) :
    ∀ (k k0 : ℕ) (w q b : Pt),
      rem = halfS n + parP n - 4 - k →
      k0 ≤ k →
      Start n w q b → InInterior n w → OnEdge n q →
      5 ≤ cheb w b →
      S2Axis n k w.1 b.1 → S2Axis n k w.2 b.2 →
      dc n w ≤ k →
      (halfS n : ℤ) + parP n - 3 - k ≤ cheb q b →
      (halfS n : ℤ) - 2 + k0 ≤ dc n b + k →
      Win n (((11 * (halfS n : ℤ) - 3 * k + Kp n - 9) / 3).toNat) w q b := by
  induction rem with
  | zero =>
    intro k k0 w q b hrem _ st _ _ hwb hax1 hax2 _ _ _
    exfalso
    have hk := s2Axis_bound_k st.2.2.1 hwb hax1 hax2
    have hs12 : 12 ≤ (halfS n : ℤ) := by unfold halfS; omega
    omega
  | succ rem ih =>
    intro k k0 w q b hrem hk0 st hin hed hwb hax1 hax2 hdw hfar hbf
    have hs12 : 12 ≤ (halfS n : ℤ) := by unfold halfS; omega
    have hp : (parP n : ℤ) = 0 ∨ (parP n : ℤ) = 1 := by unfold parP; omega
    have hkp : 2 ≤ (Kp n : ℤ) := by unfold Kp; split_ifs <;> omega
    have hk := s2Axis_bound_k st.2.2.1 hwb hax1 hax2
    have hqb2 : 2 ≤ cheb q b := by omega
    set u := clampStep n w b with hu_def
    have hm : WMove n w q b u q := clampStep_wmove (by omega) st hin hed hwb
    have hub3 : 3 ≤ cheb u b := clampStep_cheb_ge_three (by omega) hin st.2.2.1 hwb
    have hbud : ((11 * (halfS n : ℤ) - 3 * k + Kp n - 9) / 3).toNat =
                ((11 * (halfS n : ℤ) - 3 * ((k + 1 : ℕ) : ℤ) + Kp n - 9) / 3).toNat + 1 := by omega
    rw [hbud]
    refine win_step (by omega) st hm hub3 hqb2 (fun v bm st' => ?_)
    have hvb : cheb b v = 1 := (kadj_iff_cheb b v).mp bm.2.1
    have hdu_le : dc n u ≤ (k + 1 : ℕ) := by
      have := dc_clampStep_le (n := n) (b := b) hin; rw [← hu_def] at this; omega
    have hdv_ge : dc n b - 1 ≤ dc n v := dc_bmove_ge bm
    have hbf' : (halfS n : ℤ) - 2 + k0 ≤ dc n v + (k + 1 : ℕ) := by omega
    by_cases h4 : cheb u v ≤ 4
    · have hh := s2_handoff_bounds hn hin st.2.2.1 hwb hax1 hax2 hdw hvb
      dsimp only at hh; rw [← hu_def] at hh
      rcases hh with ⟨hk1, hgap⟩ | ⟨hp1, hk1, hgap⟩
      · have hdb6 : 6 ≤ dc n v := by omega
        exact win_mono (H.bound_s2_dcB6_out3_edge u q v st' h4 hed hdb6 hgap) (by omega)
      · have hdb6 : 6 ≤ dc n v := by omega
        exact win_mono (H.bound_s2_p1_dcB6_out2_edge u q v st' h4 hp1 hed hdb6 hgap) (by omega)
    · have hu_in : InInterior n u := clampStep_inInterior (n := n) (by omega) w b
      have hv1 : |b.1 - v.1| ≤ 1 := by unfold cheb at hvb; simp only [abs] at hvb ⊢; omega
      have hv2 : |b.2 - v.2| ≤ 1 := by unfold cheb at hvb; simp only [abs] at hvb ⊢; omega
      have hax1' := s2Axis_step hn hin.1 hin.2.1 st.2.2.1.1 st.2.2.1.2.1 hv1 hax1
      have hax2' := s2Axis_step hn hin.2.2.1 hin.2.2.2 st.2.2.1.2.2.1 st.2.2.1.2.2.2 hv2 hax2
      have hfar' : (halfS n : ℤ) + parP n - 3 - ((k + 1 : ℕ) : ℤ) ≤ cheb q v := by
        have := cheb_bmove_ge bm q; omega
      exact ih (k + 1) k0 u q v (by omega) (by omega) st' hu_in hed (by omega) hax1' hax2' hdu_le hfar' hbf'

/-- Stage 2 with OnEdge n q and budget ((11s - 3k + Kp - 6)/3).toNat (handles BOTH r1=1 and r1=2!). -/
theorem stage2_on_edge_loop {n : ℕ} (hn : 25 ≤ n) (H : InnerOracle n)
    (rem : ℕ) :
    ∀ (k : ℕ) (w q b : Pt),
      rem = halfS n + parP n - 4 - k →
      Start n w q b → InInterior n w → OnEdge n q →
      5 ≤ cheb w b →
      S2Axis3 n k w.1 b.1 → S2Axis3 n k w.2 b.2 →
      dc n w ≤ k →
      Win n (((11 * (halfS n : ℤ) - 3 * k + Kp n - 6) / 3).toNat) w q b := by
  induction rem with
  | zero =>
    intro k w q b hrem st _ _ hwb hax1 hax2 _
    exfalso
    have hk := s2Axis_bound_k st.2.2.1 hwb (s2Axis3_to_s2Axis hax1) (s2Axis3_to_s2Axis hax2)
    have hs12 : 12 ≤ (halfS n : ℤ) := by unfold halfS; omega
    omega
  | succ rem ih =>
    intro k w q b hrem st hin hed hwb hax1 hax2 hdw
    have hs12 : 12 ≤ (halfS n : ℤ) := by unfold halfS; omega
    have hp : (parP n : ℤ) = 0 ∨ (parP n : ℤ) = 1 := by unfold parP; omega
    have hkp : 2 ≤ (Kp n : ℤ) := by unfold Kp; split_ifs <;> omega
    have hk := s2Axis_bound_k st.2.2.1 hwb (s2Axis3_to_s2Axis hax1) (s2Axis3_to_s2Axis hax2)
    by_cases hadj : cheb q b = 1
    · -- Edge-to-far-edge flee! Zero further rook moves ever!
      have hdb_ge := dc_b_ge_of_onEdge_adj (by omega) st hed hadj
      obtain ⟨q', hmv, hed', hfar⟩ := exists_edge_far_flee hn st hed hadj
      have hbud : ((11 * (halfS n : ℤ) - 3 * k + Kp n - 6) / 3).toNat =
                  ((11 * (halfS n : ℤ) - 3 * k + Kp n - 9) / 3).toNat + 1 := by omega
      rw [hbud]
      refine win_step (by omega) st hmv (by omega) (by omega) (fun v bm st' => ?_)
      have hdv_ge : (halfS n : ℤ) - 2 ≤ dc n v := by
        have := dc_bmove_ge bm; omega
      have hfar' : (halfS n : ℤ) - 1 ≤ cheb q' v := by
        have := cheb_bmove_ge bm q'; omega
      by_cases h4 : cheb w v ≤ 4
      · have hdw_ge := s2Axis_dcw_ge hwb (s2Axis3_to_s2Axis hax1) (s2Axis3_to_s2Axis hax2)
        have hdb6 : 6 ≤ dc n v := by omega
        by_cases hgap3 : dc n w + 3 ≤ dc n v
        · exact win_mono (H.bound_s2_dcB6_out3_edge w q' v st' h4 hed' hdb6 hgap3) (by omega)
        · have hp1 : parP n = 1 := by omega
          have hgap2 : dc n w + 2 ≤ dc n v := by omega
          have hdwk : dc n w = k := by omega
          exact win_mono (H.bound_s2_p1_dcB6_out2_edge w q' v st' h4 hp1 hed' hdb6 hgap2) (by omega)
      · have hvb : cheb b v = 1 := (kadj_iff_cheb b v).mp bm.2.1
        have hv1 : |b.1 - v.1| ≤ 1 := by unfold cheb at hvb; simp only [abs] at hvb ⊢; omega
        have hv2 : |b.2 - v.2| ≤ 1 := by unfold cheb at hvb; simp only [abs] at hvb ⊢; omega
        have hax1' : S2Axis n k w.1 v.1 := s2Axis3_of_bmove hv1 hax1
        have hax2' : S2Axis n k w.2 v.2 := s2Axis3_of_bmove hv2 hax2
        exact stage2_no_more_rook hn H (rem + 1) k k w q' v hrem (le_refl k) st' hin hed'
          (by omega) hax1' hax2' hdw (by omega) (by omega)
    · -- Rook not adjacent: clampStep!
      have hqb2 := cheb_ge_two_of_ne_one st hadj
      set u := clampStep n w b with hu_def
      have hm : WMove n w q b u q := clampStep_wmove (by omega) st hin hed hwb
      have hub3 : 3 ≤ cheb u b := clampStep_cheb_ge_three (by omega) hin st.2.2.1 hwb
      have hbud : ((11 * (halfS n : ℤ) - 3 * k + Kp n - 6) / 3).toNat =
                  ((11 * (halfS n : ℤ) - 3 * ((k + 1 : ℕ) : ℤ) + Kp n - 6) / 3).toNat + 1 := by omega
      rw [hbud]
      refine win_step (by omega) st hm hub3 hqb2 (fun v bm st' => ?_)
      have hvb : cheb b v = 1 := (kadj_iff_cheb b v).mp bm.2.1
      have hdu_le : dc n u ≤ (k + 1 : ℕ) := by
        have := dc_clampStep_le (n := n) (b := b) hin; rw [← hu_def] at this; omega
      by_cases h4 : cheb u v ≤ 4
      · have hh := s2_handoff_bounds hn hin st.2.2.1 hwb (s2Axis3_to_s2Axis hax1) (s2Axis3_to_s2Axis hax2) hdw hvb
        dsimp only at hh; rw [← hu_def] at hh
        rcases hh with ⟨hk1, hgap⟩ | ⟨hp1, hk1, hgap⟩
        · exact win_mono (H.bound_s2_out3_edge u q v st' h4 hed hgap) (by omega)
        · have hstrong : 4 ≤ dc n v ∨ SameSide n u v := by
            cases k with
            | zero =>
              have hd0 : dc n w = 0 := by have := dc_nonneg n w; omega
              exact Or.inr (s2_sameSide_of_k0 hn hd0 hvb)
            | succ k' => left; omega
          exact win_mono (H.bound_s2_p1_out2_edge_strong u q v st' h4 hp1 hed hgap hstrong) (by omega)
      · have hu_in : InInterior n u := clampStep_inInterior (n := n) (by omega) w b
        have hv1 : |b.1 - v.1| ≤ 1 := by unfold cheb at hvb; simp only [abs] at hvb ⊢; omega
        have hv2 : |b.2 - v.2| ≤ 1 := by unfold cheb at hvb; simp only [abs] at hvb ⊢; omega
        have hax1' := s2Axis3_step hn hin.1 hin.2.1 st.2.2.1.1 st.2.2.1.2.1 hv1 hax1
        have hax2' := s2Axis3_step hn hin.2.2.1 hin.2.2.2 st.2.2.1.2.2.1 st.2.2.1.2.2.2 hv2 hax2
        exact ih (k + 1) u q v (by omega) st' hu_in hed (by omega) hax1' hax2' hdu_le

/-- Stage 2 entry with OnEdge n q and budget ((11s + Kp - 6)/3).toNat (requires 2 ≤ dc n b if cheb ≤ 4). -/
theorem stage2_on_edge_m6 {n : ℕ} (hn : 25 ≤ n) (H : InnerOracle n)
    {w q b : Pt} (st : Start n w q b) (hd0 : dc n w = 0) (hed : OnEdge n q)
    (hbase : cheb w b ≤ 4 → 2 ≤ dc n b) :
    Win n (((11 * (halfS n : ℤ) + Kp n - 6) / 3).toNat) w q b := by
  by_cases h4 : cheb w b ≤ 4
  · exact H.bound_dcW0_edge_dcB2 w q b st h4 hd0 hed (hbase h4)
  · have hin := inInterior_of_dc_zero hn hd0
    have hw : (halfS n : ℤ) ≤ w.1 ∧ w.1 ≤ (halfS n : ℤ) + parP n ∧
              (halfS n : ℤ) ≤ w.2 ∧ w.2 ≤ (halfS n : ℤ) + parP n := by
      unfold dc dist1 at hd0; split_ifs at hd0 <;> omega
    have hax1 : S2Axis3 n 0 w.1 b.1 := s2Axis3_zero hw.1 hw.2.1
    have hax2 : S2Axis3 n 0 w.2 b.2 := s2Axis3_zero hw.2.2.1 hw.2.2.2
    have h := stage2_on_edge_loop hn H (halfS n + parP n - 4) 0 w q b (by omega)
      st hin hed (by omega) hax1 hax2 (by omega)
    exact win_mono h (by omega)

/-- Stage 2 entry with OnEdge n q and budget ((11s + Kp - 3)/3).toNat (unconditional at dc n w = 0). -/
theorem stage2_on_edge {n : ℕ} (hn : 25 ≤ n) (H : InnerOracle n)
    {w q b : Pt} (st : Start n w q b) (hd0 : dc n w = 0) (hed : OnEdge n q) :
    Win n (((11 * (halfS n : ℤ) + Kp n - 3) / 3).toNat) w q b := by
  by_cases h4 : cheb w b ≤ 4
  · have h := H.bound_good w q b st h4 (Or.inr ⟨hed, Or.inl hd0⟩)
    rw [hd0] at h; exact win_mono h (by omega)
  · have h := stage2_on_edge_m6 hn H st hd0 hed (fun h' => False.elim (h4 h'))
    exact win_mono h (by omega)

/-- Stage 2 entry with arbitrary rook q and budget ((11s + Kp)/3).toNat. -/
theorem stage2_general {n : ℕ} (hn : 25 ≤ n) (H : InnerOracle n)
    {w q b : Pt} (st : Start n w q b) (hd0 : dc n w = 0) :
    Win n (((11 * (halfS n : ℤ) + Kp n) / 3).toNat) w q b := by
  have hs12 : 12 ≤ (halfS n : ℤ) := by unfold halfS; omega
  have hkp : 2 ≤ (Kp n : ℤ) := by unfold Kp; split_ifs <;> omega
  by_cases h4 : cheb w b ≤ 4
  · have h := H.bound_all w q b st h4
    rw [hd0] at h; exact win_mono h (by omega)
  · by_cases hed : OnEdge n q
    · exact win_mono (stage2_on_edge hn H st hd0 hed) (by omega)
    · obtain ⟨q', hmv, hed', hfar⟩ := exists_any_edge_flee hn st (Or.inr hed)
      have hbud : ((11 * (halfS n : ℤ) + Kp n) / 3).toNat =
                  ((11 * (halfS n : ℤ) + Kp n - 3) / 3).toNat + 1 := by omega
      rw [hbud]
      refine win_step (by omega) st hmv (by omega) (by omega) (fun v bm st' => ?_)
      exact stage2_on_edge hn H st' hd0 hed'

/-! ### Part 2: Stage 1 (Center-First March, 0/1/2 Rook Rescues) -/

/-- Stage 1 after the 2nd rook rescue: OnEdge, dc(b) ≥ dc(w) + 2, cheb(q,b) ≥ dc(w) + 3.
    Zero further rook rescues in Stage 1; wins in ((11s + 3*dc(w) + Kp - 6)/3).toNat! -/
theorem stage1_after_r2 {n : ℕ} (hn : 25 ≤ n) (H : InnerOracle n)
    (d : ℕ) :
    ∀ (w q b : Pt),
      (dc n w).toNat = d →
      Start n w q b → OnEdge n q →
      dc n w + 2 ≤ dc n b →
      dc n w + 3 ≤ cheb q b →
      Win n (((11 * (halfS n : ℤ) + 3 * dc n w + Kp n - 6) / 3).toNat) w q b := by
  induction d with
  | zero =>
    intro w q b hd st hed hdb _
    have hd0 : dc n w = 0 := by have := dc_nonneg n w; omega
    have h := stage2_on_edge_m6 hn H st hd0 hed (fun _ => by omega)
    exact win_mono h (by omega)
  | succ d ih =>
    intro w q b hd st hed hdb hfar
    have hs12 : 12 ≤ (halfS n : ℤ) := by unfold halfS; omega
    have hkp : 2 ≤ (Kp n : ℤ) := by unfold Kp; split_ifs <;> omega
    have hdw_pos : 0 < dc n w := by have := dc_nonneg n w; omega
    by_cases h4 : cheb w b ≤ 4
    · exact H.bound_dcB3 w q b st h4 (by omega)
    · rcases exists_stage1_king_step hn st (by omega) hdw_pos with ⟨u, hmv, hdu, _⟩ | hdiag | ⟨hne, _, _⟩
      · have hub3 : 3 ≤ cheb u b := by
          rcases hmv with ⟨_, _, hka, _, _, _⟩ | ⟨rfl, _⟩
          · rw [kadj_iff_cheb] at hka; unfold cheb at hka h4 ⊢; simp only [abs] at hka h4 ⊢; omega
          · omega
        have hbud : ((11 * (halfS n : ℤ) + 3 * dc n w + Kp n - 6) / 3).toNat =
                    ((11 * (halfS n : ℤ) + 3 * dc n u + Kp n - 6) / 3).toNat + 1 := by omega
        rw [hbud]
        refine win_step (by omega) st hmv hub3 (by omega) (fun v bm st' => ?_)
        have hdv : dc n b - 1 ≤ dc n v := dc_bmove_ge bm
        have hqv : cheb q b - 1 ≤ cheb q v := cheb_bmove_ge bm q
        exact ih u q v (by omega) st' hed (by omega) (by omega)
      · exact False.elim (hdiag.1 hed)
      · exact False.elim (hne hed)

/-- Stage 1 with 1 rook rescue already used and GoodStage1Rook + dc(w) - cheb(q,b) ≤ s - 5. -/
theorem stage1_good {n : ℕ} (hn : 25 ≤ n) (H : InnerOracle n)
    (d : ℕ) :
    ∀ (w q b : Pt),
      (dc n w).toNat = d →
      Start n w q b → GoodStage1Rook n w q →
      dc n w - cheb q b ≤ (halfS n : ℤ) - 5 →
      Win n (((11 * (halfS n : ℤ) + 3 * dc n w + Kp n - 3) / 3).toNat) w q b := by
  induction d with
  | zero =>
    intro w q b hd st hg _
    have hd0 : dc n w = 0 := by have := dc_nonneg n w; omega
    have h := stage2_on_edge hn H st hd0 hg.1
    exact win_mono h (by omega)
  | succ d ih =>
    intro w q b hd st hg hinv
    have hs12 : 12 ≤ (halfS n : ℤ) := by unfold halfS; omega
    have hkp : 2 ≤ (Kp n : ℤ) := by unfold Kp; split_ifs <;> omega
    have hdw_pos : 0 < dc n w := by have := dc_nonneg n w; omega
    by_cases h4 : cheb w b ≤ 4
    · exact H.bound_good w q b st h4 (Or.inl hg)
    · by_cases hadj : cheb q b = 1
      · -- 2nd rook rescue in Stage 1! Since dc(w) - 1 ≤ s - 5 => dc(w) ≤ s - 4!
        have hdb_ge := dc_b_ge_of_onEdge_adj (by omega) st hg.1 hadj
        obtain ⟨q', hmv, hed', hfar⟩ := exists_edge_far_flee hn st hg.1 hadj
        have hbud : ((11 * (halfS n : ℤ) + 3 * dc n w + Kp n - 3) / 3).toNat =
                    ((11 * (halfS n : ℤ) + 3 * dc n w + Kp n - 6) / 3).toNat + 1 := by omega
        rw [hbud]
        refine win_step (by omega) st hmv (by omega) (by omega) (fun v bm st' => ?_)
        have hdv : dc n b - 1 ≤ dc n v := dc_bmove_ge bm
        have hqv : cheb q' b - 1 ≤ cheb q' v := cheb_bmove_ge bm q'
        exact stage1_after_r2 hn H (d + 1) w q' v hd st' hed' (by omega) (by omega)
      · have hqb2 := cheb_ge_two_of_ne_one st hadj
        rcases exists_stage1_king_step hn st (by omega) hdw_pos with ⟨u, hmv, hdu, hpres⟩ | hdiag | ⟨hne, _, _⟩
        · have hub3 : 3 ≤ cheb u b := by
            rcases hmv with ⟨_, _, hka, _, _, _⟩ | ⟨rfl, _⟩
            · rw [kadj_iff_cheb] at hka; unfold cheb at hka h4 ⊢; simp only [abs] at hka h4 ⊢; omega
            · omega
          have hbud : ((11 * (halfS n : ℤ) + 3 * dc n w + Kp n - 3) / 3).toNat =
                      ((11 * (halfS n : ℤ) + 3 * dc n u + Kp n - 3) / 3).toNat + 1 := by omega
          rw [hbud]
          refine win_step (by omega) st hmv hub3 hqb2 (fun v bm st' => ?_)
          rcases hpres hg with hg' | hdu0
          · have hqv : cheb q b - 1 ≤ cheb q v := cheb_bmove_ge bm q
            exact ih u q v (by omega) st' hg' (by omega)
          · have h := stage2_on_edge hn H st' hdu0 hg.1
            exact win_mono h (by omega)
        · exact False.elim (hdiag.1 hg.1)
        · exact False.elim (hne hg.1)

/-- Main Stage 1 theorem (0 rook rescues used so far):
    Wins in ((11s + 3*dc(w) + Kp)/3).toNat moves from ANY legal position! -/
theorem stage1_win {n : ℕ} (hn : 25 ≤ n) (H : InnerOracle n)
    (d : ℕ) :
    ∀ (w q b : Pt),
      (dc n w).toNat = d →
      Start n w q b →
      Win n (((11 * (halfS n : ℤ) + 3 * dc n w + Kp n) / 3).toNat) w q b := by
  induction d with
  | zero =>
    intro w q b hd st
    have hd0 : dc n w = 0 := by have := dc_nonneg n w; omega
    have h := stage2_general hn H st hd0
    exact win_mono h (by omega)
  | succ d ih =>
    intro w q b hd st
    have hs12 : 12 ≤ (halfS n : ℤ) := by unfold halfS; omega
    have hkp : 2 ≤ (Kp n : ℤ) := by unfold Kp; split_ifs <;> omega
    have hdw_pos : 0 < dc n w := by have := dc_nonneg n w; omega
    have hdw_le : dc n w ≤ halfS n := dc_le_halfS (by omega) st.1
    by_cases h4 : cheb w b ≤ 4
    · exact H.bound_all w q b st h4
    · by_cases hadj : cheb q b = 1
      · -- 1st rook rescue in Stage 1!
        obtain ⟨q', hmv, hed', hfar6, hres⟩ := exists_stage1_flee hn st (by omega) hdw_pos (Or.inl hadj)
        have hbud : ((11 * (halfS n : ℤ) + 3 * dc n w + Kp n) / 3).toNat =
                    ((11 * (halfS n : ℤ) + 3 * dc n w + Kp n - 3) / 3).toNat + 1 := by omega
        rw [hbud]
        refine win_step (by omega) st hmv (by omega) (by omega) (fun v bm st' => ?_)
        rcases hres with hg' | ⟨hdb5, hfars⟩
        · have hqv : cheb q' b - 1 ≤ cheb q' v := cheb_bmove_ge bm q'
          exact stage1_good hn H (d + 1) w q' v hd st' hg' (by omega)
        · have hdv : dc n b - 1 ≤ dc n v := dc_bmove_ge bm
          have hqv : cheb q' b - 1 ≤ cheb q' v := cheb_bmove_ge bm q'
          have hdb_le : dc n b ≤ halfS n := dc_le_halfS (by omega) st.2.2.1
          have h := stage1_after_r2 hn H (d + 1) w q' v hd st' hed' (by omega) (by omega)
          exact win_mono h (by omega)
      · have hqb2 := cheb_ge_two_of_ne_one st hadj
        rcases exists_stage1_king_step hn st (by omega) hdw_pos with ⟨u, hmv, hdu, _⟩ | hdiag | ⟨hne, hdw1, hdb3⟩
        · have hub3 : 3 ≤ cheb u b := by
            rcases hmv with ⟨_, _, hka, _, _, _⟩ | ⟨rfl, _⟩
            · rw [kadj_iff_cheb] at hka; unfold cheb at hka h4 ⊢; simp only [abs] at hka h4 ⊢; omega
            · omega
          have hbud : ((11 * (halfS n : ℤ) + 3 * dc n w + Kp n) / 3).toNat =
                      ((11 * (halfS n : ℤ) + 3 * dc n u + Kp n) / 3).toNat + 1 := by omega
          rw [hbud]
          refine win_step (by omega) st hmv hub3 hqb2 (fun v bm st' => ?_)
          exact ih u q v (by omega) st'
        · -- Blocked diagonally by interior rook: call exists_stage1_flee!
          obtain ⟨q', hmv, hed', hfar6, hres⟩ := exists_stage1_flee hn st (by omega) hdw_pos (Or.inr hdiag)
          have hbud : ((11 * (halfS n : ℤ) + 3 * dc n w + Kp n) / 3).toNat =
                      ((11 * (halfS n : ℤ) + 3 * dc n w + Kp n - 3) / 3).toNat + 1 := by omega
          rw [hbud]
          refine win_step (by omega) st hmv (by omega) (by omega) (fun v bm st' => ?_)
          rcases hres with hg' | ⟨hdb5, hfars⟩
          · have hqv : cheb q' b - 1 ≤ cheb q' v := cheb_bmove_ge bm q'
            exact stage1_good hn H (d + 1) w q' v hd st' hg' (by omega)
          · have hdv : dc n b - 1 ≤ dc n v := dc_bmove_ge bm
            have hqv : cheb q' b - 1 ≤ cheb q' v := cheb_bmove_ge bm q'
            have hdb_le : dc n b ≤ halfS n := dc_le_halfS (by omega) st.2.2.1
            have h := stage1_after_r2 hn H (d + 1) w q' v hd st' hed' (by omega) (by omega)
            exact win_mono h (by omega)
        · -- Blocked at dc(w) = 1 by interior rook with 3 ≤ dc(b): flee to far edge!
          obtain ⟨q', hmv, hed', hfars⟩ := exists_any_edge_flee hn st (Or.inr hne)
          have hbud : ((11 * (halfS n : ℤ) + 3 * dc n w + Kp n) / 3).toNat =
                      ((11 * (halfS n : ℤ) + Kp n) / 3).toNat + 1 := by omega
          rw [hbud]
          refine win_step (by omega) st hmv (by omega) (by omega) (fun v bm st' => ?_)
          have hdv : 2 ≤ dc n v := by have := dc_bmove_ge bm; omega
          have hqv : (halfS n : ℤ) - 1 ≤ cheb q' v := by have := cheb_bmove_ge bm q'; omega
          by_cases h4' : cheb w v ≤ 4
          · have h := H.bound_good w q' v st' h4' (Or.inr ⟨hed', Or.inr hdv⟩)
            exact win_mono h (by omega)
          · -- Now OnEdge n q' and dc(w) = 1, so w steps straight to dc(u) = 0!
            rcases exists_stage1_king_step hn st' (by omega) (by omega) with ⟨u, hmv2, hdu2, _⟩ | hdiag2 | ⟨hne2, _, _⟩
            · have hub3 : 3 ≤ cheb u v := by
                rcases hmv2 with ⟨_, _, hka, _, _, _⟩ | ⟨rfl, _⟩
                · rw [kadj_iff_cheb] at hka; unfold cheb at hka h4' ⊢; simp only [abs] at hka h4' ⊢; omega
                · omega
              have hbud2 : ((11 * (halfS n : ℤ) + Kp n) / 3).toNat =
                           ((11 * (halfS n : ℤ) + Kp n - 3) / 3).toNat + 1 := by omega
              rw [hbud2]
              refine win_step (by omega) st' hmv2 hub3 (by omega) (fun v2 bm2 st2 => ?_)
              exact stage2_on_edge hn H st2 (by omega) hed'
            · exact False.elim (hdiag2.1 hed')
            · exact False.elim (hne2 hed')

/-! ### Part 3: Main Outer-Reduction Theorem (All n ≥ 25) -/

/-- MAIN THEOREM (Outer Reduction for A225552 H2, all n ≥ 25):
    Given any InnerOracle n (for cheb w b ≤ 4), EVERY legal starting position on an n × n
    board (n ≥ 25) is a forced White win within T(n) = 2n - 3 + ⌊(n+1)/2⌋ - ⌊n/6⌋ moves. -/
theorem H2_of_innerOracle (n : ℕ) (hn : 25 ≤ n) (H : InnerOracle n)
    (w q b : Pt) (st : Start n w q b) :
    Win n (T n) w q b := by
  have hT := T_eq_floor n (by omega)
  have hdw := dc_le_halfS (by omega) st.1
  have hdw0 := dc_nonneg n w
  have hwin := stage1_win hn H (dc n w).toNat w q b rfl st
  refine win_mono hwin ?_
  rw [hT]; omega

end H2Proof
