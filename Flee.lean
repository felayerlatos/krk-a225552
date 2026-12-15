import Symmetry

namespace H2Proof

open OMA.S_oeis_a225552

/-- Rook lies on one of the four board edges. -/
def OnEdge (n : ℕ) (q : Pt) : Prop :=
  q.1 = 0 ∨ q.1 = (n : ℤ) - 1 ∨ q.2 = 0 ∨ q.2 = (n : ℤ) - 1

/-- Rook is on an edge and on the far opposite side of W relative to the center box [s, s+p]^2. -/
def GoodStage1Rook (n : ℕ) (w q : Pt) : Prop :=
  OnEdge n q ∧
  ((w.1 > (halfS n : ℤ) + parP n ∧ q.1 ≤ 6) ∨
   (w.1 < (halfS n : ℤ)          ∧ q.1 ≥ (n : ℤ) - 7) ∨
   (w.2 > (halfS n : ℤ) + parP n ∧ q.2 ≤ 6) ∨
   (w.2 < (halfS n : ℤ)          ∧ q.2 ≥ (n : ℤ) - 7))

/-- Interior of the board: [1, n-2]^2. -/
def InInterior (n : ℕ) (w : Pt) : Prop :=
  1 ≤ w.1 ∧ w.1 ≤ (n : ℤ) - 2 ∧ 1 ≤ w.2 ∧ w.2 ≤ (n : ℤ) - 2

theorem onEdge_flipX {n : ℕ} {q : Pt} : OnEdge n (flipX n q) ↔ OnEdge n q := by
  unfold OnEdge flipX; omega

theorem onEdge_flipY {n : ℕ} {q : Pt} : OnEdge n (flipY n q) ↔ OnEdge n q := by
  unfold OnEdge flipY; omega

theorem onEdge_swapXY {n : ℕ} {q : Pt} : OnEdge n (swapXY q) ↔ OnEdge n q := by
  unfold OnEdge swapXY; tauto

theorem goodStage1_flipX {n : ℕ} (hn : 1 ≤ n) {w q : Pt} :
    GoodStage1Rook n (flipX n w) (flipX n q) ↔ GoodStage1Rook n w q := by
  unfold GoodStage1Rook
  rw [onEdge_flipX]
  unfold flipX halfS parP
  constructor <;> rintro ⟨he, h⟩ <;> refine ⟨he, ?_⟩ <;>
    (rcases h with h | h | h | h <;> [right; left; right; right]) <;>
    (try (left; omega)) <;> (try (right; left; omega)) <;> (try (right; right; omega)) <;> omega

theorem goodStage1_swapXY {n : ℕ} {w q : Pt} :
    GoodStage1Rook n (swapXY w) (swapXY q) ↔ GoodStage1Rook n w q := by
  unfold GoodStage1Rook
  rw [onEdge_swapXY]
  unfold swapXY
  tauto

theorem onBoard_of_inInterior {n : ℕ} {w : Pt} (_hn : 3 ≤ n) (hw : InInterior n w) :
    OnBoard n w := by
  rcases hw with ⟨h1, h2, h3, h4⟩; unfold OnBoard; omega

theorem cheb_ge_of_kadj {w u b : Pt} (hwb : 5 ≤ cheb w b) (hka : KAdj w u) : 2 ≤ cheb u b := by
  rw [kadj_iff_cheb] at hka
  unfold cheb at hka hwb ⊢; simp only [abs] at hka hwb ⊢; omega

theorem ne_of_inInterior_onEdge {n : ℕ} {w q : Pt} (hw : InInterior n w) (hq : OnEdge n q) :
    w ≠ q := by
  intro heq; subst heq
  rcases hw with ⟨h1, h2, h3, h4⟩
  rcases hq with h | h | h | h <;> omega

/-- Build a legal horizontal rook move from q to (qx, q.2). -/
theorem wmove_rook_horiz {n : ℕ} {w q b : Pt} (st : Start n w q b) (qx : ℤ)
    (hlo : 0 ≤ qx) (hhi : qx < n) (hne : qx ≠ q.1)
    (hnw : w.2 ≠ q.2 ∨ (w.1 ≠ qx ∧ ¬ between q.1 w.1 qx))
    (hnb : b.2 ≠ q.2 ∨ (b.1 ≠ qx ∧ ¬ between q.1 b.1 qx)) :
    WMove n w q b w (qx, q.2) := by
  right
  have hqo := st.2.1
  refine ⟨rfl, ⟨hlo, hhi, hqo.2.2.1, hqo.2.2.2⟩, ?_, ?_, ?_⟩
  · intro heq
    have h1 : qx = w.1 := by simpa using congrArg Prod.fst heq
    have h2 : q.2 = w.2 := by simpa using congrArg Prod.snd heq
    rcases hnw with h | ⟨h, _⟩ <;> omega
  · intro heq
    have h1 : qx = b.1 := by simpa using congrArg Prod.fst heq
    have h2 : q.2 = b.2 := by simpa using congrArg Prod.snd heq
    rcases hnb with h | ⟨h, _⟩ <;> omega
  · unfold Reach; rw [slide_iff]; right
    refine ⟨rfl, fun h => hne h.symm, ?_⟩
    intro x hx hblk
    rcases hblk with hxw | hxb
    · have h1 : x = w.1 := by simpa using congrArg Prod.fst hxw
      have h2 : q.2 = w.2 := by simpa using congrArg Prod.snd hxw
      rcases hnw with h | ⟨_, h⟩
      · exact h h2.symm
      · exact h (h1 ▸ hx)
    · have h1 : x = b.1 := by simpa using congrArg Prod.fst hxb
      have h2 : q.2 = b.2 := by simpa using congrArg Prod.snd hxb
      rcases hnb with h | ⟨_, h⟩
      · exact h h2.symm
      · exact h (h1 ▸ hx)

/-- Build a legal vertical rook move from q to (q.1, qy). -/
theorem wmove_rook_vert {n : ℕ} {w q b : Pt} (st : Start n w q b) (qy : ℤ)
    (hlo : 0 ≤ qy) (hhi : qy < n) (hne : qy ≠ q.2)
    (hnw : w.1 ≠ q.1 ∨ (w.2 ≠ qy ∧ ¬ between q.2 w.2 qy))
    (hnb : b.1 ≠ q.1 ∨ (b.2 ≠ qy ∧ ¬ between q.2 b.2 qy)) :
    WMove n w q b w (q.1, qy) := by
  right
  have hqo := st.2.1
  refine ⟨rfl, ⟨hqo.1, hqo.2.1, hlo, hhi⟩, ?_, ?_, ?_⟩
  · intro heq
    have h1 : q.1 = w.1 := by simpa using congrArg Prod.fst heq
    have h2 : qy = w.2 := by simpa using congrArg Prod.snd heq
    rcases hnw with h | ⟨h, _⟩ <;> omega
  · intro heq
    have h1 : q.1 = b.1 := by simpa using congrArg Prod.fst heq
    have h2 : qy = b.2 := by simpa using congrArg Prod.snd heq
    rcases hnb with h | ⟨h, _⟩ <;> omega
  · unfold Reach; rw [slide_iff]; left
    refine ⟨rfl, fun h => hne h.symm, ?_⟩
    intro y hy hblk
    rcases hblk with hyw | hyb
    · have h1 : q.1 = w.1 := by simpa using congrArg Prod.fst hyw
      have h2 : y = w.2 := by simpa using congrArg Prod.snd hyw
      rcases hnw with h | ⟨_, h⟩
      · exact h h1.symm
      · exact h (h2 ▸ hy)
    · have h1 : q.1 = b.1 := by simpa using congrArg Prod.fst hyb
      have h2 : y = b.2 := by simpa using congrArg Prod.snd hyb
      rcases hnb with h | ⟨_, h⟩
      · exact h h1.symm
      · exact h (h2 ▸ hy)

/-- If Start holds and cheb q b = 1, then q is diagonally adjacent to b. -/
theorem diag_of_start_adj {n : ℕ} {w q b : Pt} (st : Start n w q b) (hadj : cheb q b = 1) :
    |q.1 - b.1| = 1 ∧ |q.2 - b.2| = 1 := by
  have hna : ¬ Attacked w q b := st.2.2.2.2.2.2.2
  have hqne : q ≠ b := st.2.2.2.2.1
  unfold cheb at hadj; simp only [abs] at hadj ⊢
  constructor
  · by_contra h
    have hqx : q.1 = b.1 := by omega
    apply hna; unfold Attacked Reach; rw [slide_iff]
    left; refine ⟨hqx, by omega, ?_⟩
    intro y hy; unfold between at hy; omega
  · by_contra h
    have hqy : q.2 = b.2 := by omega
    apply hna; unfold Attacked Reach; rw [slide_iff]
    right; refine ⟨hqy, by omega, ?_⟩
    intro x hx; unfold between at hx; omega

/-- If Start holds, then at least one of {col q.1, row q.2} is free of BOTH w and b. -/
theorem free_line_of_start {n : ℕ} {w q b : Pt} (st : Start n w q b) :
    (w.1 ≠ q.1 ∧ b.1 ≠ q.1) ∨ (w.2 ≠ q.2 ∧ b.2 ≠ q.2) := by
  have hwq : w ≠ q := st.2.2.2.1
  have hqb : q ≠ b := st.2.2.2.2.1
  have hna : ¬ Attacked w q b := st.2.2.2.2.2.2.2
  by_cases h1 : w.1 = q.1
  · right
    have hw2 : w.2 ≠ q.2 := fun h => hwq (Prod.ext h1 h)
    refine ⟨hw2, ?_⟩
    intro hb2; apply hna; unfold Attacked Reach; rw [slide_iff]
    right; refine ⟨hb2.symm, fun h => hqb (Prod.ext h hb2.symm), ?_⟩
    intro x _ hxw; exact hw2 (congrArg Prod.snd hxw).symm
  · by_cases h2 : b.1 = q.1
    · exfalso; apply hna; unfold Attacked Reach; rw [slide_iff]
      left; refine ⟨h2.symm, fun h => hqb (Prod.ext h2.symm h), ?_⟩
      intro y _ hyw; exact h1 (congrArg Prod.fst hyw).symm
    · exact Or.inl ⟨h1, h2⟩

/-- If Start holds, OnEdge n q, and cheb q b = 1, then dc n b ≥ s - 1. -/
theorem dc_b_ge_of_onEdge_adj {n : ℕ} {w q b : Pt} (hn : 4 ≤ n) (st : Start n w q b)
    (he : OnEdge n q) (hadj : cheb q b = 1) :
    (halfS n : ℤ) - 1 ≤ dc n b := by
  obtain ⟨hx, hy⟩ := diag_of_start_adj st hadj
  have hbo := st.2.2.1
  unfold dc dist1 halfS parP at *
  simp only [abs] at hx hy
  rcases he with h | h | h | h <;> split_ifs <;> omega

/-- LEMMA 1 (Edge-to-Far-Edge Flee):
    Whenever OnEdge n q and cheb q b = 1, White has a legal rook slide to OnEdge n q'
    with distance cheb q' b ≥ halfS n (≥ 12 for n ≥ 25). -/
theorem exists_edge_far_flee {n : ℕ} {w q b : Pt} (hn : 25 ≤ n) (st : Start n w q b)
    (he : OnEdge n q) (hadj : cheb q b = 1) :
    ∃ q', WMove n w q b w q' ∧ OnEdge n q' ∧ (halfS n : ℤ) ≤ cheb q' b := by
  obtain ⟨hx, hy⟩ := diag_of_start_adj st hadj
  have hwo := st.1; have hqo := st.2.1; have hbo := st.2.2.1
  unfold OnBoard at hwo hqo hbo
  have hs12 : 12 ≤ (halfS n : ℤ) ∧ (halfS n : ℤ) ≤ (n : ℤ) - 13 := by unfold halfS; omega
  have hwq : w ≠ q := st.2.2.2.1
  simp only [abs] at hx hy
  rcases he with hq0 | hqn | hq0 | hqn
  · by_cases hw2 : w.2 ≠ q.2
    · refine ⟨((n : ℤ) - 1, q.2), wmove_rook_horiz st ((n : ℤ) - 1) (by omega) (by omega) (by omega)
        (Or.inl hw2) (Or.inl (by omega)), Or.inr (Or.inl rfl), ?_⟩
      unfold cheb halfS; simp only [abs]; omega
    · push Not at hw2
      have hw1 : w.1 ≠ 0 := fun h => hwq (Prod.ext (by omega) hw2)
      by_cases hb2 : b.2 ≤ (halfS n : ℤ)
      · refine ⟨(0, (n : ℤ) - 1), ?_, Or.inl rfl, ?_⟩
        · have hm := wmove_rook_vert st ((n : ℤ) - 1) (by omega) (by omega) (by omega)
            (Or.inl (by omega)) (Or.inl (by omega))
          rwa [hq0] at hm
        · unfold cheb halfS at hb2 ⊢; simp only [abs]; omega
      · refine ⟨(0, 0), ?_, Or.inl rfl, ?_⟩
        · have hm := wmove_rook_vert st 0 (by omega) (by omega) (by omega)
            (Or.inl (by omega)) (Or.inl (by omega))
          rwa [hq0] at hm
        · unfold cheb halfS at hb2 ⊢; simp only [abs]; omega
  · by_cases hw2 : w.2 ≠ q.2
    · refine ⟨(0, q.2), wmove_rook_horiz st 0 (by omega) (by omega) (by omega)
        (Or.inl hw2) (Or.inl (by omega)), Or.inl rfl, ?_⟩
      unfold cheb halfS; simp only [abs]; omega
    · push Not at hw2
      have hw1 : w.1 ≠ (n : ℤ) - 1 := fun h => hwq (Prod.ext (by omega) hw2)
      by_cases hb2 : b.2 ≤ (halfS n : ℤ)
      · refine ⟨((n : ℤ) - 1, (n : ℤ) - 1), ?_, Or.inr (Or.inl rfl), ?_⟩
        · have hm := wmove_rook_vert st ((n : ℤ) - 1) (by omega) (by omega) (by omega)
            (Or.inl (by omega)) (Or.inl (by omega))
          rwa [hqn] at hm
        · unfold cheb halfS at hb2 ⊢; simp only [abs]; omega
      · refine ⟨((n : ℤ) - 1, 0), ?_, Or.inr (Or.inl rfl), ?_⟩
        · have hm := wmove_rook_vert st 0 (by omega) (by omega) (by omega)
            (Or.inl (by omega)) (Or.inl (by omega))
          rwa [hqn] at hm
        · unfold cheb halfS at hb2 ⊢; simp only [abs]; omega
  · by_cases hw1 : w.1 ≠ q.1
    · refine ⟨(q.1, (n : ℤ) - 1), wmove_rook_vert st ((n : ℤ) - 1) (by omega) (by omega) (by omega)
        (Or.inl hw1) (Or.inl (by omega)), Or.inr (Or.inr (Or.inr rfl)), ?_⟩
      unfold cheb halfS; simp only [abs]; omega
    · push Not at hw1
      have hw2 : w.2 ≠ 0 := fun h => hwq (Prod.ext hw1 (by omega))
      by_cases hb1 : b.1 ≤ (halfS n : ℤ)
      · refine ⟨((n : ℤ) - 1, 0), ?_, Or.inr (Or.inr (Or.inl rfl)), ?_⟩
        · have hm := wmove_rook_horiz st ((n : ℤ) - 1) (by omega) (by omega) (by omega)
            (Or.inl (by omega)) (Or.inl (by omega))
          rwa [hq0] at hm
        · unfold cheb halfS at hb1 ⊢; simp only [abs]; omega
      · refine ⟨(0, 0), ?_, Or.inr (Or.inr (Or.inl rfl)), ?_⟩
        · have hm := wmove_rook_horiz st 0 (by omega) (by omega) (by omega)
            (Or.inl (by omega)) (Or.inl (by omega))
          rwa [hq0] at hm
        · unfold cheb halfS at hb1 ⊢; simp only [abs]; omega
  · by_cases hw1 : w.1 ≠ q.1
    · refine ⟨(q.1, 0), wmove_rook_vert st 0 (by omega) (by omega) (by omega)
        (Or.inl hw1) (Or.inl (by omega)), Or.inr (Or.inr (Or.inl rfl)), ?_⟩
      unfold cheb halfS; simp only [abs]; omega
    · push Not at hw1
      have hw2 : w.2 ≠ (n : ℤ) - 1 := fun h => hwq (Prod.ext hw1 (by omega))
      by_cases hb1 : b.1 ≤ (halfS n : ℤ)
      · refine ⟨((n : ℤ) - 1, (n : ℤ) - 1), ?_, Or.inr (Or.inr (Or.inr rfl)), ?_⟩
        · have hm := wmove_rook_horiz st ((n : ℤ) - 1) (by omega) (by omega) (by omega)
            (Or.inl (by omega)) (Or.inl (by omega))
          rwa [hqn] at hm
        · unfold cheb halfS at hb1 ⊢; simp only [abs]; omega
      · refine ⟨(0, (n : ℤ) - 1), ?_, Or.inr (Or.inr (Or.inr rfl)), ?_⟩
        · have hm := wmove_rook_horiz st 0 (by omega) (by omega) (by omega)
            (Or.inl (by omega)) (Or.inl (by omega))
          rwa [hqn] at hm
        · unfold cheb halfS at hb1 ⊢; simp only [abs]; omega

/-- LEMMA 2 (Any-Rook Far-Edge Flee):
    Whenever cheb q b = 1 OR ¬ OnEdge n q, White has a legal rook slide to OnEdge n q'
    with distance cheb q' b ≥ halfS n (≥ 12 for n ≥ 25). -/
theorem exists_any_edge_flee {n : ℕ} {w q b : Pt} (hn : 25 ≤ n) (st : Start n w q b)
    (hneed : cheb q b = 1 ∨ ¬ OnEdge n q) :
    ∃ q', WMove n w q b w q' ∧ OnEdge n q' ∧ (halfS n : ℤ) ≤ cheb q' b := by
  by_cases he : OnEdge n q
  · rcases hneed with hadj | hne
    · exact exists_edge_far_flee hn st he hadj
    · exact False.elim (hne he)
  · have hqo := st.2.1; have hbo := st.2.2.1
    have hq_in : 0 < q.1 ∧ q.1 < (n : ℤ) - 1 ∧ 0 < q.2 ∧ q.2 < (n : ℤ) - 1 := by
      unfold OnEdge at he; unfold OnBoard at hqo; omega
    rcases free_line_of_start st with ⟨hw1, hb1⟩ | ⟨hw2, hb2⟩
    · by_cases hb2 : b.2 ≤ (halfS n : ℤ)
      · refine ⟨(q.1, (n : ℤ) - 1), wmove_rook_vert st ((n : ℤ) - 1) (by omega) (by omega) (by omega)
          (Or.inl hw1) (Or.inl hb1), Or.inr (Or.inr (Or.inr rfl)), ?_⟩
        unfold cheb halfS at hb2 ⊢; simp only [abs]; omega
      · refine ⟨(q.1, 0), wmove_rook_vert st 0 (by omega) (by omega) (by omega)
          (Or.inl hw1) (Or.inl hb1), Or.inr (Or.inr (Or.inl rfl)), ?_⟩
        unfold cheb halfS at hb2 ⊢; simp only [abs]; omega
    · by_cases hb1 : b.1 ≤ (halfS n : ℤ)
      · refine ⟨((n : ℤ) - 1, q.2), wmove_rook_horiz st ((n : ℤ) - 1) (by omega) (by omega) (by omega)
          (Or.inl hw2) (Or.inl hb2), Or.inr (Or.inl rfl), ?_⟩
        unfold cheb halfS at hb1 ⊢; simp only [abs]; omega
      · refine ⟨(0, q.2), wmove_rook_horiz st 0 (by omega) (by omega) (by omega)
          (Or.inl hw2) (Or.inl hb2), Or.inl rfl, ?_⟩
        unfold cheb halfS at hb1 ⊢; simp only [abs]; omega

/-- Predicate capturing that q sits on the unique diagonal square blocking w's Stage-1 march. -/
def DiagBlocking (n : ℕ) (w q : Pt) : Prop :=
  ¬ OnEdge n q ∧ w.1 ≠ q.1 ∧ w.2 ≠ q.2 ∧ cheb w q = 1 ∧
  dist1 w.1 (halfS n) (halfS n + parP n) = dist1 w.2 (halfS n) (halfS n + parP n) ∧
  dc n q = dc n w - 1

theorem diagBlocking_flipX {n : ℕ} (hn : 1 ≤ n) {w q : Pt} :
    DiagBlocking n (flipX n w) (flipX n q) ↔ DiagBlocking n w q := by
  unfold DiagBlocking
  rw [onEdge_flipX, cheb_flipX, dc_flipX n hn, dc_flipX n hn]
  unfold flipX dist1 halfS parP
  constructor <;> rintro ⟨h1, h2, h3, h4, h5, h6⟩ <;>
    refine ⟨h1, by omega, h3, h4, ?_, h6⟩ <;> split_ifs at h5 ⊢ <;> omega

theorem diagBlocking_swapXY {n : ℕ} {w q : Pt} :
    DiagBlocking n (swapXY w) (swapXY q) ↔ DiagBlocking n w q := by
  unfold DiagBlocking
  rw [onEdge_swapXY, cheb_swapXY, dc_swapXY, dc_swapXY]
  unfold swapXY
  constructor <;> rintro ⟨h1, h2, h3, h4, h5, h6⟩ <;>
    exact ⟨h1, h3, h2, h4, h5.symm, h6⟩

/-- Helper for Stage 1 flee when w.1 > s + p. -/
private theorem stage1_flee_right {n : ℕ} {w q b : Pt} (hn : 25 ≤ n) (st : Start n w q b)
    (hwb : 5 ≤ cheb w b) (hw1 : w.1 > (halfS n : ℤ) + parP n)
    (hneed : cheb q b = 1 ∨ DiagBlocking n w q) :
    ∃ q', WMove n w q b w q' ∧ OnEdge n q' ∧ 6 ≤ cheb q' b ∧
      (GoodStage1Rook n w q' ∨ (dc n w + 5 ≤ dc n b ∧ (halfS n : ℤ) ≤ cheb q' b)) := by
  have hwo := st.1; have hqo := st.2.1; have hbo := st.2.2.1
  unfold OnBoard at hwo hqo hbo
  have hwq : w ≠ q := st.2.2.2.1; have hqb : q ≠ b := st.2.2.2.2.1
  have hna : ¬ Attacked w q b := st.2.2.2.2.2.2.2
  have hs12 : 12 ≤ (halfS n : ℤ) := by unfold halfS; omega
  have hpar : (parP n : ℤ) = 0 ∨ (parP n : ℤ) = 1 := by unfold parP; omega
  have hsp : 2 * (halfS n : ℤ) + parP n = (n : ℤ) - 1 := by unfold halfS parP; omega
  by_cases hq_le6 : q.1 ≤ 6
  · have hw1ne : w.1 ≠ q.1 := by omega
    have hb1ne : b.1 ≠ q.1 := by
      intro hb1; apply hna; unfold Attacked Reach; rw [slide_iff]
      left; refine ⟨hb1.symm, fun h => hqb (Prod.ext hb1.symm h), ?_⟩
      intro y _ hyw; exact hw1ne (congrArg Prod.fst hyw).symm
    by_cases hb2le : b.2 ≤ (halfS n : ℤ)
    · by_cases hqtop : q.2 = (n : ℤ) - 1
      · exfalso; rcases hneed with hadj | hdb
        · unfold cheb at hadj; simp only [abs] at hadj; omega
        · exact hdb.1 (Or.inr (Or.inr (Or.inr hqtop)))
      · refine ⟨(q.1, (n : ℤ) - 1), wmove_rook_vert st ((n : ℤ) - 1) (by omega) (by omega) (by omega)
          (Or.inl hw1ne) (Or.inl hb1ne), Or.inr (Or.inr (Or.inr rfl)), ?_,
          Or.inl ⟨Or.inr (Or.inr (Or.inr rfl)), Or.inl ⟨hw1, hq_le6⟩⟩⟩
        unfold cheb; simp only [abs]; omega
    · by_cases hqbot : q.2 = 0
      · exfalso; rcases hneed with hadj | hdb
        · unfold cheb at hadj; simp only [abs] at hadj; omega
        · exact hdb.1 (Or.inr (Or.inr (Or.inl hqbot)))
      · refine ⟨(q.1, 0), wmove_rook_vert st 0 (by omega) (by omega) (by omega)
          (Or.inl hw1ne) (Or.inl hb1ne), Or.inr (Or.inr (Or.inl rfl)), ?_,
          Or.inl ⟨Or.inr (Or.inr (Or.inl rfl)), Or.inl ⟨hw1, hq_le6⟩⟩⟩
        unfold cheb; simp only [abs]; omega
  · have hb2ne : b.2 ≠ q.2 := by
      rcases hneed with hadj | hdb
      · have := (diag_of_start_adj st hadj).2; simp only [abs] at this; omega
      · intro hb2; apply hna; unfold Attacked Reach; rw [slide_iff]
        right; refine ⟨hb2.symm, fun h => hqb (Prod.ext h hb2.symm), ?_⟩
        intro x _ hxw; exact hdb.2.2.1 (congrArg Prod.snd hxw).symm
    by_cases hleft : (w.2 ≠ q.2 ∨ (w.1 ≠ 0 ∧ ¬ between q.1 w.1 0)) ∧ 6 ≤ cheb (0, q.2) b
    · refine ⟨(0, q.2), wmove_rook_horiz st 0 (by omega) (by omega) (by omega) hleft.1 (Or.inl hb2ne),
        Or.inl rfl, hleft.2, Or.inl ⟨Or.inl rfl, Or.inl ⟨hw1, by omega⟩⟩⟩
    · by_cases hwblk : w.2 = q.2 ∧ w.1 < q.1
      · have hadj : cheb q b = 1 := by
          rcases hneed with h | hdb
          · exact h
          · exact False.elim (hdb.2.2.1 hwblk.1)
        obtain ⟨hdx, hdy⟩ := diag_of_start_adj st hadj
        simp only [abs] at hdx hdy
        by_cases hwy_hi : w.2 > (halfS n : ℤ) + parP n
        · refine ⟨(q.1, 0), wmove_rook_vert st 0 (by omega) (by omega) (by omega)
            (Or.inl (by omega)) (Or.inl (by omega)), Or.inr (Or.inr (Or.inl rfl)),
            by unfold cheb; simp only [abs]; omega,
            Or.inl ⟨Or.inr (Or.inr (Or.inl rfl)), Or.inr (Or.inr (Or.inl ⟨hwy_hi, by omega⟩))⟩⟩
        · by_cases hwy_lo : w.2 < (halfS n : ℤ)
          · refine ⟨(q.1, (n : ℤ) - 1), wmove_rook_vert st ((n : ℤ) - 1) (by omega) (by omega) (by omega)
              (Or.inl (by omega)) (Or.inl (by omega)), Or.inr (Or.inr (Or.inr rfl)),
              by unfold cheb; simp only [abs]; omega,
              Or.inl ⟨Or.inr (Or.inr (Or.inr rfl)), Or.inr (Or.inr (Or.inr ⟨hwy_lo, by omega⟩))⟩⟩
          · have hdw : dc n w = w.1 - ((halfS n : ℤ) + parP n) := by
              unfold dc dist1; split_ifs <;> omega
            have hb1ge : w.1 + 5 ≤ b.1 := by
              unfold cheb at hwb; simp only [abs] at hwb; omega
            have hdb : b.1 - ((halfS n : ℤ) + parP n) ≤ dc n b := by
              unfold dc dist1; split_ifs <;> omega
            have hdc : dc n w + 5 ≤ dc n b := by omega
            obtain ⟨q', hmv, hed, hfar⟩ := exists_any_edge_flee hn st (Or.inl hadj)
            exact ⟨q', hmv, hed, by omega, Or.inr ⟨hdc, hfar⟩⟩
      · -- w does NOT block (0, q.2), so cheb((0, q.2), b) < 6, hence DiagBlocking n w q holds!
        have hdb : DiagBlocking n w q := by
          rcases hneed with hadj | h
          · exfalso
            have hb1 : 6 ≤ b.1 := by
              obtain ⟨hdx, _⟩ := diag_of_start_adj st hadj; simp only [abs] at hdx; omega
            apply hleft; refine ⟨?_, by unfold cheb; simp only [abs]; omega⟩
            by_cases hw2 : w.2 ≠ q.2
            · exact Or.inl hw2
            · push Not at hw2; right; refine ⟨by omega, ?_⟩
              unfold between; omega
          · exact h
        have hb1ne : b.1 ≠ q.1 := by
          intro hb1; apply hna; unfold Attacked Reach; rw [slide_iff]
          left; refine ⟨hb1.symm, fun h => hqb (Prod.ext hb1.symm h), ?_⟩
          intro y _ hyw; exact hdb.2.1 (congrArg Prod.fst hyw).symm
        have hcheb_lt : cheb (0, q.2) b < 6 := by
          by_contra hge; exact hleft ⟨Or.inl hdb.2.2.1, by omega⟩
        unfold cheb at hcheb_lt; simp only [abs] at hcheb_lt
        have hwq1 : |w.1 - q.1| ≤ 1 ∧ |w.2 - q.2| ≤ 1 := by
          have := hdb.2.2.2.1; unfold cheb at this; simp only [abs] at this ⊢; omega
        simp only [abs] at hwq1
        have hdist_eq := hdb.2.2.2.2.1
        unfold dist1 at hdist_eq
        by_cases hwy_hi : w.2 > (halfS n : ℤ) + parP n
        · refine ⟨(q.1, 0), wmove_rook_vert st 0 (by omega) (by omega) (by omega)
            (Or.inl hdb.2.1) (Or.inl hb1ne), Or.inr (Or.inr (Or.inl rfl)),
            by unfold cheb; simp only [abs]; omega,
            Or.inl ⟨Or.inr (Or.inr (Or.inl rfl)), Or.inr (Or.inr (Or.inl ⟨hwy_hi, by omega⟩))⟩⟩
        · have hwy_lo : w.2 < (halfS n : ℤ) := by split_ifs at hdist_eq <;> omega
          refine ⟨(q.1, (n : ℤ) - 1), wmove_rook_vert st ((n : ℤ) - 1) (by omega) (by omega) (by omega)
            (Or.inl hdb.2.1) (Or.inl hb1ne), Or.inr (Or.inr (Or.inr rfl)),
            by unfold cheb; simp only [abs]; omega,
            Or.inl ⟨Or.inr (Or.inr (Or.inr rfl)), Or.inr (Or.inr (Or.inr ⟨hwy_lo, by omega⟩))⟩⟩

/-- LEMMA 3 (Full Stage-1 Rook Flee, all 4 directions by D4 symmetry): -/
theorem exists_stage1_flee {n : ℕ} {w q b : Pt} (hn : 25 ≤ n) (st : Start n w q b)
    (hwb : 5 ≤ cheb w b) (hdc : 0 < dc n w)
    (hneed : cheb q b = 1 ∨ DiagBlocking n w q) :
    ∃ q', WMove n w q b w q' ∧ OnEdge n q' ∧ 6 ≤ cheb q' b ∧
      (GoodStage1Rook n w q' ∨ (dc n w + 5 ≤ dc n b ∧ (halfS n : ℤ) ≤ cheb q' b)) := by
  have h1 : 1 ≤ n := by omega
  have hdir : w.1 > (halfS n : ℤ) + parP n ∨ w.1 < (halfS n : ℤ) ∨
              w.2 > (halfS n : ℤ) + parP n ∨ w.2 < (halfS n : ℤ) := by
    unfold dc dist1 at hdc; split_ifs at hdc <;> omega
  rcases hdir with h | h | h | h
  · exact stage1_flee_right hn st hwb h hneed
  · -- Flip X!
    have st' : Start n (flipX n w) (flipX n q) (flipX n b) := (start_flipX n w q b).mpr st
    have hwb' : 5 ≤ cheb (flipX n w) (flipX n b) := by rw [cheb_flipX]; exact hwb
    have hw1' : (flipX n w).1 > (halfS n : ℤ) + parP n := by unfold flipX halfS parP at *; omega
    have hneed' : cheb (flipX n q) (flipX n b) = 1 ∨ DiagBlocking n (flipX n w) (flipX n q) := by
      rw [cheb_flipX, diagBlocking_flipX h1]; exact hneed
    obtain ⟨q', hmv, hed, hfar, hgood⟩ := stage1_flee_right hn st' hwb' hw1' hneed'
    refine ⟨flipX n q', ?_, onEdge_flipX.mpr hed, ?_, ?_⟩
    · rw [← wmove_flipX]; simpa [flipX_invol] using hmv
    · rw [← cheb_flipX n]; simpa [flipX_invol] using hfar
    · rcases hgood with hg | ⟨hd, hf⟩
      · left; rw [← goodStage1_flipX h1]; simpa [flipX_invol] using hg
      · right; rw [dc_flipX n h1, dc_flipX n h1] at hd
        refine ⟨hd, ?_⟩; rw [← cheb_flipX n]; simpa [flipX_invol] using hf
  · -- Swap XY!
    have st' : Start n (swapXY w) (swapXY q) (swapXY b) := (start_swapXY n w q b).mpr st
    have hwb' : 5 ≤ cheb (swapXY w) (swapXY b) := by rw [cheb_swapXY]; exact hwb
    have hw1' : (swapXY w).1 > (halfS n : ℤ) + parP n := h
    have hneed' : cheb (swapXY q) (swapXY b) = 1 ∨ DiagBlocking n (swapXY w) (swapXY q) := by
      rw [cheb_swapXY, diagBlocking_swapXY]; exact hneed
    obtain ⟨q', hmv, hed, hfar, hgood⟩ := stage1_flee_right hn st' hwb' hw1' hneed'
    refine ⟨swapXY q', ?_, onEdge_swapXY.mpr hed, ?_, ?_⟩
    · rw [← wmove_swapXY]; simpa [swapXY_invol] using hmv
    · rw [← cheb_swapXY]; simpa [swapXY_invol] using hfar
    · rcases hgood with hg | ⟨hd, hf⟩
      · left; rw [← goodStage1_swapXY]; simpa [swapXY_invol] using hg
      · right; rw [dc_swapXY, dc_swapXY] at hd
        refine ⟨hd, ?_⟩; rw [← cheb_swapXY]; simpa [swapXY_invol] using hf
  · -- Swap XY then Flip X!
    have st1 : Start n (swapXY w) (swapXY q) (swapXY b) := (start_swapXY n w q b).mpr st
    have st2 : Start n (flipX n (swapXY w)) (flipX n (swapXY q)) (flipX n (swapXY b)) :=
      (start_flipX n _ _ _).mpr st1
    have hwb2 : 5 ≤ cheb (flipX n (swapXY w)) (flipX n (swapXY b)) := by
      rw [cheb_flipX, cheb_swapXY]; exact hwb
    have hw12 : (flipX n (swapXY w)).1 > (halfS n : ℤ) + parP n := by
      unfold flipX swapXY halfS parP at *; omega
    have hneed2 : cheb (flipX n (swapXY q)) (flipX n (swapXY b)) = 1 ∨
                  DiagBlocking n (flipX n (swapXY w)) (flipX n (swapXY q)) := by
      rw [cheb_flipX, cheb_swapXY, diagBlocking_flipX h1, diagBlocking_swapXY]; exact hneed
    obtain ⟨q', hmv, hed, hfar, hgood⟩ := stage1_flee_right hn st2 hwb2 hw12 hneed2
    refine ⟨swapXY (flipX n q'), ?_, onEdge_swapXY.mpr (onEdge_flipX.mpr hed), ?_, ?_⟩
    · rw [← wmove_swapXY, ← wmove_flipX]; simpa [swapXY_invol, flipX_invol] using hmv
    · rw [← cheb_swapXY, ← cheb_flipX n]; simpa [swapXY_invol, flipX_invol] using hfar
    · rcases hgood with hg | ⟨hd, hf⟩
      · left; rw [← goodStage1_swapXY, ← goodStage1_flipX h1]; simpa [swapXY_invol, flipX_invol] using hg
      · right; rw [dc_flipX n h1, dc_flipX n h1, dc_swapXY, dc_swapXY] at hd
        refine ⟨hd, ?_⟩; rw [← cheb_swapXY, ← cheb_flipX n]; simpa [swapXY_invol, flipX_invol] using hf

/-- Helper: step a coordinate 1 step toward [lo, hi]. -/
def stepTowardBox (x lo hi : ℤ) : ℤ :=
  if x < lo then x + 1 else if x > hi then x - 1 else x

theorem stepTowardBox_bounds {x lo hi n : ℤ} (hlo : 0 ≤ lo) (hle : lo ≤ hi) (hhi : hi < n)
    (hx0 : 0 ≤ x) (hxn : x < n) :
    0 ≤ stepTowardBox x lo hi ∧ stepTowardBox x lo hi < n := by
  unfold stepTowardBox; split_ifs <;> omega

theorem stepTowardBox_adj {x lo hi : ℤ} :
    |x - stepTowardBox x lo hi| ≤ 1 := by
  unfold stepTowardBox; simp only [abs]; split_ifs <;> omega

theorem stepTowardBox_ne {x lo hi : ℤ} (hpos : 0 < dist1 x lo hi) :
    stepTowardBox x lo hi ≠ x := by
  unfold stepTowardBox dist1 at *; split_ifs at * <;> omega

theorem dist1_stepTowardBox {x lo hi : ℤ} (hle : lo ≤ hi) :
    dist1 (stepTowardBox x lo hi) lo hi =
      if dist1 x lo hi = 0 then 0 else dist1 x lo hi - 1 := by
  unfold stepTowardBox dist1; split_ifs <;> omega

theorem stepTowardBox_interior {x lo hi n : ℤ} (hlo : 1 ≤ lo) (hle : lo ≤ hi) (hhi : hi ≤ n - 2)
    (hx0 : 0 ≤ x) (hxn : x < n) (hpos : 0 < dist1 x lo hi) :
    0 < stepTowardBox x lo hi ∧ stepTowardBox x lo hi < n - 1 := by
  unfold stepTowardBox dist1 at *; split_ifs at * <;> omega

/-- Helper for Stage 1 King step when dx > dy. -/
private theorem stage1_king_step_x {n : ℕ} {w q b : Pt} (hn : 25 ≤ n) (st : Start n w q b)
    (hwb : 5 ≤ cheb w b) (hgt : dist1 w.1 (halfS n) (halfS n + parP n) > dist1 w.2 (halfS n) (halfS n + parP n)) :
    (∃ u, WMove n w q b u q ∧ dc n u = dc n w - 1 ∧
      (GoodStage1Rook n w q → GoodStage1Rook n u q ∨ dc n u = 0)) ∨
    (¬ OnEdge n q ∧ dc n w = 1 ∧ 3 ≤ dc n b) := by
  let s : ℤ := halfS n
  let p : ℤ := parP n
  let tx : ℤ := stepTowardBox w.1 s (s + p)
  let ty : ℤ := stepTowardBox w.2 s (s + p)
  let dx := dist1 w.1 s (s + p)
  let dy := dist1 w.2 s (s + p)
  have hwo := st.1; have hbo := st.2.2.1
  unfold OnBoard at hwo hbo
  have hs12 : 12 ≤ s := by dsimp [s]; unfold halfS; omega
  have hpar : p = 0 ∨ p = 1 := by dsimp [p]; unfold parP; omega
  have hsp : 2 * s + p = (n : ℤ) - 1 := by dsimp [s, p]; unfold halfS parP; omega
  have hdx0 : 0 ≤ dx := by dsimp [dx]; unfold dist1; split_ifs <;> omega
  have hdy0 : 0 ≤ dy := by dsimp [dy]; unfold dist1; split_ifs <;> omega
  change dx > dy at hgt
  have hdx_pos : 0 < dx := by omega
  have htx_b := stepTowardBox_bounds (x := w.1) (lo := s) (hi := s + p) (n := n) (by omega) (by omega) (by omega) hwo.1 hwo.2.1
  have hty_b := stepTowardBox_bounds (x := w.2) (lo := s) (hi := s + p) (n := n) (by omega) (by omega) (by omega) hwo.2.2.1 hwo.2.2.2
  have htx_adj : |w.1 - tx| ≤ 1 := stepTowardBox_adj
  have hty_adj : |w.2 - ty| ≤ 1 := stepTowardBox_adj
  have htx_ne : tx ≠ w.1 := stepTowardBox_ne hdx_pos
  have htx_d : dist1 tx s (s + p) = dx - 1 := by
    have := dist1_stepTowardBox (x := w.1) (lo := s) (hi := s + p) (by omega)
    dsimp [tx, dx] at this ⊢; split_ifs at this <;> omega
  have hty_d : dist1 ty s (s + p) = if dy = 0 then 0 else dy - 1 :=
    dist1_stepTowardBox (x := w.2) (lo := s) (hi := s + p) (by omega)
  have hdcw : dc n w = dx := by unfold dc; change max dx dy = dx; omega
  have mk_kmove : ∀ u : Pt, OnBoard n u → KAdj w u → u ≠ q → dc n u = dc n w - 1 →
      (GoodStage1Rook n w q → GoodStage1Rook n u q ∨ dc n u = 0) →
      ∃ u', WMove n w q b u' q ∧ dc n u' = dc n w - 1 ∧
        (GoodStage1Rook n w q → GoodStage1Rook n u' q ∨ dc n u' = 0) := by
    intro u hu hka huq hdu hpres
    have hub : 2 ≤ cheb u b := cheb_ge_of_kadj hwb hka
    obtain ⟨hneb, hnab⟩ := not_kadj_of_cheb_ge_two hub
    exact ⟨u, Or.inl ⟨rfl, hu, hka, huq, hneb, hnab⟩, hdu, hpres⟩
  by_cases hq1 : (tx, w.2) ≠ q
  · left
    apply mk_kmove (tx, w.2)
    · exact ⟨htx_b.1, htx_b.2, hwo.2.2.1, hwo.2.2.2⟩
    · rw [kadj_iff_cheb]; unfold cheb; simp only [abs] at htx_adj ⊢; omega
    · exact hq1
    · unfold dc; change max (dist1 tx s (s + p)) dy = dc n w - 1; omega
    · intro hg
      rcases hg with ⟨hed, hside⟩
      by_cases hdu0 : dc n (tx, w.2) = 0
      · exact Or.inr hdu0
      · left; refine ⟨hed, ?_⟩
        have hdx2 : 2 ≤ dx := by
          unfold dc at hdu0; change max (dist1 tx s (s + p)) dy ≠ 0 at hdu0; omega
        rcases hside with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
        · left; refine ⟨?_, h2⟩
          dsimp [tx, stepTowardBox]; dsimp [dx, dist1, s, p] at hdx2 h1 ⊢; split_ifs at * <;> omega
        · right; left; refine ⟨?_, h2⟩
          dsimp [tx, stepTowardBox]; dsimp [dx, dist1, s, p] at hdx2 h1 ⊢; split_ifs at * <;> omega
        · right; right; left; exact ⟨h1, h2⟩
        · right; right; right; exact ⟨h1, h2⟩
  · push Not at hq1
    have htx_in := stepTowardBox_interior (x := w.1) (lo := s) (hi := s + p) (n := n) (by omega) (by omega) (by omega) hwo.1 hwo.2.1 hdx_pos
    by_cases hty : ty ≠ w.2
    · have hdy_pos : 0 < dy := by
        by_contra h0; have : dy = 0 := by omega
        dsimp [ty, stepTowardBox, dy, dist1] at hty this; split_ifs at hty this <;> omega
      have hty_in := stepTowardBox_interior (x := w.2) (lo := s) (hi := s + p) (n := n) (by omega) (by omega) (by omega) hwo.2.2.1 hwo.2.2.2 hdy_pos
      left
      apply mk_kmove (tx, ty)
      · exact ⟨htx_b.1, htx_b.2, hty_b.1, hty_b.2⟩
      · rw [kadj_iff_cheb]; unfold cheb; simp only [abs] at htx_adj hty_adj ⊢; omega
      · intro heq; exact hty (by simpa using congrArg Prod.snd (heq.trans hq1.symm))
      · unfold dc; change max (dist1 tx s (s + p)) (dist1 ty s (s + p)) = dc n w - 1; split_ifs at hty_d <;> omega
      · intro hg
        rcases hg with ⟨hed, hside⟩
        by_cases hdu0 : dc n (tx, ty) = 0
        · exact Or.inr hdu0
        · left; refine ⟨hed, ?_⟩
          have hdx2 : 2 ≤ dx := by
            unfold dc at hdu0; change max (dist1 tx s (s + p)) (dist1 ty s (s + p)) ≠ 0 at hdu0
            split_ifs at hty_d <;> omega
          have hnotedge : ¬ OnEdge n q := by
            rw [← hq1]; unfold OnEdge; dsimp [tx, ty] at htx_in ⊢
            have hw2_in : 0 < w.2 ∧ w.2 < (n : ℤ) - 1 := by
              -- Wait: if w.2 is on edge (0 or n-1), dy = s >= 12, then dx > dy => dx > s, impossible!
              have hle_s : dx ≤ s := by
                have := dc_le_halfS (n := n) (by omega) st.1
                change max dx dy ≤ s at this; omega
              dsimp [dy, dist1] at hgt; split_ifs at hgt <;> omega
            omega
          exact False.elim (hnotedge hed)
    · push Not at hty
      have hdy0_eq : dy = 0 := by
        dsimp [ty, stepTowardBox, dy, dist1] at hty ⊢; split_ifs at hty ⊢ <;> omega
      have hw2_in : s ≤ w.2 ∧ w.2 ≤ s + p := by
        dsimp [dy, dist1] at hdy0_eq; split_ifs at hdy0_eq <;> omega
      have hnotedge : ¬ OnEdge n q := by
        rw [← hq1]; unfold OnEdge; omega
      by_cases hdx2 : 2 ≤ dx
      · left
        apply mk_kmove (tx, w.2 + 1)
        · exact ⟨htx_b.1, htx_b.2, by omega, by omega⟩
        · rw [kadj_iff_cheb]; unfold cheb; simp only [abs] at htx_adj ⊢; omega
        · intro heq; have := congrArg Prod.snd (heq.trans hq1.symm); dsimp at this; omega
        · have hd2 : dist1 (w.2 + 1) s (s + p) ≤ 1 := by unfold dist1; split_ifs <;> omega
          unfold dc; change max (dist1 tx s (s + p)) (dist1 (w.2 + 1) s (s + p)) = dc n w - 1; omega
        · intro hg; exact False.elim (hnotedge hg.1)
      · right
        refine ⟨hnotedge, by omega, ?_⟩
        have hw1_b : s - 1 ≤ w.1 ∧ w.1 ≤ s + p + 1 := by
          dsimp [dx, dist1] at hdx2; split_ifs at hdx2 <;> omega
        unfold cheb at hwb; simp only [abs] at hwb
        unfold dc; change 3 ≤ max (dist1 b.1 s (s + p)) (dist1 b.2 s (s + p))
        unfold dist1; split_ifs <;> omega

/-- LEMMA 4 (Stage 1 King Step or Blocked by Interior Rook): -/
theorem exists_stage1_king_step {n : ℕ} {w q b : Pt} (hn : 25 ≤ n) (st : Start n w q b)
    (hwb : 5 ≤ cheb w b) (hdc : 0 < dc n w) :
    (∃ u, WMove n w q b u q ∧ dc n u = dc n w - 1 ∧
      (GoodStage1Rook n w q → GoodStage1Rook n u q ∨ dc n u = 0)) ∨
    DiagBlocking n w q ∨
    (¬ OnEdge n q ∧ dc n w = 1 ∧ 3 ≤ dc n b) := by
  let s : ℤ := halfS n
  let p : ℤ := parP n
  let dx := dist1 w.1 s (s + p)
  let dy := dist1 w.2 s (s + p)
  by_cases hgt : dx > dy
  · rcases stage1_king_step_x hn st hwb hgt with h | h
    · exact Or.inl h
    · exact Or.inr (Or.inr h)
  · by_cases hlt : dy > dx
    · have st' : Start n (swapXY w) (swapXY q) (swapXY b) := (start_swapXY n w q b).mpr st
      have hwb' : 5 ≤ cheb (swapXY w) (swapXY b) := by rw [cheb_swapXY]; exact hwb
      rcases stage1_king_step_x hn st' hwb' hlt with ⟨u, hmv, hdu, hpres⟩ | ⟨hne, hdw, hdb⟩
      · left
        refine ⟨swapXY u, ?_, ?_, ?_⟩
        · rw [← wmove_swapXY]; simpa [swapXY_invol] using hmv
        · rw [dc_swapXY]; rw [dc_swapXY] at hdu; exact hdu
        · intro hg
          have hg' : GoodStage1Rook n (swapXY w) (swapXY q) := goodStage1_swapXY.mpr hg
          rcases hpres hg' with hg2 | hd0
          · left; rw [← goodStage1_swapXY]; simpa [swapXY_invol] using hg2
          · right; rw [dc_swapXY]; exact hd0
      · right; right
        rw [onEdge_swapXY] at hne
        rw [dc_swapXY] at hdw hdb
        exact ⟨hne, hdw, hdb⟩
    · -- Exact diagonal: dx = dy = dc n w ≥ 1!
      let tx : ℤ := stepTowardBox w.1 s (s + p)
      let ty : ℤ := stepTowardBox w.2 s (s + p)
      have hwo := st.1; unfold OnBoard at hwo
      have hs12 : 12 ≤ s := by dsimp [s]; unfold halfS; omega
      have hpar : p = 0 ∨ p = 1 := by dsimp [p]; unfold parP; omega
      have hsp : 2 * s + p = (n : ℤ) - 1 := by dsimp [s, p]; unfold halfS parP; omega
      have hdx_eq_dy : dx = dy := by omega
      have hdcw : dc n w = dx := by unfold dc; change max dx dy = dx; omega
      have hdx_pos : 0 < dx := by omega
      have hdy_pos : 0 < dy := by omega
      have htx_b := stepTowardBox_bounds (x := w.1) (lo := s) (hi := s + p) (n := n) (by omega) (by omega) (by omega) hwo.1 hwo.2.1
      have hty_b := stepTowardBox_bounds (x := w.2) (lo := s) (hi := s + p) (n := n) (by omega) (by omega) (by omega) hwo.2.2.1 hwo.2.2.2
      have htx_adj : |w.1 - tx| ≤ 1 := stepTowardBox_adj
      have hty_adj : |w.2 - ty| ≤ 1 := stepTowardBox_adj
      have htx_ne : tx ≠ w.1 := stepTowardBox_ne hdx_pos
      have hty_ne : ty ≠ w.2 := stepTowardBox_ne hdy_pos
      have htx_d : dist1 tx s (s + p) = dx - 1 := by
        have := dist1_stepTowardBox (x := w.1) (lo := s) (hi := s + p) (by omega)
        dsimp [tx, dx] at this ⊢; split_ifs at this <;> omega
      have hty_d : dist1 ty s (s + p) = dy - 1 := by
        have := dist1_stepTowardBox (x := w.2) (lo := s) (hi := s + p) (by omega)
        dsimp [ty, dy] at this ⊢; split_ifs at this <;> omega
      have hdu_eq : dc n (tx, ty) = dc n w - 1 := by
        unfold dc; change max (dist1 tx s (s + p)) (dist1 ty s (s + p)) = dc n w - 1; omega
      by_cases hq1 : (tx, ty) ≠ q
      · left
        have hka : KAdj w (tx, ty) := by
          rw [kadj_iff_cheb]; unfold cheb; simp only [abs] at htx_adj hty_adj ⊢; omega
        have hub : 2 ≤ cheb (tx, ty) b := cheb_ge_of_kadj hwb hka
        obtain ⟨hneb, hnab⟩ := not_kadj_of_cheb_ge_two hub
        refine ⟨(tx, ty), Or.inl ⟨rfl, ⟨htx_b.1, htx_b.2, hty_b.1, hty_b.2⟩, hka, hq1, hneb, hnab⟩, hdu_eq, ?_⟩
        intro hg
        rcases hg with ⟨hed, hside⟩
        by_cases hdu0 : dc n (tx, ty) = 0
        · exact Or.inr hdu0
        · left; refine ⟨hed, ?_⟩
          have hdx2 : 2 ≤ dx := by omega
          have hdy2 : 2 ≤ dy := by omega
          rcases hside with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
          · left; refine ⟨?_, h2⟩
            dsimp [tx, stepTowardBox]; dsimp [dx, dist1, s, p] at hdx2 h1 ⊢; split_ifs at * <;> omega
          · right; left; refine ⟨?_, h2⟩
            dsimp [tx, stepTowardBox]; dsimp [dx, dist1, s, p] at hdx2 h1 ⊢; split_ifs at * <;> omega
          · right; right; left; refine ⟨?_, h2⟩
            dsimp [ty, stepTowardBox]; dsimp [dy, dist1, s, p] at hdy2 h1 ⊢; split_ifs at * <;> omega
          · right; right; right; refine ⟨?_, h2⟩
            dsimp [ty, stepTowardBox]; dsimp [dy, dist1, s, p] at hdy2 h1 ⊢; split_ifs at * <;> omega
      · push Not at hq1
        have htx_in := stepTowardBox_interior (x := w.1) (lo := s) (hi := s + p) (n := n) (by omega) (by omega) (by omega) hwo.1 hwo.2.1 hdx_pos
        have hty_in := stepTowardBox_interior (x := w.2) (lo := s) (hi := s + p) (n := n) (by omega) (by omega) (by omega) hwo.2.2.1 hwo.2.2.2 hdy_pos
        right; left
        refine ⟨?_, ?_, ?_, ?_, hdx_eq_dy, ?_⟩
        · rw [← hq1]; unfold OnEdge; omega
        · rw [← hq1]; exact htx_ne.symm
        · rw [← hq1]; exact hty_ne.symm
        · rw [← hq1]; unfold cheb; simp only [abs] at htx_adj hty_adj ⊢; omega
        · rw [← hq1]; exact hdu_eq

end H2Proof
