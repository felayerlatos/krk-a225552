import Rules

namespace H2Proof

open OMA.S_oeis_a225552

/-! # D4 Symmetry Invariance of KRK Rules -/

theorem flipX_invol (n : ℕ) (p : Pt) : flipX n (flipX n p) = p := by
  unfold flipX; ext <;> omega

theorem flipY_invol (n : ℕ) (p : Pt) : flipY n (flipY n p) = p := by
  unfold flipY; ext <;> omega

theorem swapXY_invol (p : Pt) : swapXY (swapXY p) = p := by
  unfold swapXY; ext <;> rfl

theorem onBoard_flipX {n : ℕ} {p : Pt} : OnBoard n (flipX n p) ↔ OnBoard n p := by
  unfold OnBoard flipX; omega

theorem onBoard_flipY {n : ℕ} {p : Pt} : OnBoard n (flipY n p) ↔ OnBoard n p := by
  unfold OnBoard flipY; omega

theorem onBoard_swapXY {n : ℕ} {p : Pt} : OnBoard n (swapXY p) ↔ OnBoard n p := by
  unfold OnBoard swapXY; omega

theorem cheb_flipX (n : ℕ) (a b : Pt) : cheb (flipX n a) (flipX n b) = cheb a b := by
  unfold cheb flipX; simp only [abs]; omega

theorem cheb_flipY (n : ℕ) (a b : Pt) : cheb (flipY n a) (flipY n b) = cheb a b := by
  unfold cheb flipY; simp only [abs]; omega

theorem cheb_swapXY (a b : Pt) : cheb (swapXY a) (swapXY b) = cheb a b := by
  unfold cheb swapXY; simp only [abs]; omega

theorem dc_flipX (n : ℕ) (hn : 1 ≤ n) (p : Pt) : dc n (flipX n p) = dc n p := by
  unfold dc dist1 flipX halfS parP; split_ifs <;> omega

theorem dc_flipY (n : ℕ) (hn : 1 ≤ n) (p : Pt) : dc n (flipY n p) = dc n p := by
  unfold dc dist1 flipY halfS parP; split_ifs <;> omega

theorem dc_swapXY (n : ℕ) (p : Pt) : dc n (swapXY p) = dc n p := by
  unfold dc dist1 swapXY; omega

theorem kadj_flipX (n : ℕ) (a b : Pt) : KAdj (flipX n a) (flipX n b) ↔ KAdj a b := by
  rw [kadj_iff_cheb, kadj_iff_cheb, cheb_flipX]

theorem kadj_flipY (n : ℕ) (a b : Pt) : KAdj (flipY n a) (flipY n b) ↔ KAdj a b := by
  rw [kadj_iff_cheb, kadj_iff_cheb, cheb_flipY]

theorem kadj_swapXY (a b : Pt) : KAdj (swapXY a) (swapXY b) ↔ KAdj a b := by
  rw [kadj_iff_cheb, kadj_iff_cheb, cheb_swapXY]

theorem slide_flipX (n : ℕ) (blk : Pt → Prop) (q s : Pt) :
    Slide (fun p => blk (flipX n p)) (flipX n q) (flipX n s) ↔ Slide blk q s := by
  rw [slide_iff, slide_iff]
  unfold flipX between
  constructor
  · rintro (⟨h1, h2, hb⟩ | ⟨h1, h2, hb⟩)
    · left; refine ⟨by omega, by omega, fun y hy => ?_⟩
      have h := hb y hy
      have heq : (↑n - 1 - (↑n - 1 - q.1), y) = (q.1, y) := by ext <;> omega
      rwa [heq] at h
    · right; refine ⟨by omega, by omega, fun x hx => ?_⟩
      have h := hb ((n : ℤ) - 1 - x) (by omega)
      have heq : (↑n - 1 - (↑n - 1 - x), q.2) = (x, q.2) := by ext <;> omega
      rwa [heq] at h
  · rintro (⟨h1, h2, hb⟩ | ⟨h1, h2, hb⟩)
    · left; refine ⟨by omega, by omega, fun y hy => ?_⟩
      have h := hb y hy
      have heq : (↑n - 1 - (↑n - 1 - q.1), y) = (q.1, y) := by ext <;> omega
      rwa [heq]
    · right; refine ⟨by omega, by omega, fun x hx => ?_⟩
      have h := hb ((n : ℤ) - 1 - x) (by omega)
      have heq : (↑n - 1 - x, q.2) = (↑n - 1 - x, q.2) := rfl
      exact h

theorem slide_flipY (n : ℕ) (blk : Pt → Prop) (q s : Pt) :
    Slide (fun p => blk (flipY n p)) (flipY n q) (flipY n s) ↔ Slide blk q s := by
  rw [slide_iff, slide_iff]
  unfold flipY between
  constructor
  · rintro (⟨h1, h2, hb⟩ | ⟨h1, h2, hb⟩)
    · left; refine ⟨by omega, by omega, fun y hy => ?_⟩
      have h := hb ((n : ℤ) - 1 - y) (by omega)
      have heq : (q.1, ↑n - 1 - (↑n - 1 - y)) = (q.1, y) := by ext <;> omega
      rwa [heq] at h
    · right; refine ⟨by omega, by omega, fun x hx => ?_⟩
      have h := hb x hx
      have heq : (x, ↑n - 1 - (↑n - 1 - q.2)) = (x, q.2) := by ext <;> omega
      rwa [heq] at h
  · rintro (⟨h1, h2, hb⟩ | ⟨h1, h2, hb⟩)
    · left; refine ⟨by omega, by omega, fun y hy => ?_⟩
      exact hb ((n : ℤ) - 1 - y) (by omega)
    · right; refine ⟨by omega, by omega, fun x hx => ?_⟩
      have h := hb x hx
      have heq : (x, ↑n - 1 - (↑n - 1 - q.2)) = (x, q.2) := by ext <;> omega
      rwa [heq]

theorem slide_swapXY (blk : Pt → Prop) (q s : Pt) :
    Slide (fun p => blk (swapXY p)) (swapXY q) (swapXY s) ↔ Slide blk q s := by
  rw [slide_iff, slide_iff]
  unfold swapXY between
  constructor
  · rintro (⟨h1, h2, hb⟩ | ⟨h1, h2, hb⟩)
    · right; exact ⟨h1, h2, fun x hx => hb x hx⟩
    · left; exact ⟨h1, h2, fun y hy => hb y hy⟩
  · rintro (⟨h1, h2, hb⟩ | ⟨h1, h2, hb⟩)
    · right; exact ⟨h1, h2, fun x hx => hb x hx⟩
    · left; exact ⟨h1, h2, fun y hy => hb y hy⟩

theorem flipX_inj {n : ℕ} {a b : Pt} : flipX n a = flipX n b ↔ a = b := by
  constructor
  · intro h; have := congrArg (flipX n) h; rwa [flipX_invol, flipX_invol] at this
  · intro h; rw [h]

theorem flipY_inj {n : ℕ} {a b : Pt} : flipY n a = flipY n b ↔ a = b := by
  constructor
  · intro h; have := congrArg (flipY n) h; rwa [flipY_invol, flipY_invol] at this
  · intro h; rw [h]

theorem swapXY_inj {a b : Pt} : swapXY a = swapXY b ↔ a = b := by
  constructor
  · intro h; have := congrArg swapXY h; rwa [swapXY_invol, swapXY_invol] at this
  · intro h; rw [h]

theorem attacked_flipX (n : ℕ) (w q b : Pt) :
    Attacked (flipX n w) (flipX n q) (flipX n b) ↔ Attacked w q b := by
  unfold Attacked Reach
  have h : (fun s => s = flipX n w) = (fun s => flipX n s = w) := by
    funext s; simp only [eq_iff_iff]; constructor
    · intro hs; rw [hs, flipX_invol]
    · intro hs; rw [← hs, flipX_invol]
  rw [h]; exact slide_flipX n (fun s => s = w) q b

theorem attacked_flipY (n : ℕ) (w q b : Pt) :
    Attacked (flipY n w) (flipY n q) (flipY n b) ↔ Attacked w q b := by
  unfold Attacked Reach
  have h : (fun s => s = flipY n w) = (fun s => flipY n s = w) := by
    funext s; simp only [eq_iff_iff]; constructor
    · intro hs; rw [hs, flipY_invol]
    · intro hs; rw [← hs, flipY_invol]
  rw [h]; exact slide_flipY n (fun s => s = w) q b

theorem attacked_swapXY (w q b : Pt) :
    Attacked (swapXY w) (swapXY q) (swapXY b) ↔ Attacked w q b := by
  unfold Attacked Reach
  have h : (fun s => s = swapXY w) = (fun s => swapXY s = w) := by
    funext s; simp only [eq_iff_iff]; constructor
    · intro hs; rw [hs, swapXY_invol]
    · intro hs; rw [← hs, swapXY_invol]
  rw [h]; exact slide_swapXY (fun s => s = w) q b

theorem start_flipX (n : ℕ) (w q b : Pt) :
    Start n (flipX n w) (flipX n q) (flipX n b) ↔ Start n w q b := by
  unfold Start
  simp only [ne_eq, onBoard_flipX, flipX_inj, kadj_flipX, attacked_flipX]

theorem start_flipY (n : ℕ) (w q b : Pt) :
    Start n (flipY n w) (flipY n q) (flipY n b) ↔ Start n w q b := by
  unfold Start
  simp only [ne_eq, onBoard_flipY, flipY_inj, kadj_flipY, attacked_flipY]

theorem start_swapXY (n : ℕ) (w q b : Pt) :
    Start n (swapXY w) (swapXY q) (swapXY b) ↔ Start n w q b := by
  unfold Start
  simp only [ne_eq, onBoard_swapXY, swapXY_inj, kadj_swapXY, attacked_swapXY]

theorem wmove_flipX (n : ℕ) (w q b W Q : Pt) :
    WMove n (flipX n w) (flipX n q) (flipX n b) (flipX n W) (flipX n Q) ↔ WMove n w q b W Q := by
  unfold WMove Reach
  have h : (fun s => s = flipX n w ∨ s = flipX n b) = (fun s => flipX n s = w ∨ flipX n s = b) := by
    funext s; simp only [eq_iff_iff]; constructor
    · rintro (rfl | rfl) <;> simp [flipX_invol]
    · rintro (h1 | h1) <;> [left; right] <;> rw [← h1, flipX_invol]
  rw [h, slide_flipX n (fun s => s = w ∨ s = b) q Q]
  simp only [ne_eq, onBoard_flipX, flipX_inj, kadj_flipX]

theorem wmove_flipY (n : ℕ) (w q b W Q : Pt) :
    WMove n (flipY n w) (flipY n q) (flipY n b) (flipY n W) (flipY n Q) ↔ WMove n w q b W Q := by
  unfold WMove Reach
  have h : (fun s => s = flipY n w ∨ s = flipY n b) = (fun s => flipY n s = w ∨ flipY n s = b) := by
    funext s; simp only [eq_iff_iff]; constructor
    · rintro (rfl | rfl) <;> simp [flipY_invol]
    · rintro (h1 | h1) <;> [left; right] <;> rw [← h1, flipY_invol]
  rw [h, slide_flipY n (fun s => s = w ∨ s = b) q Q]
  simp only [ne_eq, onBoard_flipY, flipY_inj, kadj_flipY]

theorem wmove_swapXY (n : ℕ) (w q b W Q : Pt) :
    WMove n (swapXY w) (swapXY q) (swapXY b) (swapXY W) (swapXY Q) ↔ WMove n w q b W Q := by
  unfold WMove Reach
  have h : (fun s => s = swapXY w ∨ s = swapXY b) = (fun s => swapXY s = w ∨ swapXY s = b) := by
    funext s; simp only [eq_iff_iff]; constructor
    · rintro (rfl | rfl) <;> simp [swapXY_invol]
    · rintro (h1 | h1) <;> [left; right] <;> rw [← h1, swapXY_invol]
  rw [h, slide_swapXY (fun s => s = w ∨ s = b) q Q]
  simp only [ne_eq, onBoard_swapXY, swapXY_inj, kadj_swapXY]

theorem bmove_flipX (n : ℕ) (w q b v : Pt) :
    BMove n (flipX n w) (flipX n q) (flipX n b) (flipX n v) ↔ BMove n w q b v := by
  unfold BMove
  simp only [ne_eq, onBoard_flipX, flipX_inj, kadj_flipX, attacked_flipX]

theorem bmove_flipY (n : ℕ) (w q b v : Pt) :
    BMove n (flipY n w) (flipY n q) (flipY n b) (flipY n v) ↔ BMove n w q b v := by
  unfold BMove
  simp only [ne_eq, onBoard_flipY, flipY_inj, kadj_flipY, attacked_flipY]

theorem bmove_swapXY (n : ℕ) (w q b v : Pt) :
    BMove n (swapXY w) (swapXY q) (swapXY b) (swapXY v) ↔ BMove n w q b v := by
  unfold BMove
  simp only [ne_eq, onBoard_swapXY, swapXY_inj, kadj_swapXY, attacked_swapXY]

theorem win_flipX (n k : ℕ) (w q b : Pt) :
    Win n k (flipX n w) (flipX n q) (flipX n b) ↔ Win n k w q b := by
  induction k generalizing w q b with
  | zero => rfl
  | succ k ih =>
    constructor
    · rintro ⟨W, Q, hmv, hlive, hall⟩
      refine ⟨flipX n W, flipX n Q, ?_, ?_, ?_⟩
      · rw [← wmove_flipX]; simpa [flipX_invol] using hmv
      · rcases hlive with hchk | ⟨v, hbm⟩
        · left; rw [← attacked_flipX n]; simpa [flipX_invol] using hchk
        · right; refine ⟨flipX n v, ?_⟩; rw [← bmove_flipX]; simpa [flipX_invol] using hbm
      · intro v hbm
        have hbm' : BMove n W Q (flipX n b) (flipX n v) := by
          have := (bmove_flipX n (flipX n W) (flipX n Q) b v).mpr hbm
          simpa [flipX_invol] using this
        obtain ⟨hne, hw⟩ := hall (flipX n v) hbm'
        refine ⟨fun heq => hne (by rw [heq, flipX_invol]), ?_⟩
        rw [← ih]; simpa [flipX_invol] using hw
    · rintro ⟨W, Q, hmv, hlive, hall⟩
      refine ⟨flipX n W, flipX n Q, (wmove_flipX n w q b W Q).mpr hmv, ?_, ?_⟩
      · rcases hlive with hchk | ⟨v, hbm⟩
        · exact Or.inl ((attacked_flipX n W Q b).mpr hchk)
        · exact Or.inr ⟨flipX n v, (bmove_flipX n W Q b v).mpr hbm⟩
      · intro v hbm
        have hbm' : BMove n W Q b (flipX n v) := by
          rw [← bmove_flipX]; simpa [flipX_invol] using hbm
        obtain ⟨hne, hw⟩ := hall (flipX n v) hbm'
        refine ⟨fun heq => hne (by rw [heq, flipX_invol]), ?_⟩
        have := (ih W Q (flipX n v)).mpr hw
        simpa [flipX_invol] using this

theorem win_flipY (n k : ℕ) (w q b : Pt) :
    Win n k (flipY n w) (flipY n q) (flipY n b) ↔ Win n k w q b := by
  induction k generalizing w q b with
  | zero => rfl
  | succ k ih =>
    constructor
    · rintro ⟨W, Q, hmv, hlive, hall⟩
      refine ⟨flipY n W, flipY n Q, ?_, ?_, ?_⟩
      · rw [← wmove_flipY]; simpa [flipY_invol] using hmv
      · rcases hlive with hchk | ⟨v, hbm⟩
        · left; rw [← attacked_flipY n]; simpa [flipY_invol] using hchk
        · right; refine ⟨flipY n v, ?_⟩; rw [← bmove_flipY]; simpa [flipY_invol] using hbm
      · intro v hbm
        have hbm' : BMove n W Q (flipY n b) (flipY n v) := by
          have := (bmove_flipY n (flipY n W) (flipY n Q) b v).mpr hbm
          simpa [flipY_invol] using this
        obtain ⟨hne, hw⟩ := hall (flipY n v) hbm'
        refine ⟨fun heq => hne (by rw [heq, flipY_invol]), ?_⟩
        rw [← ih]; simpa [flipY_invol] using hw
    · rintro ⟨W, Q, hmv, hlive, hall⟩
      refine ⟨flipY n W, flipY n Q, (wmove_flipY n w q b W Q).mpr hmv, ?_, ?_⟩
      · rcases hlive with hchk | ⟨v, hbm⟩
        · exact Or.inl ((attacked_flipY n W Q b).mpr hchk)
        · exact Or.inr ⟨flipY n v, (bmove_flipY n W Q b v).mpr hbm⟩
      · intro v hbm
        have hbm' : BMove n W Q b (flipY n v) := by
          rw [← bmove_flipY]; simpa [flipY_invol] using hbm
        obtain ⟨hne, hw⟩ := hall (flipY n v) hbm'
        refine ⟨fun heq => hne (by rw [heq, flipY_invol]), ?_⟩
        have := (ih W Q (flipY n v)).mpr hw
        simpa [flipY_invol] using this

theorem win_swapXY (n k : ℕ) (w q b : Pt) :
    Win n k (swapXY w) (swapXY q) (swapXY b) ↔ Win n k w q b := by
  induction k generalizing w q b with
  | zero => rfl
  | succ k ih =>
    constructor
    · rintro ⟨W, Q, hmv, hlive, hall⟩
      refine ⟨swapXY W, swapXY Q, ?_, ?_, ?_⟩
      · rw [← wmove_swapXY]; simpa [swapXY_invol] using hmv
      · rcases hlive with hchk | ⟨v, hbm⟩
        · left; rw [← attacked_swapXY]; simpa [swapXY_invol] using hchk
        · right; refine ⟨swapXY v, ?_⟩; rw [← bmove_swapXY]; simpa [swapXY_invol] using hbm
      · intro v hbm
        have hbm' : BMove n W Q (swapXY b) (swapXY v) := by
          have := (bmove_swapXY n (swapXY W) (swapXY Q) b v).mpr hbm
          simpa [swapXY_invol] using this
        obtain ⟨hne, hw⟩ := hall (swapXY v) hbm'
        refine ⟨fun heq => hne (by rw [heq, swapXY_invol]), ?_⟩
        rw [← ih]; simpa [swapXY_invol] using hw
    · rintro ⟨W, Q, hmv, hlive, hall⟩
      refine ⟨swapXY W, swapXY Q, (wmove_swapXY n w q b W Q).mpr hmv, ?_, ?_⟩
      · rcases hlive with hchk | ⟨v, hbm⟩
        · exact Or.inl ((attacked_swapXY W Q b).mpr hchk)
        · exact Or.inr ⟨swapXY v, (bmove_swapXY n W Q b v).mpr hbm⟩
      · intro v hbm
        have hbm' : BMove n W Q b (swapXY v) := by
          rw [← bmove_swapXY]; simpa [swapXY_invol] using hbm
        obtain ⟨hne, hw⟩ := hall (swapXY v) hbm'
        refine ⟨fun heq => hne (by rw [heq, swapXY_invol]), ?_⟩
        have := (ih W Q (swapXY v)).mpr hw
        simpa [swapXY_invol] using this

end H2Proof
