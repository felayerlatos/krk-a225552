import Mathlib.Order.Lattice.Nat
import Mathlib.Algebra.Order.Group.Abs

namespace OMA.S_oeis_a225552

/-- The square `s` lies on the `n × n` board. -/
def OnBoard (n : ℕ) (s : ℤ × ℤ) : Prop :=
  0 ≤ s.1 ∧ s.1 < n ∧ 0 ≤ s.2 ∧ s.2 < n

/-- King adjacency: distinct squares at Chebyshev distance at most `1`. -/
def KAdj (a b : ℤ × ℤ) : Prop :=
  a ≠ b ∧ |a.1 - b.1| ≤ 1 ∧ |a.2 - b.2| ≤ 1

/-- The line directions of the rook. -/
def dirs : List (ℤ × ℤ) :=
  [(1, 0), (-1, 0), (0, 1), (0, -1)]

/-- A sliding move (or attack) along a line from `q` to `s`, where no square strictly between them
satisfies the blocking predicate `blk`. -/
def Slide (blk : ℤ × ℤ → Prop) (q s : ℤ × ℤ) : Prop :=
  ∃ d ∈ dirs, ∃ k : ℕ, 1 ≤ k ∧ s = (q.1 + k * d.1, q.2 + k * d.2) ∧
    ∀ j : ℕ, 1 ≤ j → j < k → ¬ blk (q.1 + j * d.1, q.2 + j * d.2)

/-- The rook on `q` reaches (moves to or attacks) `s`, with squares satisfying `blk` blocking lines. -/
def Reach (blk : ℤ × ℤ → Prop) (q s : ℤ × ℤ) : Prop :=
  Slide blk q s

/-- The rook on `q` attacks the square `b` when the only other piece on the board is the white king
on `wk` (the black king is ignored, so it does not shield squares behind itself). -/
def Attacked (wk q b : ℤ × ℤ) : Prop :=
  Reach (fun s => s = wk) q b

/-- A legal Black king move from `bk` to `b` in the position `(wk, q, bk)`, Black to move;
`b = q` is a capture of the rook. -/
def BMove (n : ℕ) (wk q bk b : ℤ × ℤ) : Prop :=
  OnBoard n b ∧ KAdj bk b ∧ b ≠ wk ∧ ¬ KAdj b wk ∧ (b = q ∨ ¬ Attacked wk q b)

/-- A legal White move from `(wk, q, bk)` to `(wk', q', bk)`: a king move or a rook move. -/
def WMove (n : ℕ) (wk q bk wk' q' : ℤ × ℤ) : Prop :=
  (q' = q ∧ OnBoard n wk' ∧ KAdj wk wk' ∧ wk' ≠ q ∧ wk' ≠ bk ∧ ¬ KAdj wk' bk) ∨
  (wk' = wk ∧ OnBoard n q' ∧ q' ≠ wk ∧ q' ≠ bk ∧ Reach (fun s => s = wk ∨ s = bk) q q')

/-- `Win n k wk q bk`: with White to move in `(wk, q, bk)`, White can force checkmate within `k`
moves. After the White move Black is not stalemated (in check or has a move); every Black reply
must avoid capturing the rook and lead to a forced win in `k - 1`; checkmate is the case of no reply. -/
def Win (n : ℕ) : ℕ → ℤ × ℤ → ℤ × ℤ → ℤ × ℤ → Prop
  | 0, _, _, _ => False
  | k + 1, wk, q, bk => ∃ wk' q', WMove n wk q bk wk' q' ∧
      (Attacked wk' q' bk ∨ ∃ b, BMove n wk' q' bk b) ∧
      ∀ b, BMove n wk' q' bk b → b ≠ q' ∧ Win n k wk' q' b

/-- A legal starting position with White to move. -/
def Start (n : ℕ) (wk q bk : ℤ × ℤ) : Prop :=
  OnBoard n wk ∧ OnBoard n q ∧ OnBoard n bk ∧ wk ≠ q ∧ q ≠ bk ∧ wk ≠ bk ∧
    ¬ KAdj wk bk ∧ ¬ Attacked wk q bk

noncomputable def a (n : ℕ) : ℕ :=
  sSup {k | ∃ wk q bk, Start n wk q bk ∧ IsLeast {j | Win n j wk q bk} k}

end OMA.S_oeis_a225552

namespace H2Proof

open OMA.S_oeis_a225552

abbrev Pt := ℤ × ℤ

/-- Target upper bound T(n) = 2n - 3 + floor((n+1)/2) - floor(n/6). -/
def T (n : ℕ) : ℕ :=
  2 * n - 3 + (n + 1) / 2 - n / 6

/-- Half-board index s = floor((n-1)/2) and parity p = (n-1) % 2. -/
def halfS (n : ℕ) : ℕ := (n - 1) / 2
def parP (n : ℕ) : ℕ := (n - 1) % 2
def Kp (n : ℕ) : ℕ := if parP n = 0 then 2 else 7

/-- Exact identity for all n >= 2: T(n) = floor((14*s + K_p) / 3). -/
theorem T_eq_floor (n : ℕ) (hn : 2 ≤ n) :
    T n = (14 * halfS n + Kp n) / 3 := by
  unfold T halfS Kp parP
  split_ifs <;> omega

/-- Chebyshev distance between two squares. -/
def cheb (a b : Pt) : ℤ := max |a.1 - b.1| |a.2 - b.2|

/-- Distance of a coordinate to the center interval [lo, hi]. -/
def dist1 (x lo hi : ℤ) : ℤ :=
  if x < lo then lo - x else if x > hi then x - hi else 0

/-- Chebyshev distance of a square to the center box [s, s+p]^2. -/
def dc (n : ℕ) (u : Pt) : ℤ :=
  max (dist1 u.1 (halfS n) (halfS n + parP n)) (dist1 u.2 (halfS n) (halfS n + parP n))

theorem dc_nonneg (n : ℕ) (u : Pt) : 0 ≤ dc n u := by
  unfold dc dist1; split_ifs <;> omega

theorem dc_le_halfS {n : ℕ} {u : Pt} (hn : 1 ≤ n) (hu : OnBoard n u) :
    dc n u ≤ halfS n := by
  unfold dc dist1 halfS parP
  rcases hu with ⟨h1, h2, h3, h4⟩
  split_ifs <;> omega

theorem cheb_nonneg (a b : Pt) : 0 ≤ cheb a b := by
  unfold cheb; simp only [abs]; omega

theorem cheb_symm (a b : Pt) : cheb a b = cheb b a := by
  unfold cheb; simp only [abs]; omega

theorem kadj_iff_cheb (a b : Pt) : KAdj a b ↔ cheb a b = 1 := by
  unfold KAdj cheb; simp only [abs]
  constructor
  · rintro ⟨hne, h1, h2⟩
    have : a.1 ≠ b.1 ∨ a.2 ≠ b.2 := by
      by_contra h
      exact hne (Prod.ext (by tauto) (by tauto))
    omega
  · intro h
    refine ⟨?_, by omega, by omega⟩
    intro heq; subst heq; omega

theorem not_kadj_of_cheb_ge_two {a b : Pt} (h : 2 ≤ cheb a b) : a ≠ b ∧ ¬ KAdj a b := by
  constructor
  · intro heq; subst heq; unfold cheb at h; simp only [abs] at h; omega
  · rw [kadj_iff_cheb]; omega

theorem cheb_ge_two_of_start {n : ℕ} {w q b : Pt} (st : Start n w q b) : 2 ≤ cheb w b := by
  have hne := st.2.2.2.2.2.1
  have hna := st.2.2.2.2.2.2.1
  rw [kadj_iff_cheb] at hna
  unfold cheb at hna ⊢; simp only [abs] at hna ⊢
  have : w.1 ≠ b.1 ∨ w.2 ≠ b.2 := by
    by_contra h
    exact hne (Prod.ext (by tauto) (by tauto))
  omega

/-- Monotonicity of Win in the move budget k. -/
theorem win_mono {n j k : ℕ} {w q b : Pt} (h : Win n j w q b) (hj : j ≤ k) : Win n k w q b := by
  induction j generalizing k w q b with
  | zero => exact False.elim h
  | succ j ih =>
    cases k with
    | zero => omega
    | succ k =>
      obtain ⟨W, Q, mv, live, all⟩ := h
      exact ⟨W, Q, mv, live, fun v bm => ⟨(all v bm).1, ih (all v bm).2 (by omega)⟩⟩

theorem placed {n : ℕ} {w q b W Q : Pt} (st : Start n w q b) (m : WMove n w q b W Q) :
    OnBoard n W ∧ OnBoard n Q ∧ W ≠ Q ∧ Q ≠ b ∧ 2 ≤ cheb W b := by
  rcases m with ⟨rfl, ho, _, hne, hnb, hna⟩ | ⟨rfl, ho, hne, hnb, _⟩
  · refine ⟨ho, st.2.1, hne, st.2.2.2.2.1, ?_⟩
    rw [kadj_iff_cheb] at hna
    unfold cheb at hna ⊢; simp only [abs] at hna ⊢
    have : W.1 ≠ b.1 ∨ W.2 ≠ b.2 := by
      by_contra h
      exact hnb (Prod.ext (by tauto) (by tauto))
    omega
  · exact ⟨st.1, ho, Ne.symm hne, hnb, cheb_ge_two_of_start st⟩

theorem nextStart {n : ℕ} {w q b W Q z : Pt} (st : Start n w q b)
    (m : WMove n w q b W Q) (r : BMove n W Q b z) (ne : z ≠ Q) : Start n W Q z := by
  obtain ⟨wo, qo, d, _, _⟩ := placed st m
  obtain ⟨o, _, e, a, p⟩ := r
  refine ⟨wo, qo, o, d, Ne.symm ne, Ne.symm e, ?_, p.resolve_left ne⟩
  rw [kadj_iff_cheb] at a ⊢
  rw [cheb_symm]; exact a

/-- Characterize Reach along axis-aligned lines without blockers. -/
def between (a c b : ℤ) : Prop := (a < c ∧ c < b) ∨ (b < c ∧ c < a)

theorem slide_iff (blk : Pt → Prop) (q s : Pt) :
    Slide blk q s ↔
      (q.1 = s.1 ∧ q.2 ≠ s.2 ∧ ∀ y : ℤ, between q.2 y s.2 → ¬ blk (q.1, y)) ∨
      (q.2 = s.2 ∧ q.1 ≠ s.1 ∧ ∀ x : ℤ, between q.1 x s.1 → ¬ blk (x, q.2)) := by
  constructor
  · rintro ⟨d, hd, k, hk, hs, hblk⟩
    simp only [dirs, List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl
    · right; refine ⟨by simp [hs], by simp [hs]; omega, ?_⟩
      intro x hx
      have hx' : q.1 < x ∧ x < q.1 + (k : ℤ) := by
        simp [hs, between] at hx; omega
      have h1 := hblk (x - q.1).toNat (by omega) (by omega)
      have hcoord : (q.1 + ↑(x - q.1).toNat * 1, q.2 + ↑(x - q.1).toNat * 0) = (x, q.2) := by
        ext <;> omega
      rw [hcoord] at h1; exact h1
    · right; refine ⟨by simp [hs], by simp [hs]; omega, ?_⟩
      intro x hx
      have hx' : q.1 - (k : ℤ) < x ∧ x < q.1 := by
        simp [hs, between] at hx; omega
      have h1 := hblk (q.1 - x).toNat (by omega) (by omega)
      have hcoord : (q.1 + ↑(q.1 - x).toNat * (-1), q.2 + ↑(q.1 - x).toNat * 0) = (x, q.2) := by
        ext <;> omega
      rw [hcoord] at h1; exact h1
    · left; refine ⟨by simp [hs], by simp [hs]; omega, ?_⟩
      intro y hy
      have hy' : q.2 < y ∧ y < q.2 + (k : ℤ) := by
        simp [hs, between] at hy; omega
      have h1 := hblk (y - q.2).toNat (by omega) (by omega)
      have hcoord : (q.1 + ↑(y - q.2).toNat * 0, q.2 + ↑(y - q.2).toNat * 1) = (q.1, y) := by
        ext <;> omega
      rw [hcoord] at h1; exact h1
    · left; refine ⟨by simp [hs], by simp [hs]; omega, ?_⟩
      intro y hy
      have hy' : q.2 - (k : ℤ) < y ∧ y < q.2 := by
        simp [hs, between] at hy; omega
      have h1 := hblk (q.2 - y).toNat (by omega) (by omega)
      have hcoord : (q.1 + ↑(q.2 - y).toNat * 0, q.2 + ↑(q.2 - y).toNat * (-1)) = (q.1, y) := by
        ext <;> omega
      rw [hcoord] at h1; exact h1
  · rintro (⟨hx, hne, hblk⟩ | ⟨hy, hne, hblk⟩)
    · by_cases hlt : q.2 < s.2
      · refine ⟨(0, 1), by simp [dirs], (s.2 - q.2).toNat, by omega, ?_, ?_⟩
        · ext <;> omega
        · intro j hj1 hj2
          have hcoord : (q.1 + ↑j * 0, q.2 + ↑j * 1) = (q.1, q.2 + ↑j) := by ext <;> omega
          rw [hcoord]; exact hblk (q.2 + ↑j) (Or.inl ⟨by omega, by omega⟩)
      · refine ⟨(0, -1), by simp [dirs], (q.2 - s.2).toNat, by omega, ?_, ?_⟩
        · ext <;> omega
        · intro j hj1 hj2
          have hcoord : (q.1 + ↑j * 0, q.2 + ↑j * (-1)) = (q.1, q.2 - ↑j) := by ext <;> omega
          rw [hcoord]; exact hblk (q.2 - ↑j) (Or.inr ⟨by omega, by omega⟩)
    · by_cases hlt : q.1 < s.1
      · refine ⟨(1, 0), by simp [dirs], (s.1 - q.1).toNat, by omega, ?_, ?_⟩
        · ext <;> omega
        · intro j hj1 hj2
          have hcoord : (q.1 + ↑j * 1, q.2 + ↑j * 0) = (q.1 + ↑j, q.2) := by ext <;> omega
          rw [hcoord]; exact hblk (q.1 + ↑j) (Or.inl ⟨by omega, by omega⟩)
      · refine ⟨(-1, 0), by simp [dirs], (q.1 - s.1).toNat, by omega, ?_, ?_⟩
        · ext <;> omega
        · intro j hj1 hj2
          have hcoord : (q.1 + ↑j * (-1), q.2 + ↑j * 0) = (q.1 - ↑j, q.2) := by ext <;> omega
          rw [hcoord]; exact hblk (q.1 - ↑j) (Or.inr ⟨by omega, by omega⟩)

/-- D4 symmetries of the n x n board. -/
def flipX (n : ℕ) (p : Pt) : Pt := (n - 1 - p.1, p.2)
def flipY (n : ℕ) (p : Pt) : Pt := (p.1, n - 1 - p.2)
def swapXY (p : Pt) : Pt := (p.2, p.1)

def applyRot (n : ℕ) (t : Fin 8) (p : Pt) : Pt :=
  let p1 := if t.val % 2 = 1 then flipX n p else p
  let p2 := if (t.val / 2) % 2 = 1 then flipY n p1 else p1
  if t.val / 4 = 1 then swapXY p2 else p2

/-- Non-stalemate helper: if W is at cheb >= 3 from B and R is not adjacent to B,
    then either B is in check or B has a legal reply. -/
theorem live_of_cheb_ge_three {n : ℕ} {w q b : Pt} (hn : 4 ≤ n)
    (hw : OnBoard n w) (hq : OnBoard n q) (hb : OnBoard n b)
    (hwb : 3 ≤ cheb w b) (hqr : 2 ≤ cheb q b) :
    Attacked w q b ∨ ∃ v, BMove n w q b v := by
  by_cases hchk : Attacked w q b
  · exact Or.inl hchk
  · right
    let sx : ℤ := if b.1 = 0 then 1 else -1
    let sy : ℤ := if b.2 = 0 then 1 else -1
    have hon : ∀ v : Pt, v = (b.1 + sx, b.2) ∨ v = (b.1, b.2 + sy) ∨ v = (b.1 + sx, b.2 + sy) →
        OnBoard n v ∧ KAdj b v ∧ v ≠ w ∧ ¬ KAdj v w ∧ v ≠ q := by
      intro v hv
      have hb1 : 0 ≤ b.1 ∧ b.1 < n ∧ 0 ≤ b.2 ∧ b.2 < n := hb
      have hwb' : 3 ≤ max |w.1 - b.1| |w.2 - b.2| := hwb
      have hqb' : 2 ≤ max |q.1 - b.1| |q.2 - b.2| := hqr
      simp only [abs] at hwb' hqb'
      rcases hv with rfl | rfl | rfl <;>
        refine ⟨by unfold OnBoard; dsimp [sx, sy]; split_ifs <;> omega,
                by rw [kadj_iff_cheb]; unfold cheb; simp only [abs]; dsimp [sx, sy]; split_ifs <;> omega,
                by intro h; have := congrArg Prod.fst h; have := congrArg Prod.snd h; dsimp [sx, sy] at *; split_ifs at * <;> omega,
                by rw [kadj_iff_cheb]; unfold cheb; simp only [abs]; dsimp [sx, sy]; split_ifs <;> omega,
                by intro h; have := congrArg Prod.fst h; have := congrArg Prod.snd h; dsimp [sx, sy] at *; split_ifs at * <;> omega⟩
    by_cases ha1 : Attacked w q (b.1 + sx, b.2)
    · by_cases ha2 : Attacked w q (b.1, b.2 + sy)
      · by_cases ha3 : Attacked w q (b.1 + sx, b.2 + sy)
        · exfalso
          unfold Attacked Reach at ha1 ha2 ha3
          rw [slide_iff] at ha1 ha2 ha3
          have hqb' : 2 ≤ max |q.1 - b.1| |q.2 - b.2| := hqr
          simp only [abs] at hqb'
          dsimp [sx, sy] at ha1 ha2 ha3
          rcases ha1 with ⟨h1, _, _⟩ | ⟨h1, _, _⟩ <;>
          rcases ha2 with ⟨h2, _, _⟩ | ⟨h2, _, _⟩ <;>
          rcases ha3 with ⟨h3, _, _⟩ | ⟨h3, _, _⟩ <;>
          split_ifs at * <;> omega
        · obtain ⟨o, ka, nw, nka, _⟩ := hon _ (Or.inr (Or.inr rfl))
          exact ⟨(b.1 + sx, b.2 + sy), o, ka, nw, nka, Or.inr ha3⟩
      · obtain ⟨o, ka, nw, nka, _⟩ := hon _ (Or.inr (Or.inl rfl))
        exact ⟨(b.1, b.2 + sy), o, ka, nw, nka, Or.inr ha2⟩
    · obtain ⟨o, ka, nw, nka, _⟩ := hon _ (Or.inl rfl)
      exact ⟨(b.1 + sx, b.2), o, ka, nw, nka, Or.inr ha1⟩

end H2Proof
