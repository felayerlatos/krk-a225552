import HelmSound
namespace H2Proof.Lantern
set_option maxHeartbeats 400000
set_option maxRecDepth 6000
open OMA.S_oeis_a225552

/-! One 11-bit lane per position. Bits 0..8 hold the payload; 10 is the
comparison flag. None of the operations rely on a machine word size. -/

abbrev N : ℕ := 48841
def digit (w a i : ℕ) := a / 2^(w*i) % 2^w
def copies (w n x : ℕ) := (((1 <<< (w*n)) - 1) / ((1 <<< w)-1)) * x
def tile (x : ℕ) := copies 11 N x
def col (a i : ℕ) := digit 11 a i
def cell (a i : ℕ) := col a i % 512
def lit (a i : ℕ) := a.testBit (11*i) = true

instance (a i : ℕ) : Decidable (lit a i) := inferInstanceAs (Decidable (a.testBit (11*i) = true))

variable {i a b x k n w : ℕ}

theorem copies_succ (h : 0 < w) (n x : ℕ) :
    copies w (n+1) x = 2^w * copies w n x + x := by
  let r := 2^w
  have hr : 1 < r := Nat.one_lt_two_pow h.ne'
  have key : ∀ m : ℕ, (r-1) * ((r^m-1)/(r-1)) = r^m-1 := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      have hh : 1 ≤ r^m := Nat.one_le_pow m _ (by omega)
      have step : r^(m+1)-1 = (r-1) * (r * ((r^m-1)/(r-1)) + 1) := by
        rw [Nat.mul_add,Nat.mul_left_comm,ih,Nat.mul_one,Nat.mul_sub, Nat.mul_one, pow_succ, Nat.mul_comm (r^m)]
        have := Nat.mul_le_mul_left r hh
        omega
      rw [step,Nat.mul_div_cancel_left _ (by omega : 0<r-1)]
  simp only [copies,Nat.shiftLeft_eq,one_mul,pow_mul]
  change ((r^(n+1)-1)/(r-1))*x = r * (((r^n-1)/(r-1))*x)+x
  have hh : 1 ≤ r^n := Nat.one_le_pow n _ (by omega)
  have step : r^(n+1)-1 = (r-1) * (r * ((r^n-1)/(r-1)) + 1) := by
    rw [Nat.mul_add,Nat.mul_left_comm,key,Nat.mul_one,Nat.mul_sub,Nat.mul_one,pow_succ,Nat.mul_comm (r^n)]
    have := Nat.mul_le_mul_left r hh
    omega
  rw [step,Nat.mul_div_cancel_left _ (by omega : 0<r-1),Nat.add_mul,one_mul,Nat.mul_assoc]

theorem digit_copies (h : 0 < w) (hx : x < 2^w) (hi : i < n) :
    digit w (copies w n x) i = x := by
  induction i generalizing n with
  | zero =>
    cases n with
    | zero => omega
    | succ n =>
      rw [digit,copies_succ h,Nat.mul_zero,pow_zero,Nat.div_one,Nat.mul_add_mod,Nat.mod_eq_of_lt hx]
  | succ i ih =>
    cases n with
    | zero => omega
    | succ n =>
      rw [digit,copies_succ h,Nat.mul_succ,Nat.add_comm (w*i),pow_add,
          ←Nat.div_div_eq_div_mul,Nat.mul_add_div (by omega : 2^w>0),Nat.div_eq_of_lt hx,Nat.add_zero]
      exact ih (by omega)
theorem tile_col (hi : i<N) (hx : x<2048) : col (tile x) i = x :=
  digit_copies (by decide) hx hi
theorem tile_cell (hi : i<N) (hx : x<512) : cell (tile x) i = x := by
  rw [cell,tile_col hi (show x<2048 by omega),Nat.mod_eq_of_lt hx]
theorem cell_small (a i : ℕ) : cell a i < 512 := Nat.mod_lt _ (by decide)

theorem digit_bit (a i : ℕ) (h : k<w) :
    (digit w a i).testBit k = a.testBit (w*i+k) := by
  rw [digit,Nat.testBit_mod_two_pow,decide_eq_true h,Bool.true_and,Nat.testBit_div_two_pow,Nat.add_comm k]

theorem lit_col : lit a i ↔ col a i % 2 = 1 := by
  rw [Nat.mod_two_eq_one_iff_testBit_zero,col,digit_bit _ _ (by decide : 0<11),Nat.add_zero,lit]
theorem lit_and : lit (a &&& b) i ↔ lit a i ∧ lit b i := by simp [lit]
theorem lit_or : lit (a ||| b) i ↔ lit a i ∨ lit b i := by simp [lit]
theorem lit_xor : lit (a ^^^ b) i ↔ ¬(lit a i ↔ lit b i) := by
  rw [lit_col,lit_col,lit_col,col,digit,Nat.xor_div_two_pow,Nat.xor_mod_two_pow,Nat.xor_mod_two_eq_one]
  rfl
theorem dark : ¬lit 0 i := by simp [lit]
theorem white (hi : i<N) : lit (tile 1) i := by rw [lit_col,tile_col hi (by decide)]
theorem col_and (a b i : ℕ) : col (a &&& b) i = col a i &&& col b i := by
  simp only [col,digit,Nat.and_div_two_pow,Nat.and_mod_two_pow]
theorem col_or (a b i : ℕ) : col (a ||| b) i = (col a i ||| col b i) := by
  simp only [col,digit,Nat.or_div_two_pow,Nat.or_mod_two_pow]
theorem col_xor (a b i : ℕ) : col (a ^^^ b) i = col a i ^^^ col b i := by
  simp only [col,digit,Nat.xor_div_two_pow,Nat.xor_mod_two_pow]

theorem col_add (h : ∀ j, j≤i → col a j + col b j < 2048) :
    col (a+b) i = col a i + col b i := by
  have div : (a+b)/2^(11*i) = a/2^(11*i) + b/2^(11*i) := by
    induction i with
    | zero => simp
    | succ i ih =>
      rw [Nat.mul_succ,pow_add,←Nat.div_div_eq_div_mul,←Nat.div_div_eq_div_mul,←Nat.div_div_eq_div_mul,
         ih (fun j hj=>h j (by omega)),Nat.add_div (by decide : 0<2^11),if_neg (not_le.mpr (show a/2^(11*i)%2^11 + b/2^(11*i)%2^11 < 2^11 from h i (by omega))),Nat.add_zero]
  have k : col a i + col b i < 2^11 := h i le_rfl
  unfold col digit at k ⊢
  rw [div,Nat.add_mod,Nat.mod_eq_of_lt k]

theorem col_mul (h : ∀ j, j≤i → col a j * k < 2048) :
    col (a*k) i = col a i * k := by
  induction k generalizing i with
  | zero => simp [col,digit]
  | succ k ih =>
    have d (j) (hj : j≤i) : col a j * k + col a j < 2048 := by simpa [Nat.mul_succ] using h j hj
    rw [Nat.mul_succ,Nat.mul_succ,col_add,ih (fun j hj=>by have := d j hj; omega)]
    intro j hj
    rw [ih (fun l hl=>by have := d l (by omega);omega)]
    exact d j hj


def neg (m : ℕ) := (tile 1) ^^^ m
def diff (m s : ℕ) := m &&& neg s
theorem lit_neg (hi : i<N) : lit (neg a) i ↔ ¬lit a i := by
  simp only [neg,lit_xor,white hi,true_iff]
theorem lit_diff (hi : i<N) : lit (diff a b) i ↔ lit a i ∧ ¬lit b i := by
  rw [diff,lit_and,lit_neg hi]

theorem col_take (hi : i<N) (w : ℕ) (hw : w≤9) :
    col (a &&& tile (2^w-1)) i = col a i % 2^w := by
  have h : 2^w≤2^9 := Nat.pow_le_pow_right (by decide) hw
  rw [col_and,tile_col hi (by omega),Nat.and_two_pow_sub_one_eq_mod]

def pack (a : ℕ) := a &&& tile 511
theorem col_pack (hi : i<N) : col (pack a) i = cell a i := col_take hi 9 le_rfl

def flood (m : ℕ) := (m &&& tile 1) * 511
def mux (m a b : ℕ) := (a &&& flood m) ||| (b &&& flood (neg m))
theorem col_flood (hi : i<N) (m : ℕ) :
    col (flood m) i = if lit m i then 511 else 0 := by
  have h (j) (hj : j<N) : col (m &&& tile 1) j = col m j % 2 := col_take hj 1 (by decide)
  rw [flood,col_mul,h i hi]
  · simp only [lit_col];split <;> omega
  intro j hj;rw [h j (by omega)];omega

theorem cell_mux (hi : i<N) (m a b : ℕ) :
    cell (mux m a b) i = if lit m i then cell a i else cell b i := by
  have h (a : ℕ) : col a i &&& 511 = cell a i :=
    Nat.and_two_pow_sub_one_eq_mod _ 9
  rw [cell,mux,col_or,col_and,col_and,col_flood hi,col_flood hi]
  simp only [lit_neg hi]
  by_cases v : lit m i <;> simp [v,h] <;> exact cell_small _ _
def comp (a : ℕ) := tile 511 ^^^ pack a
theorem col_comp (hi : i<N) : col (comp a) i = 511 - cell a i := by
  have eq : ∀ x : Fin 512, (511 ^^^ x.val) = 511 - x.val := by decide +kernel
  rw [comp,col_xor,col_pack hi,tile_col hi (by decide)]
  exact eq ⟨cell a i,cell_small _ _⟩

def geq (a b : ℕ) := ((pack a + comp b + tile 513) >>> 10)
def biggest (a b : ℕ) := mux (geq a b) a b
theorem lit_geq (hi : i<N) : lit (geq a b) i ↔ cell b i ≤ cell a i := by
  have add (j) (hj : j<N) : col (pack a+comp b) j = cell a j + (511-cell b j) := by
    rw [col_add,col_pack hj,col_comp hj]
    intro l hl;rw [col_pack (by omega : l<N),col_comp (by omega : l<N)]
    have := cell_small a l;omega
  have h (x) : lit (x >>> 10) i ↔ col x i / 1024 % 2 = 1 := by
    rw [lit,Nat.testBit_shiftRight,Nat.add_comm 10,←digit_bit x i (show 10<11 by decide),Nat.testBit_eq_decide_div_mod_eq,decide_eq_true_eq]
    rfl
  rw [geq,h,col_add,add i hi,tile_col hi (by decide)]
  · have := cell_small a i;have := cell_small b i;omega
  intro j hj;rw [add j (by omega),tile_col (by omega : j<N) (by decide)];have := cell_small a j;omega

theorem cell_max (hi : i<N) (a b : ℕ) :
    cell (biggest a b) i = max (cell a i) (cell b i) := by
  simp only [biggest,cell_mux hi,lit_geq hi];split <;> omega

#print axioms cell_max

def plus (a b : ℕ) := pack a + pack b
def bump (a k : ℕ) := plus a (tile k)
def times3 (a : ℕ) := pack a * 3
theorem cell_plus (hi : i<N) (h : cell a i + cell b i < 512) :
    cell (plus a b) i = cell a i + cell b i := by
  rw [cell,plus,col_add,col_pack hi,col_pack hi,Nat.mod_eq_of_lt h]
  intro j hj;rw [col_pack (by omega : j<N),col_pack (by omega : j<N)]
  have := cell_small a j;have := cell_small b j;omega

theorem cell_bump (hi : i<N) (h : cell a i + k < 512) :
    cell (bump a k) i = cell a i + k := by
  have e := tile_cell hi (show k<512 by omega)
  rw [bump,cell_plus hi,e];rwa [e]

theorem cell_times3 (hi : i<N) (h : cell a i * 3 < 512) :
    cell (times3 a) i = cell a i * 3 := by
  rw [cell,times3,col_mul,col_pack hi,Nat.mod_eq_of_lt h]
  intro j hj;rw [col_pack (by omega : j<N)];have := cell_small a j;omega

def readAt (a : ℕ) (d : ℤ) :=
  if d<0 then a <<< (11*d.natAbs) else a >>> (11*d.toNat)

theorem col_read {d : ℤ} (h : (i:ℤ) + d = k) (a : ℕ) :
    col (readAt a d) i = col a k := by
  unfold readAt col digit
  split
  · rw [Nat.shiftLeft_eq,show i=k+d.natAbs by omega,Nat.mul_add,pow_add,Nat.mul_comm (2^(11*k)),
      ←Nat.div_div_eq_div_mul, Nat.mul_div_cancel _ (Nat.two_pow_pos _)]
  · rw [Nat.shiftRight_eq_div_pow,Nat.div_div_eq_div_mul,←pow_add,←Nat.mul_add,
      show d.toNat+i=k by omega]

theorem cell_read {d : ℤ} (h : (i:ℤ) + d = k) (a : ℕ) :
    cell (readAt a d) i = cell a k := by rw [cell,col_read h,cell]
theorem lit_read {d : ℤ} (h : (i:ℤ) + d = k) (a : ℕ) :
    lit (readAt a d) i ↔ lit a k := by rw [lit_col,col_read h,lit_col]

def anyOf {α} (xs : List α) (f : α → ℕ) := xs.foldr (fun x y => f x ||| y) 0
def worst {α} (xs : List α) (f : α → ℕ) := xs.foldr (fun x y => biggest (f x) y) 0

theorem lit_any {α} {xs : List α} {f : α → ℕ} :
    lit (anyOf xs f) i ↔ ∃ x ∈ xs, lit (f x) i := by
  induction xs with
  | nil => simp [anyOf,dark]
  | cons x xs ih =>
    rw [anyOf,List.foldr_cons,lit_or,←anyOf,ih]
    simp

theorem cell_worst {α} {xs : List α} {f : α → ℕ} (hi : i<N) {x : α} (h : x ∈ xs) :
    cell (f x) i ≤ cell (worst xs f) i := by
  induction xs with
  | nil => simp at h
  | cons y ys ih =>
    rw [worst,List.foldr_cons,cell_max hi,←worst]
    rcases List.mem_cons.mp h with rfl|t
    · exact le_max_left _ _
    exact le_trans (ih t) (le_max_right _ _)

theorem lit_clear {m : ℕ} (hi : i<N) (ok : m &&& tile 1 = 0) : ¬lit m i := by
  intro h
  have e := lit_and.mpr ⟨h,white hi⟩
  rw [ok] at e
  exact dark e
end H2Proof.Lantern
