import Bead
namespace H2Proof.Lantern
set_option maxHeartbeats 2500000
set_option maxRecDepth 6000
open OMA.S_oeis_a225552

/-! Four-dimensional local box. The lane order also matches verify_cert.cpp. -/
inductive Axis where | ux | uy | rx | ry
open Axis

def cap : Axis → ℤ | ux | uy => 6 | rx | ry => 8
def stride : Axis → ℕ | ux => 3757 | uy => 289 | rx => 17 | ry => 1
def period : Axis → ℕ | ux => 48841 | uy => 3757 | rx => 289 | ry => 17
def coord (j : Axis) (u r : Pt) : ℤ :=
  match j with | ux => u.1 | uy => u.2 | rx => r.1 | ry => r.2

def ix (u r : Pt) := (((u.1+6)*13+(u.2+6))*17+(r.1+8))*17+(r.2+8)
def idx (u r : Pt) := (ix u r).toNat
def Box (u r : Pt) := pnorm u ≤ 6 ∧ pnorm r ≤ 8
def band (s d n v : ℕ) :=
  copies (11*d) n (((1 <<< (11*s))-1) <<< (11*s*v))
def stripe (j : Axis) (x : ℤ) :=
  band (stride j) (period j) (N/period j) (x+cap j).toNat

variable {u r : Pt} {j : Axis} {x : ℤ} {i a s d n v : ℕ}

theorem in_ix (h : Box u r) : 0 ≤ ix u r ∧ ix u r < N := by
  simp only [Box,pnorm,max_le_iff,abs_le] at h;unfold ix N;omega
theorem pos (h : Box u r) : idx u r < N := by have := in_ix h;unfold idx;omega
theorem loc (h : Box u r) : (idx u r:ℤ) = ix u r := Int.toNat_of_nonneg (in_ix h).1
theorem coord_cap (h : Box u r) (j : Axis) : -cap j ≤ coord j u r ∧ coord j u r ≤ cap j := by
  simp only [Box,pnorm,max_le_iff,abs_le] at h
  cases j <;> simp only [cap,coord] <;> omega

theorem lit_band (hd : 0<d) (hn : i/d<n) (hv : s*v+s≤d) :
    lit (band s d n v) i ↔ s*v ≤ i%d ∧ i%d < s*v+s := by
  have good : ((1 <<< (11*s))-1) <<< (11*s*v) < (2:ℕ)^(11*d) := by
    simp only [Nat.shiftLeft_eq, one_mul]
    apply lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right
      (show 2^(11*s)-1<2^(11*s) by have := Nat.two_pow_pos (11*s);omega) (Nat.two_pow_pos _))
    rw [←pow_add]
    apply Nat.pow_le_pow_right (by decide)
    rw [Nat.mul_assoc];omega
  have rest : 11*(i%d) < 11*d := Nat.mul_lt_mul_of_pos_left (Nat.mod_lt i hd) (by decide)
  have eq : 11*i = 11*d*(i/d)+11*(i%d) := by
    rw [Nat.mul_assoc,Nat.add_comm,←Nat.mul_add,Nat.mod_add_div]
  rw [lit,eq,←digit_bit _ _ rest,band,digit_copies (by omega) good hn,
      Nat.testBit_shiftLeft,Nat.shiftLeft_eq,one_mul,Nat.testBit_two_pow_sub_one,
      Bool.and_eq_true,decide_eq_true_eq,decide_eq_true_eq,Nat.mul_assoc 11 s v]
  omega

theorem lit_stripe (h : Box u r) (j : Axis) (hx : -cap j ≤ x ∧ x ≤ cap j) :
    lit (stripe j x) (idx u r) ↔ coord j u r = x := by
  have t := pos h
  have v := loc h
  simp only [Box,pnorm,max_le_iff,abs_le] at h
  unfold N at t
  unfold ix at v
  rw [stripe,lit_band]
  · cases j <;> simp only [coord,stride,period,cap] at hx ⊢ <;> omega
  · cases j <;> decide
  · cases j <;> simp only [period,N] <;> omega
  cases j <;> simp only [cap,stride,period] at hx ⊢ <;> omega

def rangeZ (a b : ℤ) := (List.range (b-a+1).toNat).map fun (i : ℕ) => (i:ℤ) + a

theorem mem_rangeZ {a b t : ℤ} : t ∈ rangeZ a b ↔ a ≤ t ∧ t ≤ b := by
  rw [rangeZ,List.mem_map]
  constructor
  · rintro ⟨k,u,rfl⟩;have v := List.mem_range.mp u;omega
  intro h;exact ⟨(t-a).toNat,List.mem_range.mpr (by omega),by omega⟩

def eqC (j : Axis) (z : ℤ) := if -cap j ≤ z ∧ z ≤ cap j then stripe j z else 0
def below (j : Axis) (z : ℤ) := anyOf (rangeZ (-cap j) (min (z-1) (cap j))) (stripe j)
def above (j : Axis) (z : ℤ) := anyOf (rangeZ (max (z+1) (-cap j)) (cap j)) (stripe j)
def pairTest (i j : Axis) (f : Axis → ℤ → ℕ) :=
  anyOf (rangeZ (-cap j) (cap j)) fun z => stripe j z &&& f i z
def eqPair (i j : Axis) := pairTest i j eqC
def ltPair (i j : Axis) := pairTest i j below

theorem flag_eq (h : Box u r) (j : Axis) (x : ℤ) :
    lit (eqC j x) (idx u r) ↔ coord j u r = x := by
  rw [eqC];split
  · exact lit_stripe h _ (by assumption)
  simp only [dark,false_iff];have := coord_cap h j;omega
theorem flag_lt (h : Box u r) (j : Axis) (x : ℤ) :
    lit (below j x) (idx u r) ↔ coord j u r < x := by
  rw [below,lit_any]
  simp only [mem_rangeZ]
  constructor
  · rintro ⟨t,ht,e⟩
    rw [lit_stripe h j (by omega)] at e;omega
  intro p;have t := coord_cap h j
  exact ⟨_,by have := t; exact And.intro t.1 (le_min (by omega) t.2),(lit_stripe h j t).mpr rfl⟩
theorem flag_gt (h : Box u r) (j : Axis) (x : ℤ) :
    lit (above j x) (idx u r) ↔ x < coord j u r := by
  rw [above,lit_any]
  simp only [mem_rangeZ]
  constructor
  · rintro ⟨t,ht,e⟩
    rw [lit_stripe h j (by omega)] at e;omega
  intro p;have t := coord_cap h j
  exact ⟨_,And.intro (max_le (by omega) t.1) t.2,(lit_stripe h j t).mpr rfl⟩
theorem flag_pair (h : Box u r) (i j : Axis) (f : Axis → ℤ → ℕ) :
    lit (pairTest i j f) (idx u r) ↔ lit (f i (coord j u r)) (idx u r) := by
  rw [pairTest,lit_any]
  simp only [mem_rangeZ,lit_and]
  constructor
  · rintro ⟨t,ht,e,p⟩
    rw [lit_stripe h j ht] at e;rwa [e]
  intro p;have t := coord_cap h j
  exact ⟨_,t,(lit_stripe h j t).mpr rfl,p⟩

theorem flag_eqPair (h : Box u r) (i j : Axis) :
    lit (eqPair i j) (idx u r) ↔ coord i u r = coord j u r := by
  rw [eqPair,flag_pair h,flag_eq h]
theorem flag_ltPair (h : Box u r) (i j : Axis) :
    lit (ltPair i j) (idx u r) ↔ coord i u r < coord j u r := by
  rw [ltPair,flag_pair h,flag_lt h]
#print axioms flag_ltPair
end H2Proof.Lantern
