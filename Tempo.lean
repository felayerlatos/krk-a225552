import Exact

/-! A separation theorem for reductions. The rook on one side saves a
whole White move, on every n = 12k + 6 >= 30. These two configurations
have identical king coordinates and identical rank of the rook. -/
namespace H2Proof.Tempo
open OMA.S_oeis_a225552
open KQKLab.Prism
open KQKLab.Pace (sat sub)
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000

def leftSide (s : ℤ) : Pt := (0,s+2)
def rightSide (s : ℤ) : Pt := (2*s+1,s+2)
def king (s : ℤ) : Pt := (s+2,s+2)
def black (s : ℤ) : Pt := (s,s)
def shape (s : ℤ) : Shape := ⟨s,0,0,1⟩
def At (n : ℕ) (s : ℤ) (q : Pt) (m : ℕ) :=
  Start n (king s) q (black s) ∧ IsLeast {j | Win n j (king s) q (black s)} m

theorem left_ticket : Lit (sheet packed (shape 8) 7) (2,2) (-4,2) := by
  unfold Lit KQKLab.Matrix.bit
  decide +kernel

theorem right_ticket : Lit (sheet packed (shape 8) 8) (2,2) (4,2) := by
  unfold Lit KQKLab.Matrix.bit
  decide +kernel

theorem legal {n : ℕ} {s x : ℤ} (hn : (n:ℤ)=2*s+2) (hs : 14 ≤ s)
    (hx : x=0 ∨ x=2*s+1) : Start n (king s) (x,s+2) (black s) := by
  have safe : ¬Attacked (king s) (x,s+2) (black s) := by
    rintro ⟨e,mem,j,_,loc,_⟩
    simp only [dirs,List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl|rfl|rfl <;>
      simp only [black,Prod.ext_iff,mul_zero,add_zero] at loc <;> omega
  refine ⟨?_,?_,?_,?_,?_,?_,?_,safe⟩ <;>
    simp only [OnBoard,king,black,KAdj,ne_eq,Prod.ext_iff,abs] <;> omega

theorem pair_aux {s : ℤ} {n k : ℕ} (hs : s=6*(k:ℤ)+2) (hk : 2≤k)
    (hn : (n:ℤ)=2*s+2) :
    At n s (leftSide s) (22*k+9) ∧ At n s (rightSide s) (22*k+10) := by
  have big : 25≤n := by omega
  have can : Canon n (black s) (shape s) := by
    simp [Canon,shape,black]; omega
  have keyEq : key (shape s) = shape 8 := by
    have e : foldA s=8 := by unfold foldA;split <;> omega
    simp [key,shape,e]
  have tiL : Lit (sheet packed (key (shape s)) 7)
      (sub (king s) (black s)) (sub (leftSide s) (black s)) := by
    have ixL : index (sub (king s) (black s)) (sub (leftSide s) (black s)) =
        index (2,2) (-4,2) := by simp only [index,sub,sat,king,black,leftSide];omega
    rw [keyEq,Lit,ixL];exact left_ticket
  have tiR : Lit (sheet packed (key (shape s)) 8)
      (sub (king s) (black s)) (sub (rightSide s) (black s)) := by
    have ixR : index (sub (king s) (black s)) (sub (rightSide s) (black s)) =
        index (2,2) (4,2) := by simp only [index,sub,sat,king,black,rightSide];omega
    rw [keyEq,Lit,ixR];exact right_ticket
  have left : Start n (king s) (leftSide s) (black s) := legal hn (by omega) (.inl rfl)
  have right : Start n (king s) (rightSide s) (black s) := legal hn (by omega) (.inr rfl)
  have hp : parP n=1 := by unfold parP;omega
  have c : ∃ C : HelmCert (parP n), ValidHelmCert (parP n) C := by
    rw [hp];exact Lantern.witness1
  obtain ⟨C,valid⟩ := c
  have oracle := innerOracle_of_validHelmCert n big C valid
  have close : cheb (king s) (black s) ≤ 4 := by simp only [cheb,king,black,abs];omega
  have halfEq : (halfS n:ℤ)=s := by unfold halfS;omega
  have d1 : dc n (king s) = 1 := by
    simp only [dc,king,halfEq,hp,dist1,Nat.cast_one];split_ifs <;> omega
  have good : GoodStage1Rook n (king s) (leftSide s) := by
    refine ⟨.inl rfl,.inl ?_⟩
    simp only [king,leftSide,halfEq,hp,Nat.cast_one];omega
  have upl := oracle.bound_good _ _ _ left close (.inl good)
  have upr := oracle.bound_all _ _ _ right close
  have hK : Kp n=7 := by simp [Kp,hp]
  have el : ((11*(halfS n:ℤ)+3*dc n (king s)+Kp n-3)/3).toNat = 22*k+9 := by omega
  have er : ((11*(halfS n:ℤ)+3*dc n (king s)+Kp n)/3).toNat = 22*k+10 := by omega
  rw [el] at upl
  rw [er] at upr
  refine ⟨⟨left,upl,?_⟩,⟨right,upr,?_⟩⟩
  · intro j win
    have l := budget closure big can left (by decide : 1≤7) tiL (show Win n j _ _ _ from win)
    simp only [price,rent,shape] at l;omega
  intro j win
  have l := budget closure big can right (by decide : 1≤8) tiR (show Win n j _ _ _ from win)
  simp only [price,rent,shape] at l;omega

theorem one_move_gap (k : ℕ) (hk : 2≤k) :
    let n := 12*k+6
    let s := 6*(k:ℤ)+2
    At n s (leftSide s) (22*k+9) ∧ At n s (rightSide s) (22*k+10) := by
  exact pair_aux rfl hk (by omega)

example : At 30 14 (0,16) 53 ∧ At 30 14 (29,16) 54 := one_move_gap 2 (by decide)

/-- The tempting weakening of InnerOracle.bound_good to a mere edge test
is false on every board in this family, even with the distance guard. -/
def UniformEdgeSaving (n : ℕ) : Prop :=
  ∀ w q b, Start n w q b → cheb w b ≤ 4 → OnEdge n q →
    Win n (((11 * (halfS n : ℤ) + 3 * dc n w + Kp n - 3) / 3).toNat) w q b

theorem edge_alone_fails (k : ℕ) (hk : 2 ≤ k) :
    ¬ UniformEdgeSaving (12*k+6) := by
  intro save
  let n := 12*k+6
  let s := 6*(k:ℤ)+2
  have right : At n s (rightSide s) (22*k+10) := (one_move_gap k hk).2
  have edge : OnEdge n (rightSide s) := by
    refine .inr (.inl ?_)
    simp only [rightSide,s,n];omega
  have close : cheb (king s) (black s) ≤ 4 := by
    simp only [cheb,king,black,abs];omega
  have won := save _ _ _ right.1 close edge
  have cost : 22*k+10 ≤ ((11 * (halfS n : ℤ) + 3 * dc n (king s) + Kp n - 3) / 3).toNat :=
    right.2.2 won
  have hp : parP n = 1 := by unfold parP n;omega
  have hK : Kp n = 7 := by simp [Kp,hp]
  have halfEq : (halfS n:ℤ) = s := by unfold halfS n s;omega
  have d1 : dc n (king s) = 1 := by
    simp only [dc,king,halfEq,hp,dist1,Nat.cast_one];split_ifs <;> omega
  rw [halfEq, d1, hK] at cost
  unfold s at cost
  omega

#check edge_alone_fails
#print axioms edge_alone_fails
#check one_move_gap
#print axioms one_move_gap
end H2Proof.Tempo
