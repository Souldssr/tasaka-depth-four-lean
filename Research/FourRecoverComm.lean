import FourRecoverRank

/-!
# Recovering the three-letter commutator from the last swap

If r = (1 - (34)) q, the two-letter column operator on the first
two entries of r factors through the evaluation of q on x[[y,z],t].
In particular the recovered three-letter commutator satisfies Jacobi.
-/
namespace TasakaFour.Column.Recovery
noncomputable section
open Finset LinearMap
variable {n : ℕ} {p q : Rows n}

def rotate (n : ℕ) : Module.End ℚ (Rows n) where
  toFun r v := values r v.a v.d v.b v.c
  map_add' q r := by funext v; rw [values_add]; rfl
  map_smul' c q := by funext v; rw [values_smul]; rfl

theorem rotate_at (q : Rows n) (a b c d : ℕ) :
    values (rotate n q) a b c d = values q a d b c := by
  by_cases ht : a+b+c+d=n
  · rw [values,dite_eq_left ht]; rfl
  rw [off_weight _ _ _ _ _ ht,off_weight q a d b c (by omega)]

def cycle (n : ℕ) : Module.End ℚ (Rows n) :=
  LinearMap.id + rotate n + (rotate n).comp (rotate n)

theorem cycle_at (q : Rows n) (a b c d : ℕ) :
    values (cycle n q) a b c d =
      values q a b c d + values q a d b c + values q a c d b := by
  simp only [cycle,LinearMap.add_apply,comp_apply,id_apply,values_add,rotate_at]

def comm (n : ℕ) : Module.End ℚ (Rows n) :=
  middle n - (rotate n).comp (back n)

theorem comm_at (q : Rows n) (a b c d : ℕ) :
    values (comm n q) a b c d = backComm (values q) b c d a := by
  rw [comm,LinearMap.sub_apply,comp_apply,show middle n q - rotate n (back n q) =
    middle n q + (-1:ℚ) • rotate n (back n q) by rw [neg_one_smul,sub_eq_add_neg]]
  rw [values_add,values_smul,middle_at,rotate_at,back_at]
  unfold backComm
  ring

theorem jacobi (q : Rows n) : cycle n (comm n q) = 0 := by
  funext v
  rw [← values_at (cycle n (comm n q)) v,cycle_at,comm_at,comm_at,comm_at,Pi.zero_apply]
  unfold backComm
  ring

theorem mid_rotate (q : Rows n) :
    midTerm n (rotate n q) = lastFlip n (rightTerm n q) := by
  funext v
  change correct v.a (v.a+v.c) (fun i j => values (rotate n q) v.b i j v.d) =
    correct v.a (v.a+v.c) (fun i j => values q v.b v.d i j)
  simp only [rotate_at]

theorem back_rotate (q : Rows n) :
    back n (midTerm n (rotate n q)) = -back n (rightTerm n q) := by
  rw [mid_rotate]
  change lastFlip n (rightTerm n q) - rightTerm n q = -(rightTerm n q - lastFlip n (rightTerm n q))
  exact (neg_sub _ _).symm

def twoFront (n : ℕ) : Module.End ℚ (Rows n) :=
  LinearMap.id - (leftTerm n).comp (front n)

theorem recover_comm_eq (h : Vanishes (Z n) q) :
    twoFront n (back n q) = back n (midTerm n (comm n q)) := by
  have z := congrArg (back n) ((fix_iff q).mp h)
  rw [map_add,map_add,back_left,front_back] at z
  rw [twoFront,LinearMap.sub_apply,comp_apply,id_apply,comm,LinearMap.sub_apply,
    comp_apply,map_sub,map_sub,back_rotate]
  exact sub_eq_of_eq_add (z.trans (by abel))

theorem comm_mid (q : Rows n) :
    middle n (comm n q) = comm n q + comm n q := by
  funext v
  rw [← values_at (middle n _) v,← values_at (comm n q + comm n q) v,middle_at,values_add]
  simp only [comm_at,backComm]
  ring

def getComm (n : ℕ) : Module.End ℚ (Rows n) := (solveMid n).comp (twoFront n)

theorem getComm_back (h : Vanishes (Z n) q) : getComm n (back n q) = comm n q := by
  rw [getComm,comp_apply,recover_comm_eq h]
  have e := solveMid_at (comm n q)
  rw [comm_mid,map_add,map_add,map_add] at e
  funext v
  have z := congrFun e v
  simp only [Pi.add_apply] at z
  linarith

theorem comm_test (h : check n q = 0) : cycle n (getComm n q) = 0 := by
  obtain ⟨w,hw,rfl⟩ := (check_iff q).mp h
  rw [getComm_back hw,jacobi]

#print axioms TasakaFour.Column.Recovery.recover_comm_eq
#print axioms TasakaFour.Column.Recovery.getComm_back
#print axioms TasakaFour.Column.Recovery.comm_test

end
end TasakaFour.Column.Recovery
