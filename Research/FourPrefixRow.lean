import FourPrefixFloor

/-!
# A three-variable test for the residual prefix problem

The same test works at every lower cutoff. Its two successive steps
are ordinary finite differences and a triangular Jacobi equation.
-/
namespace TasakaFour.Column.Curvature
noncomputable section
open Finset LinearMap
variable {n : ℕ} {q : Rows n} {f : Tensor}
open BrownThree Module
variable {s t : ℕ}
open FaceConditions Recovery
variable {l : ℕ}

def ascend (T : Triple.Form) : Triple.Form
  | 0, y, d => T y 0 d
  | x+1, y, d => ascend T x (y+1) d + T y (x+1) d - T x (y+1) d

def nextRow (T : Triple.Form) : Triple.Form := fun x y z =>
  T x (y+1) z - ascend T x (y+1) z + ascend T x y (z+1)

def nextMid (T : Triple.Form) : Triple.Form := fun x y z =>
  nextRow T z x y - nextRow T z y x

structure RowTest (s : ℕ) (T : Triple.Form) : Prop where
  wt : ∀ x y z, T x y z ≠ 0 → x+y+z=s
  eqn : Triple.Full T
  sym : ∀ x y z, nextRow T x y z = nextRow T y x z
  tri : TriJac (s-1) (nextMid T)

namespace FloorAt
variable (u : FloorAt f l) (h : PrefixSym f) (e : Equation n f) (b : Box n s f)
include u h e b

theorem ascend_eq (x y d : ℕ) : ascend (f l) x y d = f x y l d := by
  induction x generalizing y with
  | zero =>
    rw [ascend]
    by_cases z : l=0
    · rw [z]
    rw [u.third h e b l y 0 d (by omega),u 0 y l d (by omega)]
  | succ x step =>
    rw [ascend,step]
    linear_combination -u.reflect h e b x y d + h y (x+1) l d

theorem next_eq (x y z : ℕ) : bin (l+1) l * nextRow (f l) x y z = f x y z (l+1) := by
  rw [nextRow,u.ascend_eq h e b,u.ascend_eq h e b,u.lead h e b]

theorem test : RowTest (n-l) (f l) := by
  have v (x y z : ℕ) : bin (l+1) l * nextMid (f l) x y z = mid f (l+1) x y z := by
    rw [nextMid,mul_sub,u.next_eq h e b,u.next_eq h e b]
    rfl
  refine ⟨?_,h.full e b l,?_,?_⟩
  · intro x y z ne
    have := (b l x y z ne).1
    omega
  · intro x y z
    apply mul_left_cancel₀ (adjacent_ne l)
    rw [u.next_eq h e b,u.next_eq h e b,h]
  have p := h.tri e b (l+1)
  constructor
  · intro x y z ne
    have t := p.wt x y z (by rw [← v]; exact mul_ne_zero (adjacent_ne l) ne)
    omega
  · intro x y z
    unfold nextMid
    ring
  · intro x y z
    apply mul_left_cancel₀ (adjacent_ne l)
    rw [mul_add,mul_add,v,v,v,p.jac,mul_zero]
  intro a x y t
  apply mul_left_cancel₀ (adjacent_ne l)
  rw [mul_sum,mul_zero]
  convert p.eqn a x y (by omega) using 1
  apply sum_congr rfl
  intro i _
  rw [mul_left_comm,mul_sub,v,v]

end FloorAt

theorem prefix_induction (e : Equation n f) (b : Box n s f) (h : PrefixSym f)
    (z : ∀ r ≤ n, ∀ T, RowTest r T → ∀ i j k, T i j k = 0) :
    ∀ i j k d, f i j k d = 0 := by
  intro i
  induction i using Nat.strong_induction_on with
  | h i ih =>
    have u : FloorAt f i := fun a c k d v => ih a v c k d
    exact z _ (Nat.sub_le n i) _ (u.test h e b)

theorem binary_sufficient (e : Equation n f) (b : Box n s f)
    (w : PairZero f) (h : BinaryLeft f)
    (z : ∀ r ≤ n, ∀ T, RowTest r T → ∀ i j k, T i j k = 0) :
    LieZero f := by
  have v := prefix_induction (h.eqn w e) (BinaryLeft.box b) (h.symmetric w) z
  intro i j k d
  rw [← h.keep w]
  simp [bracket,frontComm,backComm,v]

#print axioms TasakaFour.Column.Curvature.FloorAt.ascend_eq
#print axioms TasakaFour.Column.Curvature.FloorAt.test
#print axioms TasakaFour.Column.Curvature.prefix_induction
#print axioms TasakaFour.Column.Curvature.binary_sufficient

end
end TasakaFour.Column.Curvature
