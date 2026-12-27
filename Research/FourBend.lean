import FourAllFaces

/-! # A pair exchange identity for the curvature difference -/
namespace TasakaFour.Column.Curvature
noncomputable section
open Finset LinearMap
variable {n : ℕ} {q : Rows n} {f : Tensor}
open BrownThree Module
variable {s t : ℕ}
open FaceConditions Recovery
variable {P W : Triple.Form} {l : ℕ}
variable {F G : Tensor}

def bend (F : Tensor) (x y : ℕ) : Slice := fun a b =>
  spin F x y a b - spin F x y b a

theorem wedge_commute (F : Tensor) (x y a b : ℕ) :
    wedge (fun i j => wedge (fun u v => F u v i j) x y) a b =
      wedge (fun u v => wedge (F u v) a b) x y := by
  have h (u v : ℕ) :
      lowerSum (fun i j => wedge (F i j) a b) u v =
        wedge (fun i j => lowerSum (fun r t => F r t i j) u v) a b := by
    simp only [wedge,lowerSum,mul_neg,mul_add,mul_sub,mul_sum,sum_neg_distrib,
      sum_add_distrib,sum_sub_distrib]
    rw [sum_comm (s:=range u) (t:=range a),sum_comm (s:=range u) (t:=range b)]
    simp only [mul_left_comm]
  conv_rhs => rw [wedge,h,h]
  simp only [wedge,lowerSum,mul_neg,mul_sub,mul_add,sum_neg_distrib,
    sum_sub_distrib,sum_add_distrib]
  ring

section
variable (e : Equation n f) (b : Box n s f) (w : PairZero f)
include e b w

theorem bend_eq (x y : ℕ) :
    bend (bracket f) x y = fun a d => wedge (fun i j => both f i j a d) x y := by
  funext a d
  exact (all_curve e b w x y a d).symm

theorem bend_sym (x y a d : ℕ) :
    wedge (bend (bracket f) x y) a d = wedge (bend (bracket f) a d) x y := by
  have h (i j : ℕ) : both f i j = fun u v => both f u v i j :=
    funext fun u => funext fun v => both_swap w i j u v
  rw [bend_eq e b w,bend_eq e b w,wedge_commute (both f)]
  congr 1
  funext i j
  rw [h i j]

end

def TailBound (F : Tensor) (t : ℕ) : Prop :=
  ∀ x y k m, t < k+m → F x y k m = 0

theorem TailBound.spin_zero (p : TailBound F t) (x y a b : ℕ) (l : t ≤ a+b) :
    spin F x y a b = 0 := by
  unfold spin curvature
  apply sum_eq_zero
  intro i _
  apply sum_eq_zero
  intro j _
  have z (u v k : ℕ) : F u v (a+k+1) b = 0 := p _ _ _ b (by omega)
  simp only [rotateThree,z,zero_add,mul_zero]

theorem TailBound.bend_zero (p : TailBound F t) (x y a b : ℕ) (l : t ≤ a+b) :
    bend F x y a b = 0 := by
  rw [bend,p.spin_zero _ _ _ _ l,p.spin_zero _ _ _ _ (by omega),sub_zero]

theorem TailBound.period (p : TailBound (bracket f) t)
    (e : Equation n f) (b : Box n s f) (w : PairZero f)
    (x y a d : ℕ) (l : t ≤ x+y) :
    wedge (bend (bracket f) x y) a d = 0 := by
  rw [bend_sym e b w,wedge,p.bend_zero _ _ _ _ l]
  have z (u v : ℕ) (h : t ≤ u+v) : lowerSum (bend (bracket f) a d) u v = 0 := by
    apply sum_eq_zero
    intro i hi
    have := mem_range.mp hi
    rw [p.bend_zero _ _ _ _ (by omega),mul_zero]
  rw [z _ _ l,z _ _ (by omega),neg_zero,sub_zero,add_zero]

#print axioms TasakaFour.Column.Curvature.bend_sym
#print axioms TasakaFour.Column.Curvature.TailBound.period
end
end TasakaFour.Column.Curvature
