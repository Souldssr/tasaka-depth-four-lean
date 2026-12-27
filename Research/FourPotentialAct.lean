import FourPotential

/-! # Three successive binary operators on the marked letter -/
namespace TasakaFour.Column.Curvature
noncomputable section
open Finset LinearMap
variable {n : ℕ} {q : Rows n} {f : Tensor}
open BrownThree Module
variable {s t : ℕ}
open FaceConditions Recovery
variable {P W : Triple.Form} {l : ℕ}
variable {F G : Tensor}

def actOne (G : Tensor) : Tensor := fun x a b c =>
  two (fun i j => G i j b c) a x

def actTwo (G : Tensor) : Tensor := fun x a b c =>
  two (fun i j => actOne G i a j c) b x

def actThree (G : Tensor) : Tensor := fun x a b c =>
  two (fun i j => actTwo G i a b j) c x

namespace Potential
variable (h : Potential G)
include h

theorem one_right (x a b c : ℕ) : actOne G x a b c = actOne G x a c b := by
  unfold actOne
  congr 1
  exact funext fun i => funext fun j => h.right i j b c

theorem one_delta (x y c a : ℕ) :
    actOne G x a y c - actOne G y a x c = first (delta G) x y c a := by
  unfold first
  rw [(h.jac c).formula a x y (fun i j => G i j y c) (fun i j => G i j x c)
    (fun _ _ => rfl) (fun _ _ => rfl)]
  unfold actOne two delta
  linear_combination h.left x a y c - h.left y a x c

theorem first_jac (a : ℕ) : Jacobi (fun i j k => first (delta G) i j k a) := by
  simp only [← h.one_delta]
  exact sym_jac (fun i j k => actOne G i a j k) (fun i j k => h.one_right i a j k)

theorem two_delta (x y b a : ℕ) :
    actTwo G x a b y - actTwo G y a b x = output (delta G) x y b a := by
  unfold output
  rw [(h.first_jac a).formula b x y (fun i j => actOne G i a j y)
    (fun i j => actOne G i a j x) (fun i j => h.one_delta i j y a)
    (fun i j => h.one_delta i j x a),← h.one_delta]
  unfold actTwo two
  linear_combination h.one_right x a b y - h.one_right y a b x

theorem three_end (x y b a : ℕ) :
    actThree G y a b x - actThree G x a b y =
      wedge (fun i j => output (delta G) i j b a) x y := by
  simp only [← h.two_delta]
  exact (wedge_two (fun i j => actTwo G i a b j) x y).symm

omit h in
theorem one_sum (G : Tensor) (w a x y : ℕ) :
    actOne G w a x y = G w a x y - lowerSum (fun i j => delta G i j x y) a w := by
  rw [actOne,two,neg_jump,sub_eq_add_neg]
  rfl

theorem two_sum (w a x y : ℕ) :
    actTwo G w a x y = actOne G w a x y - lowerSum (fun i j => first (delta G) i j y a) x w := by
  rw [actTwo,two,neg_jump,sub_eq_add_neg]
  simp only [h.one_delta]

theorem three_sum (w a x y : ℕ) :
    actThree G w a x y = actTwo G w a x y - lowerSum (fun i j => output (delta G) i j x a) y w := by
  rw [actThree,two,neg_jump,sub_eq_add_neg]
  simp only [h.two_delta]

end Potential

#print axioms TasakaFour.Column.Curvature.Potential.three_end
#print axioms TasakaFour.Column.Curvature.Potential.three_sum
end
end TasakaFour.Column.Curvature
