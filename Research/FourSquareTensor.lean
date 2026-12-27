import FourSeparateEnd
import BrownDecompose

/-!
# A curvature tensor with a constant coordinate

The indices here denote half of the exponent. Zero denotes the constant
coordinate. The missing face is supplied by the first shear.
-/
namespace TasakaFour.Column.Square
noncomputable section
open Finset BrownThree Moments Curvature FaceConditions Recovery Series
variable {n b r a i j k l : ℕ} {F G : Tensor} {P : Triple.Form}

def extend (F : Tensor) (b : ℕ) : Tensor
  | i+1, j+1, k+1, 0 => first F i j k b
  | i+1, j+1, k+1, l+1 => F i j k (l+b+1)
  | _, _, _, _ => 0

def tensor (F : Tensor) (b : ℕ) : Tensor := fun i j k l =>
  extend F b i j k l - extend F b i j l k + extend F b k l i j - extend F b k l j i

theorem extend_jac (h : System n F) (b l : ℕ) :
    Jacobi (fun i j k => extend F b i j k l) := by
  constructor
  · rintro (_|i) (_|j) (_|k) <;> simp only [extend,neg_zero]
    cases l with
    | zero => exact (stage_jacobi h.sym h.jac b).swap _ _ _
    | succ l => exact (h.jac _).swap _ _ _
  rintro (_|i) (_|j) (_|k) <;> simp only [extend,zero_add]
  cases l with
  | zero => exact (stage_jacobi h.sym h.jac b).cycle _ _ _
  | succ l => exact (h.jac _).cycle _ _ _

theorem extend_wt (h : System n F) (e : extend F b i j k l ≠ 0) :
    i+j+k+l+b=n+3 := by
  rcases i with _|i
  · exact (e rfl).elim
  rcases j with _|j
  · exact (e rfl).elim
  rcases k with _|k
  · exact (e rfl).elim
  cases l with
  | zero =>
    have := stage_wt h.wt h.jac i j k b e
    omega
  | succ l =>
    have := h.wt i j k (l+b+1) e
    omega

theorem tensor_wt (h : System n F) (e : tensor F b i j k l ≠ 0) :
    i+j+k+l+b=n+3 := by
  by_contra v
  have z (u v w t : ℕ) (p : u+v+w+t+b ≠ n+3) : extend F b u v w t = 0 :=
    by_contra fun m => p (extend_wt h m)
  rw [tensor,z _ _ _ _ v,z _ _ _ _ (by omega),z _ _ _ _ (by omega),
    z _ _ _ _ (by omega)] at e
  simp at e

theorem exchange (F : Tensor) (b i j k l : ℕ) :
    tensor F b i j k l = tensor F b k l i j := by
  unfold tensor
  ring

theorem skew (h : System n F) (b i j k l : ℕ) :
    tensor F b i j k l = -tensor F b j i k l := by
  unfold tensor
  rw [(extend_jac h b l).swap i j k,(extend_jac h b k).swap i j l]
  ring

theorem bianchi (h : System n F) (b i j k l : ℕ) :
    tensor F b i j k l + tensor F b j k i l + tensor F b k i j l = 0 := by
  have p := extend_jac h b
  unfold tensor
  linear_combination (p l).cycle i j k - (p k).cycle i j l + (p k).swap i l j
    - (p i).cycle j k l + (p i).swap j l k - (p j).cycle k i l + (p j).swap k l i

#print axioms TasakaFour.Column.Square.tensor_wt
#print axioms TasakaFour.Column.Square.bianchi
end
end TasakaFour.Column.Square
