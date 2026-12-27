import FourThirdFaces

/-! # A potential symmetric in the last three slots

A skew functional satisfying Jacobi and the final symmetry is a
first difference. Averaging over the possible marked letters gives
a canonical choice of primitive.
-/
namespace TasakaFour.Column.Curvature
noncomputable section
open Finset LinearMap
variable {n : ℕ} {q : Rows n} {f : Tensor}
open BrownThree Module
variable {s t : ℕ}
open FaceConditions Recovery
variable {P W : Triple.Form} {l : ℕ}
variable {F G : Tensor}

def delta (G : Tensor) : Tensor := fun x y a b => G x y a b - G y x a b

structure Potential (G : Tensor) : Prop where
  left : ∀ x y a b, G x y a b = G x a y b
  right : ∀ x y a b, G x y a b = G x y b a

def normalize (F : Tensor) : Tensor := fun x y a b =>
  (F x y a b + F x a y b + F x b y a) / 4

theorem normalized (h : ∀ x y a b, F x y a b = F x y b a) :
    Potential (normalize F) := by
  constructor
  · intro x y a b
    unfold normalize
    rw [h x b y a]
    ring
  intro x y a b
  unfold normalize
  rw [h x y a b]
  ring

theorem restore (h : ∀ x y a b, F x y a b = F x y b a)
    (j : ∀ b, Jacobi (fun x y a => F x y a b)) :
    delta (normalize F) = F := by
  funext x y a b
  unfold delta normalize
  linear_combination ((j b).cycle x a y - (j b).swap a y x -
    2 * (j b).swap x y a + (j a).cycle x b y - (j a).swap b y x -
    (j a).swap x y b - h x y a b) / 4

theorem sym_jac (K : Triple.Form) (h : ∀ x y z, K x y z = K x z y) :
    Jacobi (fun i j k => K i j k - K j i k) := by
  constructor
  · intro i j k
    ring
  intro i j k
  linear_combination h i j k + h j k i + h k i j

theorem Potential.jac (g : Potential G) (b : ℕ) :
    Jacobi (fun i j k => delta G i j k b) :=
  sym_jac (fun i j k => G i j k b) (fun i j k => g.left i j k b)

theorem Potential.last (g : Potential G) (i j k d : ℕ) :
    delta G i j k d = delta G i j d k := by
  rw [delta,delta,g.right i j k d,g.right j i k d]

theorem Potential.gauge (g : Potential G) (h : ∀ i j, ∀ k d, delta G i j k d = 0)
    (i j k d : ℕ) : G i j k d = G j k d i :=
  (sub_eq_zero.mp (h i j k d)).trans ((g.left j i k d).trans (g.right j k i d))

#print axioms TasakaFour.Column.Curvature.restore
#print axioms TasakaFour.Column.Curvature.Potential.jac
end
end TasakaFour.Column.Curvature
