import FourGridProbe

/-!
# An invertible difference of two shears

On a skew array satisfying Jacobi, the transformation consists of
the identity and two triangular sums. It is injective even before
Jacobi is imposed, by the three-variable mixed shear theorem.
-/
namespace TasakaFour.Column.Curvature
noncomputable section
open Finset LinearMap
variable {n : ℕ} {q : Rows n} {f : Tensor}
open BrownThree Module
variable {s t : ℕ}
variable {K : Triple.Form}

def halfK (K : Triple.Form) : Triple.Form := fun x y z => K x y z / 2

def shear (K : Triple.Form) : Triple.Form := fun x y a =>
  Mixed.tilt (halfK K) a x y - Mixed.tilt (halfK K) a y x

structure Jacobi (K : Triple.Form) : Prop where
  swap : ∀ x y z, K x y z = -K y x z
  cycle : ∀ x y z, K x y z + K y z x + K z x y = 0

theorem shear_detect (sk : ∀ x y z, K x y z = -K y x z)
    (h : ∀ x y z, shear K x y z = 0) (x y z : ℕ) : K x y z = 0 := by
  have e := Mixed.detect_column (n:=x+y+z) (halfK K)
    (fun a b c _ => sub_eq_zero.mp (h b c a)) x y z rfl
  unfold halfK at e
  linarith [sk x y z]

theorem Jacobi.formula (j : Jacobi K) (a x y : ℕ) (g h : Slice)
    (le : ∀ i k, g i k - g k i = K i k y)
    (ri : ∀ i k, h i k - h k i = K i k x) :
    shear K x y a = K x y a + jump a x g - jump a y h := by
  have d (i k b : ℕ) : halfK K i k b - halfK K k i b = K i k b := by
    unfold halfK
    linarith [j.swap i k b]
  have c := jump_flip a x (fun i k => halfK K i k y)
  have e := jump_flip a y (fun i k => halfK K i k x)
  rw [jump_eq (h:=g) (fun i k _ => (d i k y).trans (le i k).symm)] at c
  rw [jump_eq (h:=h) (fun i k _ => (d i k x).trans (ri i k).symm)] at e
  unfold shear Mixed.tilt
  linear_combination c - e - d a x y + d a y x - j.cycle x y a + j.swap a y x

def first (F : Tensor) (x y z a : ℕ) : ℚ :=
  shear (fun i k t => F i k t z) x y a

theorem bracket_jac (f : Tensor) (z : ℕ) :
    Jacobi (fun i k t => bracket f i k t z) :=
  ⟨fun i k t => bracket_swap _ i k t z,fun i k t => bracket_rotate _ i k t z⟩

theorem back_jac (f : Tensor) (d : ℕ) :
    Jacobi (fun i k t => -backComm f i k t d) := by
  constructor <;> intros <;> unfold backComm <;> ring

theorem first_eq (e : Equation n f) (b : Box n s f) (h : PairZero f)
    (x y z a : ℕ) : first (bracket f) x y z a = -backComm f x y z a := by
  have v := bracket_move e b x y z a
  have u : jump a z (fun i k => bracket f x y i k) = 0 :=
    jump_vanish (fun i k _ => h x y i k)
  rw [u,add_zero] at v
  let g : Slice := fun i k => -(bracket f x i k z)
  have r (i k : ℕ) : g i k - g k i = bracket f i k x z := by
    unfold g
    linear_combination -bracket_rotate f x i k z + bracket_swap f k x i z
  have t : jump a y g = -jump a y (fun i k => bracket f x i k z) := by
    rw [jump,jump,← sum_neg_distrib]
    apply sum_congr rfl
    intro i _
    unfold g
    ring
  rw [first,(bracket_jac f z).formula a x y (fun i k => doubleCut f i k y z) g
    (fun i k => doubleCut_diff f i k y z) r,t,h x y a z]
  unfold bracket at *
  linear_combination v

#print axioms TasakaFour.Column.Curvature.shear_detect
#print axioms TasakaFour.Column.Curvature.first_eq

end
end TasakaFour.Column.Curvature
