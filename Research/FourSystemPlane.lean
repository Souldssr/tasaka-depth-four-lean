import FourWheelLift

/-! # Lifting the whole four-letter equation -/
namespace TasakaFour.Column.Series
noncomputable section
open Finset BrownThree Moments Curvature FaceConditions Recovery
variable {s n r k : ℕ} {P U : Triple.Form}
variable {F : Tensor}

theorem Lift.add {f g : Slice} {R T : Q3} (h : Lift r f R) (k : Lift r g T) :
    Lift r (fun i j => f i j + g i j) (fun x y z => R x y z + T x y z) := by
  refine ⟨h.hom.add k.hom,fun x y z => ?_,fun x y z => ?_,fun x y => ?_⟩
  · rw [h.swap x y z,k.swap x y z]
    ring
  · rw [h.even,k.even]
  have l := h.read x y
  have u := k.read x y
  simp only [FaceConditions.encode,add_div,add_mul,sum_add_distrib] at l u ⊢
  linear_combination l + u

theorem Lift.scaleBy {f : Slice} {R : Q3} (h : Lift r f R) (t : ℚ) :
    Lift r (fun i j => t * f i j) (fun x y z => t * R x y z) := by
  refine ⟨h.hom.scale t,?_,?_,?_⟩
  · intro x y z
    rw [h.swap x y z,mul_neg]
  · intro x y z
    rw [h.even]
  intro x y
  rw [← mul_add,mul_div_assoc,h.read,FaceConditions.encode,FaceConditions.encode,mul_sum]
  apply sum_congr rfl
  intro i _
  ring

theorem lift_sum {f : ℕ → Slice} {R : ℕ → Q3}
    (h : ∀ i, Lift r (f i) (R i)) (m : ℕ) :
    Lift r (fun i j => ∑ t ∈ range m, f t i j) (fun x y z => ∑ t ∈ range m, R t x y z) := by
  induction m with
  | zero =>
    simp only [sum_range_zero]
    exact ⟨H.zero,fun _ _ _ => (neg_zero).symm,fun _ _ _ => rfl,
      fun _ _ => by simp [FaceConditions.encode]⟩
  | succ m ih =>
    simp only [sum_range_succ]
    exact ih.add (h m)

theorem lift_two {R : ℕ → ℕ → Q3} (h : ∀ a b, Lift r (fun i j => F i j a b) (R a b))
    (a b : ℕ) : Lift r (fun i j => two (F i j) a b)
      (fun x y z => two (fun i j => R i j x y z) a b) :=
  (h b a).add (lift_sum (fun u => ((h (a+b-u) u).sub (h u (a+b-u))).scaleBy (bin a u)) a)

def radial (F : Tensor) (r a b : ℕ) : Q3 :=
  triPower (rotateThree (fun i j k => F i j k b) a) r

def spread (F : Tensor) (r a b : ℕ) : Q3 := fun x y z =>
  radial F r a b x y z - radial (first F) r a b x y z - radial (first F) r b a x y z

theorem spread_lift (h : ∀ i j k d, F i j k d = F i j d k)
    (p : ∀ d, Jacobi (fun i j k => F i j k d)) (r a b : ℕ) :
    Lift (r+1) (fun i j => side F i j a b) (spread F r a b) := by
  have v (d : ℕ) : Jacobi (fun i j k => first F i j k d) := by
    simpa only [restore h p] using (normalized h).first_jac d
  simp only [spin_side h p]
  exact ((curvature_lift (p b) r a).sub (curvature_lift (v b) r a)).sub (curvature_lift (v a) r b)

theorem system_plane (h : System n F) (r a b : ℕ) (x y : ℚ) :
    wheel (r+1) (fun i j => output F i j a b) x y (x+y) =
      two (fun i j => spread F r i j x y (x+y)) a b := by
  have sk (i j : ℕ) : output F i j a b = -output F j i a b := by
    unfold output shear
    ring
  have w := wedge_lift sk (r+1)
  have z := lift_two (F:=side F) (spread_lift h.sym h.jac r) a b
  exact sub_eq_zero.mp ((w.sub z).zero (fun i j _ => sub_eq_zero.mpr (h.eqn i j a b)) x y)

#print axioms TasakaFour.Column.Series.spread_lift
#print axioms TasakaFour.Column.Series.system_plane
end
end TasakaFour.Column.Series
