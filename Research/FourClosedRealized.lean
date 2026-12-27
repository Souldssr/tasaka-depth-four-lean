import FourWordBrown
import FourWordLift

/-! # The closed equation is exact on skew Jacobi tensors symmetric in the two ends -/
namespace TasakaFour.Column.Curvature
noncomputable section
open Finset
variable {n : ℕ} {q : Rows n} {f : Tensor}
open BrownThree Module
variable {s t : ℕ}
open FaceConditions Recovery
variable {P W : Triple.Form} {l : ℕ}
variable {F G : Tensor}
variable {A B C D m d r k : ℕ}
open LinearMap

def restrictWeight (n : ℕ) (G : Tensor) : Rows n := fun u => G u.a u.b u.c u.d

theorem restrict_eq (w : ∀ i j k d, G i j k d ≠ 0 → i+j+k+d=n) :
    values (restrictWeight n G) = G := by
  funext i j k d
  by_cases e : i+j+k+d=n
  · rw [values,dite_eq_left e]
    rfl
  rw [off_weight _ _ _ _ _ e]
  exact (not_ne_iff.mp (mt (w i j k d) e)).symm

theorem bracket_equality {q t : Rows n} :
    bracket (values q) = bracket (values t) ↔ allBrackets n q = allBrackets n t := by
  constructor
  · intro e
    funext u
    change bracket (values q) u.a u.b u.c u.d = _
    rw [e]
    rfl
  intro e
  funext a b c d
  rw [← allBrackets_values,← allBrackets_values,e]

theorem Potential.realize (h : Potential G)
    (w : ∀ i j k d, G i j k d ≠ 0 → i+j+k+d=n)
    (z : ∀ a b x y, nested (word G) a b x y = 0) :
    ∃ q : Rows n, Vanishes (Z n) q ∧ bracket (values q) = delta G := by
  have u := restrict_eq w
  have t : Potential (values (restrictWeight n G)) := by rw [u]; exact h
  obtain ⟨q,e,g⟩ := lift_column _ (t.nil_brown (by rw [u]; exact z))
  refine ⟨q,e,?_⟩
  rw [bracket_equality.mpr g]
  funext a b c d
  rw [t.act_bracket,u]

theorem normalize_weight (w : ∀ i j k d, F i j k d ≠ 0 → i+j+k+d=n) :
    ∀ i j k d, normalize F i j k d ≠ 0 → i+j+k+d=n := by
  intro i j k d h
  by_contra e
  have v (i j k d : ℕ) (a : i+j+k+d≠n) : F i j k d=0 := not_ne_iff.mp (mt (w _ _ _ _) a)
  apply h
  rw [normalize,v _ _ _ _ e,v i k j d (by omega),v i d j k (by omega)]
  ring

theorem closed_realized (w : ∀ i j k d, F i j k d ≠ 0 → i+j+k+d=n)
    (j : ∀ d, Jacobi (fun i j k => F i j k d))
    (h : ∀ i j k d, F i j k d = F i j d k) :
    ClosedEq F ↔ ∃ q : Rows n, Vanishes (Z n) q ∧ bracket (values q) = F := by
  constructor
  · intro c
    have e := restore h j
    have p := normalized h
    rw [← e] at c ⊢
    exact p.realize (normalize_weight w) (p.closed_iff.mp c)
  rintro ⟨q,hq,rfl⟩
  exact closed_eq (equation_of_column hq) (unbounded_box q) h

#print axioms TasakaFour.Column.Curvature.Potential.realize
#print axioms TasakaFour.Column.Curvature.closed_realized
end
end TasakaFour.Column.Curvature
