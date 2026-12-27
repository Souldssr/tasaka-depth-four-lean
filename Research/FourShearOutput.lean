import FourDoubleShear

/-!
# Recovering a metabelian Lie functional by two successive shears

For a right null vector killing [[x,y],[a,b]], applying the two
shears to its Lie values gives exactly the binary operator on a
last difference. The input Lie values vanish if and only if all
these binary results vanish.
-/
namespace TasakaFour.Column.Curvature
noncomputable section
open Finset LinearMap
variable {n : ℕ} {q : Rows n} {f : Tensor}
open BrownThree Module
variable {s t : ℕ}

def output (F : Tensor) (x y a b : ℕ) : ℚ :=
  shear (fun i k z => first F i k z b) x y a

theorem output_eq (e : Equation n f) (b : Box n s f) (h : PairZero f)
    (x y a d : ℕ) : output (bracket f) x y a d = two (diffR f x y) a d := by
  let g : ℕ → Slice := fun r i j => -Triple.cut (triR f d) i j r
  have w (i j r : ℕ) : g r i j - g r j i = -backComm f i j r d := by
    unfold g
    rw [backComm_eq,Triple.comm]
    ring
  have t (r v : ℕ) : jump a v (g r) = -jump a v (fun i j => Triple.cut (triR f d) i j r) := by
    rw [jump,jump,← sum_neg_distrib]
    apply sum_congr rfl
    intro i _
    unfold g
    ring
  have z : (fun i k u => first (bracket f) i k u d) =
      fun i k u => -backComm f i k u d := by
    funext i k u
    exact first_eq e b h i k u d
  rw [output,z,(back_jac f d).formula a x y (g y) (g x)
    (fun i k => w i k y) (fun i k => w i k x),t,t,backComm_eq]
  linear_combination -outerR e b a x y d

theorem output_detect (e : Equation n f) (b : Box n s f) (h : PairZero f)
    (z : ∀ x y a d, output (bracket f) x y a d = 0) : LieZero f := by
  have b0 (x y u d : ℕ) : first (bracket f) x y u d = 0 := by
    refine shear_detect (K:=fun i k j => first (bracket f) i k j d) ?_
      (fun i k a => z i k a d) x y u
    intro i k j
    simp only [first_eq e b h]
    exact (back_jac f d).swap _ _ _
  intro x y u d
  exact shear_detect (bracket_jac f d).swap (fun i k a => b0 i k d a) x y u

theorem binary_iff (e : Equation n f) (b : Box n s f) (h : PairZero f) :
    LieZero f ↔ ∀ x y a d, two (diffR f x y) a d = 0 := by
  constructor
  · intro l x y a d
    rw [← output_eq e b h]
    unfold LieZero at l
    simp [output,first,shear,Mixed.tilt,halfK,pair,l]
  intro z
  exact output_detect e b h (fun x y a d => (output_eq e b h _ _ _ _).trans (z _ _ _ _))

theorem output_initial (e : Equation n f) (b : Box n s f) (h : PairZero f)
    (r a d : ℕ) : pair r r (fun i j => output (bracket f) i j a d) = 0 := by
  have z (x y : ℕ) : pair r r (fun i j => diffR f i j x y) = 0 := by
    exact (antisym r (fun i j => f x y i j)).trans
      (by rw [last_initial e b x y r,mul_zero])
  simp only [output_eq e b h,two_eq]
  have v : pair r r (fun i j => diffR f i j a d + pair a (a+d) (diffR f i j)) =
      pair r r (fun i j => diffR f i j a d) +
        pair a (a+d) (fun x y => pair r r (fun i j => diffR f i j x y)) := by
    simp only [pair,mul_add,sum_add_distrib,mul_sum]
    congr 1
    rw [sum_comm]
    apply sum_congr rfl
    intro i _
    apply sum_congr rfl
    intro j _
    ring
  rw [v,z]
  simp only [z]
  simp [pair]

theorem Witness.active (p : Witness q) :
    ∃ x y a d, 0 < x ∧ x < y ∧ output (bracket (values q)) x y a d ≠ 0 := by
  have e := equation_of_column p.eqn
  have b := unbounded_box q
  by_contra! z
  apply p.live
  apply output_detect e b p.sym
  intro x y a d
  have w := complete (fun i j => output (bracket (values q)) i j a d)
    (fun r => output_initial e b p.sym r a d) (fun i j hi ij => by
      have v : output (bracket (values q)) j i a d = - output (bracket (values q)) i j a d := by
        unfold output shear
        ring
      rw [v,z _ _ _ _ hi ij,neg_zero]) x y
  unfold output shear at *
  linear_combination w / 2

#print axioms TasakaFour.Column.Curvature.output_eq
#print axioms TasakaFour.Column.Curvature.binary_iff
#print axioms TasakaFour.Column.Curvature.output_initial
#print axioms TasakaFour.Column.Curvature.Witness.active

end
end TasakaFour.Column.Curvature
