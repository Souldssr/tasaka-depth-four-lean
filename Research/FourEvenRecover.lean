import FourEvenIntertwine
import FourEvenFactor
import FourEvenAverage

/-! # The untrimmed even part is determined by Brown's depth-four matrix -/
namespace TasakaFour.EvenRows
noncomputable section
open Finset BrownThree
variable {n : ℕ}

theorem tail_slice (r : Rows n) (i : Head n) :
    sectionAt (C₃tail n r) i = (brownC _).vecMulLinear (sectionAt r i) := by
  rw [C₃tail,LinearMap.comp_apply,Y_slice,X_slice,brownC]
  simp only [Matrix.vecMulLinear_apply,Matrix.vecMul_vecMul]

theorem triple_total (r : Coeff n) :
    extendThree (encode n ((brownC n).vecMulLinear r)) =
    fun a b c => evenSum (full n r) a b c / 4 := by
  funext x y z
  rw [← matrix_as_projection r]
  have e : pos3 (full n r) = fun a b c => ∑ u, (r u : ℂ) * pos3 (row u) a b c := by
    funext a b c
    simp only [full,combine_eval,pos3,trim,evenSum,← sum_add_distrib,← sum_sub_distrib,
      Finset.sum_div]
    apply sum_congr rfl
    intro u _
    ring
  rw [e]
  have d : extendThree (fun a b c => ∑ u, (r u : ℂ) * pos3 (row u) a b c) x y z =
      ∑ u, (r u : ℂ) * extendThree (pos3 (row u)) x y z := by
    simp only [extendThree,extendTwo,mul_add,mul_sub,sum_add_distrib,sum_sub_distrib]
  rw [d]
  simp only [row,recover_triple,evenSum,full,combine_eval,← sum_add_distrib,Finset.sum_div]
  apply sum_congr rfl
  intro u _
  ring

theorem brown_extension (r : Rows n) :
    extendFour (form (C₄ n r)) = mean (original r) := by
  have e : form (C₄ n r) = fun x y z w =>
      ∑ i : Head n, (1:ℂ) * fourStep i.val (encode _ (sectionAt (C₃tail n r) i)) x y z w := by
    funext x y z w
    change form ((Z n).vecMulLinear (C₃tail n r)) x y z w = _
    simp only [form_step,one_mul]
  funext x y z w
  rw [e,mean_original,extend_sum (a:=fun i : Head n =>
    fourStep i.val (encode _ (sectionAt (C₃tail n r) i))) (r:=fun _ => 1)]
  apply sum_congr rfl
  intro i _
  rw [one_mul,extend_four,tail_slice,triple_total]

#print axioms TasakaFour.EvenRows.brown_extension
end
end TasakaFour.EvenRows
