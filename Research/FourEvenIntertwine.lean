import FourEvenExtension

/-! # The boundary extension intertwines the fourth insertion -/
namespace TasakaFour.EvenRows
noncomputable section
open Finset BrownThree
variable {n : ℕ}

set_option maxHeartbeats 3000000 in
theorem extend_four (i : ℕ) (f : Tri) :
    extendFour (fourStep i f) = fullStep i (extendThree f) := by
  funext x y z w
  have b (u v : ℂ) : evenShift i u v = mixed i u v + powE i u + powE i v := by
    unfold mixed
    ring
  simp only [extendFour,extendThree,extendTwo,fourStep,fullStep,b,mixed_flip,
    sub_self,mul_zero,add_zero]
  ring

theorem extend_sum {α : Type} (s : Finset α) (a : α → Form) (r : α → ℂ)
    (x y z w : ℂ) :
    extendFour (fun i j k l => ∑ u ∈ s, r u * a u i j k l) x y z w =
    ∑ u ∈ s, r u * extendFour (a u) x y z w := by
  simp only [extendFour,extendThree,extendTwo,mul_add,mul_sub,sum_add_distrib,sum_sub_distrib]

#print axioms TasakaFour.EvenRows.extend_four
end
end TasakaFour.EvenRows
