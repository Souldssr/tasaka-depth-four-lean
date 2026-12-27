import FourEntries
import TasakaFour

/-!
# Final verification against the independent polynomial specification

The statement in FourStatement imports only mathlib. No assumptions
about period-polynomial dimensions or ranks enter the statement.
-/
namespace TasakaSpec
noncomputable section
open TasakaFour
variable {N : ℕ}

theorem action (r : S N → ℚ) :
    Matrix.vecMul r (E N) ∘ index N = (E₄ N).vecMulLinear (r ∘ index N) := by
  funext u
  simp only [Function.comp_apply, Matrix.vecMulLinear_apply, Matrix.vecMul, dotProduct]
  rw [← (index N).sum_comp (fun i => r i * E N i (index N u))]
  simp only [entry]

theorem imageRow_eq (P : Poly) :
    imageRow N P ∘ index N = (E₄ N - 1).vecMulLinear (coeffs P ∘ index N) := by
  have e := action (coeffs P : S N → ℚ)
  simp only [Matrix.vecMulLinear_apply] at e
  simp only [imageRow,Matrix.vecMulLinear_apply,Matrix.vecMul_sub,Matrix.vecMul_one]
  funext v
  exact congrArg (fun a => a - coeffs P (index N v)) (congrFun e v)

/-- The map defined using literal coefficient extraction lands in the left kernel. -/
theorem well_defined (P : Poly) (hp : P ∈ W N) :
    Matrix.vecMul (imageRow N P) (E N) = 0 := by
  have e := action (imageRow N P)
  rw [imageRow_eq,maps_to_left_kernel (period hp)] at e
  funext i
  obtain ⟨u,rfl⟩ := (index N).surjective i
  exact congrFun e u

/-- The polynomial statement of Tasaka injectivity at depth four. -/
theorem injective (N : ℕ) : Set.InjOn (imageRow N) (W N) := by
  intro P hp Q hq he
  apply coeffs_ext hp hq
  apply tasaka_four_injOn N (period hp) (period hq)
  rw [← imageRow_eq,← imageRow_eq,he]

theorem solved : Claim := fun N => ⟨well_defined,injective N⟩

#print TasakaSpec.W
#print TasakaSpec.ihara
#print TasakaSpec.E
#print TasakaSpec.imageRow
#print TasakaSpec.Claim
#check TasakaSpec.solved
#check TasakaFour.tasaka_all_weights
#check TasakaFour.tasakaMap_injective
#print axioms TasakaFour.Finite.all_checked
#print axioms TasakaFour.Finite.kernel_checked
#print axioms TasakaFour.Finite.vanish
#print axioms TasakaFour.middle_joint_zero
#print axioms TasakaFour.tasaka_four_kernel
#print axioms TasakaFour.tasaka_all_weights
#print axioms TasakaFour.maps_to_left_kernel
#print axioms TasakaFour.tasakaMap_apply
#print axioms TasakaFour.tasakaMap_injective
#print axioms TasakaFour.ker_tasakaMap
#print axioms TasakaFour.dim_le_left_kernel
#print axioms TasakaSpec.entry
#print axioms TasakaSpec.period
#print axioms TasakaSpec.imageRow_eq
#print axioms TasakaSpec.well_defined
#print axioms TasakaSpec.injective
#print axioms TasakaSpec.solved

end
end TasakaSpec
