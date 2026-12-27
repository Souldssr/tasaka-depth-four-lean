import FourInjective
import FourImage

/-!
# Tasaka's injectivity conjecture in depth four

For every weight N, including empty weights, right multiplication by
E₄ N - 1 takes the restricted even period space in the first two
variables to the left kernel of E₄ N and is injective there.

Theorem 3.2 and the injectivity part of Conjecture 3.3 in
Dietze–Manai–Nöbel–Wagner, arXiv:1708.07210v2, at r = 4.
-/
namespace TasakaFour
noncomputable section
open LinearMap
variable {N : ℕ}

theorem maps_to_left_kernel {p : V N} (hp : OddPeriod p) :
    (E₄ N).vecMulLinear ((E₄ N - 1).vecMulLinear p) = 0 := by
  by_cases hN : ∃ n, N = 2*n+12
  · obtain ⟨k,rfl⟩ := hN
    apply compress_zero
    rw [odd_action,odd_sub_action]
    exact ((odd_period p).mp hp).image
  · have : IsEmpty (OddQuad N) := ⟨fun u => hN u.weight⟩
    exact Subsingleton.elim _ _

/-- The map (3.1) with the row and sign convention of Dietze et al. -/
def tasakaMap (N : ℕ) : W₄ N →ₗ[ℚ] ker (E₄ N).vecMulLinear :=
  ((E₄ N - 1).vecMulLinear.domRestrict (W₄ N)).codRestrict _
    (fun p => mem_ker.mpr (maps_to_left_kernel p.property))

theorem tasakaMap_apply (p : W₄ N) :
    (tasakaMap N p).val = (E₄ N - 1).vecMulLinear p.val := rfl

/-- The injectivity assertion. No bound, parity or positivity assumption on N. -/
theorem tasakaMap_injective (N : ℕ) : Function.Injective (tasakaMap N) := by
  intro p q e
  apply Subtype.ext
  exact tasaka_four_injOn N p.property q.property (congrArg Subtype.val e)

theorem ker_tasakaMap (N : ℕ) : ker (tasakaMap N) = ⊥ :=
  ker_eq_bot.mpr (tasakaMap_injective N)

theorem dim_le_left_kernel (N : ℕ) :
    Module.finrank ℚ (W₄ N) ≤ Module.finrank ℚ (ker (E₄ N).vecMulLinear) :=
  LinearMap.finrank_le_finrank_of_injective (tasakaMap_injective N)

#print TasakaFour.tasakaMap
#check TasakaFour.tasaka_all_weights
#check TasakaFour.tasakaMap_injective
#print axioms TasakaFour.Finite.all_checked
#print axioms TasakaFour.maps_to_left_kernel
#print axioms TasakaFour.tasakaMap_apply
#print axioms TasakaFour.tasakaMap_injective
#print axioms TasakaFour.ker_tasakaMap
#print axioms TasakaFour.dim_le_left_kernel

end
end TasakaFour
