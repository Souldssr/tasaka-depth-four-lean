import FourPrimitive
import TasakaFour

/-! # Exact criterion including the weights with no admissible tuples -/
namespace TasakaFour
noncomputable section
open LinearMap
variable {N n : ℕ}

theorem surj_row_iff (N : ℕ) : Function.Surjective (tasakaMap N) ↔
    ∀ r : V N, (E₄ N).vecMulLinear r = 0 →
      ∃ a : V N, OddPeriod a ∧ (E₄ N - 1).vecMulLinear a = r := by
  constructor
  · intro h r hr
    obtain ⟨a,ha⟩ := h ⟨r,hr⟩
    exact ⟨a.val,a.property,congrArg Subtype.val ha⟩
  · intro h r
    obtain ⟨a,ha,e⟩ := h r.val r.property
    exact ⟨⟨a,ha⟩,Subtype.ext e⟩

theorem surj_compressed (n : ℕ) : Function.Surjective (tasakaMap (2*n+12)) ↔
    Onto n := by
  rw [surj_row_iff]
  have restore (r : Rows n) : r ∘ (oddIndex n).symm ∘ oddIndex n = r := by
    funext u
    exact congrArg r ((oddIndex n).symm_apply_apply u)
  constructor
  · intro h r hr
    have hz : (E₄ (2*n+12)).vecMulLinear (r ∘ (oddIndex n).symm) = 0 := by
      apply compress_zero
      rw [odd_action,Function.comp_assoc,restore,hr]
    obtain ⟨a,ha,e⟩ := h _ hz
    refine ⟨_,(odd_period a).mp ha,?_⟩
    rw [← odd_sub_action,e,Function.comp_assoc,restore]
  · intro h r hr
    have hz : (Z n).vecMulLinear (r ∘ oddIndex n) = 0 := by
      rw [← odd_action,hr]
      rfl
    obtain ⟨a,ha,e⟩ := h _ hz
    refine ⟨a ∘ (oddIndex n).symm,(odd_period _).mpr ?_,?_⟩
    · rw [Function.comp_assoc,restore]
      exact ha
    · have eq := odd_sub_action (a ∘ (oddIndex n).symm)
      rw [Function.comp_assoc a,restore,e] at eq
      funext i
      obtain ⟨u,rfl⟩ := (oddIndex n).surjective i
      exact congrFun eq u

theorem surj_empty (hN : ¬ ∃ n, N = 2*n+12) : Function.Surjective (tasakaMap N) := by
  have : IsEmpty (OddQuad N) := ⟨fun u => hN u.weight⟩
  intro v
  exact ⟨0,Subtype.ext (Subsingleton.elim _ _)⟩

theorem surj_iff_primitive (N : ℕ) : Function.Surjective (tasakaMap N) ↔
    ∀ n, N = 2*n+12 → PrimitiveTest n := by
  constructor
  · rintro h n rfl
    exact (onto_iff_primitive n).mp ((surj_compressed n).mp h)
  · intro h
    by_cases e : ∃ n, N = 2*n+12
    · obtain ⟨n,rfl⟩ := e
      exact (surj_compressed n).mpr ((onto_iff_primitive n).mpr (h n rfl))
    · exact surj_empty e

theorem bijective_iff_primitive (N : ℕ) : Function.Bijective (tasakaMap N) ↔
    ∀ n, N = 2*n+12 → PrimitiveTest n :=
  ⟨fun f => (surj_iff_primitive N).mp f.2,
    fun h => ⟨tasakaMap_injective N,(surj_iff_primitive N).mpr h⟩⟩

#print axioms TasakaFour.bijective_iff_primitive
end
end TasakaFour
