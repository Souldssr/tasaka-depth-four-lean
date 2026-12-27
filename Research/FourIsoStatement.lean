import FourStatement

/-! # A statement of the depth-four isomorphism using only the polynomial definitions -/

namespace TasakaSpec
noncomputable section
open MvPolynomial Finset

/-- The original set of restricted polynomials, as a rational vector space. -/
def periodSpace (N : ℕ) : Submodule ℚ Poly where
  carrier := W N
  zero_mem' := by
    exact ⟨⟨0,by simp⟩,by simp⟩
  add_mem' := by
    rintro p q ⟨⟨a,rfl⟩,ha⟩ ⟨⟨b,rfl⟩,hb⟩
    constructor
    · exact ⟨a+b,by simp only [Pi.add_apply,map_add,sum_add_distrib]⟩
    · rw [map_add,map_add,add_sub_add_comm]
      exact congrArg₂ (· + ·) ha hb
  smul_mem' := by
    rintro r p ⟨⟨a,rfl⟩,ha⟩
    constructor
    · exact ⟨r • a,by simp only [Pi.smul_apply,map_smul,smul_sum]⟩
    · rw [map_smul,map_smul,← smul_sub,← ha]

def leftKernel (N : ℕ) := LinearMap.ker (E N).vecMulLinear

/-- Unique polynomial preimage of every row in the left kernel. -/
def IsomorphismAt (N : ℕ) : Prop :=
  (∀ P ∈ W N, Matrix.vecMul (imageRow N P) (E N) = 0) ∧
  ∀ v : S N → ℚ, Matrix.vecMul v (E N) = 0 →
    ∃! P : Poly, P ∈ W N ∧ imageRow N P = v

def IsomorphismClaim : Prop := ∀ N : ℕ, IsomorphismAt N

/-- A linear equivalence whose underlying map is exactly equation (3.1). -/
def LinearClaim : Prop :=
  ∀ N : ℕ, ∃ e : periodSpace N ≃ₗ[ℚ] leftKernel N,
    ∀ P : periodSpace N, (e P).val = imageRow N P.val

end
end TasakaSpec
