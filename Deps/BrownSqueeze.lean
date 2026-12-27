import BrownInclude

namespace BrownThree
noncomputable section
open LinearMap Module

/-- Both dimension assertions follow from injectivity and the two
    unconditional dimension bounds. -/
theorem ordinary_of_injective {n : ℕ} (h : Function.Injective (bracket n)) :
    OrdinaryResults n := by
  have a := vp_lower n
  have b := inner_upper n
  have c := Submodule.finrank_mono (bracket_in_inner n)
  have d := finrank_range_of_inj h
  refine ⟨by omega,h,?_⟩
  exact (Submodule.eq_of_le_of_finrank_eq (bracket_in_inner n) (by omega)).symm

end
end BrownThree
