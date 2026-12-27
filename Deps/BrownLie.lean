import BrownBound
import BrownSort

/- Symmetrization, reversal, and the Lie subspace of the tensor cube. -/
namespace BrownThree
noncomputable section
open LinearMap Module
variable {n : ℕ}

def frontMirror (n : ℕ) : front n ≃ₗ[ℚ] invariant (mirror n) where
  toFun r := ⟨r.val ∘ back n,fun u => r.property (back n u)⟩
  invFun r := ⟨r.val ∘ back n,fun u => r.property (back n u)⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def frontBack (n : ℕ) : front n ≃ₗ[ℚ] invariant (back n) where
  toFun r := ⟨r.val ∘ mirror n,fun u => r.property (mirror n u)⟩
  invFun r := ⟨r.val ∘ mirror n,fun u => r.property (mirror n u)⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem lie_mirror (n : ℕ) : lie n ≤ invariant (mirror n) := by
  intro r hr u
  have e : ∀ v, r v + r (exchange n v) + r (rotate n v) = 0 :=
    fun v => congrFun (show delta n r = 0 from hr) v
  have h : r (mirror n u) + r (rotate n u) + r (exchange n u) = 0 := e (mirror n u)
  linear_combination e u - h

theorem delta_mirror (n : ℕ) :
    range ((delta n).domRestrict (invariant (mirror n))) = symmetric n := by
  apply le_antisymm
  · rintro _ ⟨⟨r,hr⟩,rfl⟩
    have h : ∀ v, r v = r (mirror n v) := hr
    constructor
    · intro u
      change r u + r (exchange n u) + r (rotate n u) =
        r (exchange n u) + r u + r (mirror n (rotate n u))
      rw [← h]
      ring
    · intro u
      change r u + r (exchange n u) + r (rotate n u) =
        r (mirror n (rotate n u)) + r (mirror n (exchange n u)) + r (mirror n u)
      rw [← h,← h,← h]
      ring
  · intro r hr
    have a : ∀ v, r v = r (exchange n v) := hr.1
    have b : ∀ v, r v = r (back n v) := hr.2
    have m : r ∈ invariant (mirror n) :=
      fun v => (a v).trans ((b (exchange n v)).trans (a (rotate n v)))
    refine ⟨⟨(3:ℚ)⁻¹ • r,(invariant (mirror n)).smul_mem _ m⟩,?_⟩
    change delta n ((3:ℚ)⁻¹ • r) = r
    rw [map_smul]
    funext u
    have t : r u = r (rotate n u) := (a u).trans (b (exchange n u))
    change (3:ℚ)⁻¹ * (r u + r (exchange n u) + r (rotate n u)) = r u
    rw [← t,← a u]
    ring

theorem lie_dim (n : ℕ) : countSym n + finrank ℚ (lie n) = countFront n := by
  have h := ((delta n).domRestrict (invariant (mirror n))).finrank_range_add_finrank_ker
  rw [delta_mirror,symmetric_dim,restrict_nullity,← lie,inf_eq_left.mpr (lie_mirror n),
    ← (frontMirror n).finrank_eq,front_dim] at h
  exact h

theorem inner_upper (n : ℕ) : finrank ℚ (inner n) ≤ countOS n := by
  have a := Y_lower n
  rw [front_dim,symmetric_dim] at a
  have b := Y_nullity n
  have c := lie_dim n
  have d := count_depth_three n
  omega

def symTail (n : ℕ) : Coeff n →ₗ[ℚ] Coeff n where
  toFun r u := r u + r (back n u)
  map_add' _ _ := by funext u; simp only [Pi.add_apply]; ring
  map_smul' _ _ := by funext u; simp only [Pi.smul_apply,smul_add,RingHom.id_apply]

def skewTail (n : ℕ) := ker (symTail n)

theorem symTail_range (n : ℕ) : range (symTail n) = invariant (back n) := by
  apply le_antisymm
  · rintro _ ⟨r,rfl⟩ u
    exact add_comm (r u) (r (back n u))
  · intro r hr
    refine ⟨(2:ℚ)⁻¹ • r,?_⟩
    rw [map_smul]
    funext u
    change (2:ℚ)⁻¹ * (r u + r (back n u)) = r u
    rw [← hr u]
    ring

theorem skewTail_dim (n : ℕ) : finrank ℚ (skewTail n) = countTests n + countOS n := by
  have h := (symTail n).finrank_range_add_finrank_ker
  rw [symTail_range,← (frontBack n).finrank_eq,front_dim,← skewTail,count_triples,
    count_relation] at h
  omega

end
end BrownThree
