import FourIsoCriterion

/-! # Rank criterion with an explicit, finite count of period polynomials -/
namespace TasakaFour
noncomputable section
open Finset LinearMap Module BrownThree
variable {n : ℕ}

/-- The coefficient of O² S at weight 2n+12. -/
def countOOS (n : ℕ) : ℕ := ∑ i : Head n, countOS (n-i.val)

def halfEquiv (n : ℕ) : W₄ (2*n+12) ≃ₗ[ℚ] ker (X n).vecMulLinear where
  toFun a := ⟨halfTurn n (a.val ∘ oddIndex n),by
    rw [mem_ker,← half_first,first_zero_iff.mpr ((odd_period a.val).mp a.property),map_zero]⟩
  invFun b := ⟨halfTurn n b.val ∘ (oddIndex n).symm,by
    rw [mem_W₄,odd_period,Function.comp_assoc,Equiv.symm_comp_self,Function.comp_id]
    apply first_zero_iff.mp
    apply (show Function.LeftInverse (halfTurn n) (halfTurn n) from fun r => half_half r).injective
    rw [half_first,half_half,mem_ker.mp b.property,map_zero]⟩
  left_inv a := by
    apply Subtype.ext
    funext i
    exact congrArg a.val ((oddIndex n).apply_symm_apply i)
  right_inv b := by
    apply Subtype.ext
    change halfTurn n ((halfTurn n b.val ∘ (oddIndex n).symm) ∘ oddIndex n) = b.val
    rw [Function.comp_assoc,Equiv.symm_comp_self,Function.comp_id,half_half]
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def sections (n : ℕ) :
    ker (X n).vecMulLinear →ₗ[ℚ] ((i : Head n) → vp (n-i.val)) where
  toFun a i := ⟨sectionAt a.val i,by
    rw [← Tasaka.ker_U,mem_ker,← X_slice,mem_ker.mp a.property]
    rfl⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem sections_bijective (n : ℕ) : Function.Bijective (sections n) := by
  constructor
  · intro p q e
    exact Subtype.ext (section_ext fun i => congrArg Subtype.val (congrFun e i))
  · intro t
    obtain ⟨r,hr⟩ := assemble (n := n) (fun i => (t i).val)
    have e : (X n).vecMulLinear r = 0 := by
      apply section_ext
      intro i
      have h : (U (n-i.val)).vecMulLinear (t i).val = 0 := by
        rw [← mem_ker,Tasaka.ker_U]
        exact (t i).property
      rw [X_slice,hr,h]
      rfl
    exact ⟨⟨r,e⟩,funext fun i => Subtype.ext (hr i)⟩

theorem dim_W₄ (n : ℕ) : finrank ℚ (W₄ (2*n+12)) = countOOS n := by
  rw [(halfEquiv n).finrank_eq,
    (LinearEquiv.ofBijective (sections n) (sections_bijective n)).finrank_eq,
    finrank_pi_fintype,countOOS]
  simp only [period_dimension]

theorem card_Quad (n : ℕ) : Fintype.card (Quad n) = (n+3).choose 3 := by
  rw [← Fintype.card_congr (blocks n),Fintype.card_sigma]
  have h (k : ℕ) : Fintype.card (Idx k) = (k+2).choose 2 := by
    rw [← count_triples,finrank_pi]
  simp only [h,Head]
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Fin.sum_univ_succ]
    simp only [Fin.val_zero, Nat.sub_zero, Fin.val_succ,Nat.succ_sub_succ_eq_sub, ih]
    exact (Nat.choose_succ_succ (n+3) 2).symm

def kernelEquiv (n : ℕ) :
    ker (E₄ (2*n+12)).vecMulLinear ≃ₗ[ℚ] ker (Z n).vecMulLinear where
  toFun r := ⟨r.val ∘ oddIndex n,by
    rw [mem_ker,← odd_action,mem_ker.mp r.property]
    rfl⟩
  invFun r := ⟨r.val ∘ (oddIndex n).symm,by
    apply compress_zero
    rw [odd_action,Function.comp_assoc,Equiv.symm_comp_self,Function.comp_id,mem_ker.mp r.property]⟩
  left_inv r := by
    apply Subtype.ext
    funext i
    exact congrArg r.val ((oddIndex n).apply_symm_apply i)
  right_inv r := by
    apply Subtype.ext
    funext i
    exact congrArg r.val ((oddIndex n).symm_apply_apply i)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem rank_null (n : ℕ) :
    (Z n).rank + finrank ℚ (ker (E₄ (2*n+12)).vecMulLinear) = (n+3).choose 3 := by
  rw [(kernelEquiv n).finrank_eq,← Matrix.rank_transpose,Matrix.rank,
    Matrix.mulVecLin_transpose,finrank_range_add_finrank_ker,finrank_pi,card_Quad]

theorem upper_bound (n : ℕ) : (Z n).rank + countOOS n ≤ (n+3).choose 3 := by
  rw [← dim_W₄,← rank_null]
  exact Nat.add_le_add_left (dim_le_left_kernel _) _

theorem surjective_of_rank (h : (n+3).choose 3 ≤ (Z n).rank + countOOS n) :
    Function.Surjective (tasakaMap (2*n+12)) := by
  rw [← range_eq_top]
  apply Submodule.eq_of_le_of_finrank_le le_top
  rw [finrank_range_of_inj (tasakaMap_injective _),finrank_top,dim_W₄]
  rw [← rank_null] at h
  exact Nat.le_of_add_le_add_left h

theorem isomorphism_iff_rank (n : ℕ) :
    TasakaSpec.IsomorphismAt (2*n+12) ↔ (Z n).rank + countOOS n = (n+3).choose 3 := by
  rw [TasakaSpec.iso_iff_surj,TasakaSpec.polyMap_surj_iff]
  constructor
  · intro h
    have e := (LinearEquiv.ofBijective (tasakaMap (2*n+12))
      ⟨tasakaMap_injective _,h⟩).finrank_eq
    rw [← dim_W₄,e,rank_null]
  · exact fun h => surjective_of_rank h.ge

#print axioms TasakaFour.isomorphism_iff_rank
end
end TasakaFour
