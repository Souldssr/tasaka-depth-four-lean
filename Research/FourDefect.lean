import FourPairTrace

/-! # Equality of the rank defects of the four-letter tests

The spaces on the right of the dimension formulas are unconditional.
In particular they also measure an arbitrary excess kernel.
-/
namespace TasakaFour
noncomputable section
open LinearMap Module
variable {n : ℕ}

def lieKernel (n : ℕ) := lieSpace n ⊓ ker (C₄ n)
def lieMap (n : ℕ) : lieSpace n →ₗ[ℚ] Rows n :=
  (C₄ n).comp (lieSpace n).subtype
def lieRank (n : ℕ) := finrank ℚ (range (lieMap n))

private def lieKernelEquiv (n : ℕ) : ker (lieMap n) ≃ₗ[ℚ] lieKernel n where
  toFun r := ⟨r.val.val,r.val.property,r.property⟩
  invFun r := ⟨⟨r.val,r.property.1⟩,r.property.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem lie_rank_null (n : ℕ) :
    lieRank n + finrank ℚ (lieKernel n) = finrank ℚ (lieSpace n) := by
  rw [← (lieKernelEquiv n).finrank_eq]
  exact finrank_range_add_finrank_ker (lieMap n)

theorem split_lie (n : ℕ) :
    ker (C₄ n) = lieKernel n ⊔ relations n := by
  apply le_antisymm _ (sup_le (inf_le_right) (relations_le n))
  intro r hr
  have hm := dynkin_mod (mem_ker.mp hr)
  have h₁ : dynkin r ∈ lieKernel n := by
    refine ⟨dynkin_primitive r,?_⟩
    have h := mem_ker.mp (relations_le n hm)
    rw [map_sub,map_smul,mem_ker.mp hr,smul_zero,zero_sub,neg_eq_zero] at h
    exact h
  have h₂ : (4:ℚ) • r ∈ lieKernel n ⊔ relations n :=
    Submodule.mem_sup.mpr ⟨dynkin r,h₁,_,hm,by abel⟩
  have h₃ := (lieKernel n ⊔ relations n).smul_mem (4⁻¹:ℚ) h₂
  rwa [inv_smul_smul₀ (by norm_num : (4:ℚ) ≠ 0)] at h₃

theorem ker_lie_defect (n : ℕ) :
    finrank ℚ (ker (C₄ n)) + finrank ℚ (lieRelations n) =
      finrank ℚ (lieKernel n) + finrank ℚ (relations n) := by
  have h : lieKernel n ⊓ relations n = lieRelations n := by
    rw [lieKernel,lieRelations,inf_assoc,inf_eq_right.mpr (relations_le n)]
  rw [split_lie,← h,Submodule.finrank_sup_add_finrank_inf_eq]

namespace Defect

def combine (n : ℕ) : (firstSpace n × ker (C₄ n)) →ₗ[ℚ] Rows n where
  toFun t := (Z n - 1).vecMulLinear t.1.val - C₃tail n t.2.val
  map_add' x y := by
    simp only [Prod.fst_add,Prod.snd_add,Submodule.coe_add,map_add]
    abel
  map_smul' c x := by simp [smul_sub]

theorem combine_range (n : ℕ) :
    range (combine n) = ker (Z n).vecMulLinear := by
  ext v
  constructor
  · rintro ⟨⟨a,w⟩,rfl⟩
    change (Z n).vecMulLinear ((Z n-1).vecMulLinear a.val - C₃tail n w.val) = 0
    rw [map_sub,(first_zero_iff.mp a.property).image,show (Z n).vecMulLinear (C₃tail n w.val) = 0
      from w.property,sub_zero]
  · intro h
    obtain ⟨a,w,ha,hw,e⟩ := reduce_Z (mem_ker.mp h)
    refine ⟨(⟨a,first_zero_iff.mpr ha⟩,⟨-w,mem_ker.mpr (by rw [map_neg,hw,neg_zero])⟩),?_⟩
    change (Z n-1).vecMulLinear a - C₃tail n (-w) = v
    rw [map_neg,sub_neg_eq_add,← e]

def forget (n : ℕ) : ker (combine n) →ₗ[ℚ] relations n where
  toFun t := ⟨t.val.2.val,relations_iff_image.mpr
    ⟨t.val.1.val,first_zero_iff.mp t.val.1.property,(sub_eq_zero.mp (mem_ker.mp t.property)).symm⟩⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem forget_bijective (n : ℕ) : Function.Bijective (forget n) := by
  constructor
  · intro x y h
    have hw : x.val.2.val = y.val.2.val := congrArg (fun z : relations n => z.val) h
    have ha : x.val.1.val = y.val.1.val := by
      have hx : (Z n-1).vecMulLinear x.val.1.val = C₃tail n x.val.2.val :=
        sub_eq_zero.mp (mem_ker.mp x.property)
      have hy : (Z n-1).vecMulLinear y.val.1.val = C₃tail n y.val.2.val :=
        sub_eq_zero.mp (mem_ker.mp y.property)
      apply sub_eq_zero.mp
      apply front_kernel
      · rw [sub_eq_add_neg]
        exact front_add (first_zero_iff.mp x.val.1.property) (front_neg (first_zero_iff.mp y.val.1.property))
      · rw [map_sub,hx,hy,hw,sub_self]
    exact Subtype.ext (Prod.ext (Subtype.ext ha) (Subtype.ext hw))
  · intro w
    obtain ⟨a,ha,e⟩ := relations_iff_image.mp w.property
    refine ⟨⟨(⟨a,first_zero_iff.mpr ha⟩,⟨w.val,relations_le n w.property⟩),?_⟩,rfl⟩
    exact sub_eq_zero.mpr e.symm

end Defect
open Defect in
theorem ker_defect (n : ℕ) :
    finrank ℚ (ker (Z n).vecMulLinear) + finrank ℚ (relations n) =
      countOOS n + finrank ℚ (ker (C₄ n)) := by
  have e := finrank_range_add_finrank_ker (combine n)
  rw [combine_range,(LinearEquiv.ofBijective _ (forget_bijective n)).finrank_eq,
    Module.finrank_prod,dim_firstSpace] at e
  exact e

/-- The rank of Z differs from that of the commutator part by an explicit number. -/
theorem rank_defect (n : ℕ) :
    4 * (Z n).rank + 2 * (countSqr n + countDiag n) =
      4 * lieRank n + 3 * (n+3).choose 3 + countPal n := by
  have he := rank_null n
  rw [(kernelEquiv n).finrank_eq] at he
  have := ker_defect n
  have := ker_lie_defect n
  have := lie_rank_null n
  have := dim_lieSpace n
  have := dim_lieRelations n
  omega

/-- This lower bound involves only the image of the simultaneous unshuffle kernel. -/
def LieLower (n : ℕ) : Prop :=
  (n+3).choose 3 + 2 * (countSqr n + countDiag n) ≤
    4 * (lieRank n + countOOS n) + countPal n

theorem lower_iff_iso (n : ℕ) : LieLower n ↔ TasakaSpec.IsomorphismAt (2*n+12) := by
  rw [isomorphism_iff_rank,LieLower]
  have := upper_bound n
  have := rank_defect n
  omega

theorem lie_upper (n : ℕ) :
    4 * (lieRank n + countOOS n) + countPal n ≤
      (n+3).choose 3 + 2 * (countSqr n + countDiag n) := by
  have := upper_bound n
  have := rank_defect n
  omega

theorem global_iff_lie_lower : TasakaSpec.IsomorphismClaim ↔ ∀ n, LieLower n := by
  constructor
  · exact fun h n => (lower_iff_iso n).mpr (h _)
  · intro h N
    apply (TasakaSpec.iso_iff_primitive N).mpr
    intro n hn
    subst N
    exact (TasakaSpec.iso_iff_primitive _).mp ((lower_iff_iso n).mp (h n)) n rfl

#print axioms TasakaFour.rank_defect
#print axioms TasakaFour.global_iff_lie_lower
end
end TasakaFour
