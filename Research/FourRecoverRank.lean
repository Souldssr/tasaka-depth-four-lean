import FourRecover

/-! # Exact reduction of the kernel to the last difference -/
namespace TasakaFour.Column.Recovery
noncomputable section
open Finset LinearMap
variable {n : ℕ} {p q : Rows n}
open Module

def toDiff (n : ℕ) : ker (Z n).mulVecLin →ₗ[ℚ] ker (check n) :=
  ((back n).domRestrict (ker (Z n).mulVecLin)).codRestrict _ fun q =>
    mem_ker.mpr ((check_iff _).mpr ⟨q.val,vanishes_iff.mpr (mem_ker.mp q.property),rfl⟩)

theorem toDiff_bijective (n : ℕ) : Function.Bijective (toDiff n) := by
  constructor
  · intro p q e
    have g : back n p.val = back n q.val := congrArg Subtype.val e
    have a := congrArg (rebuild n) g
    rw [rebuild_back (vanishes_iff.mpr (mem_ker.mp p.property)),
        rebuild_back (vanishes_iff.mpr (mem_ker.mp q.property))] at a
    exact Subtype.ext a
  · intro r
    obtain ⟨q,hq,e⟩ := (check_iff r.val).mp (mem_ker.mp r.property)
    exact ⟨⟨q,mem_ker.mpr (vanishes_iff.mp hq)⟩,Subtype.ext e⟩

def diffEquiv (n : ℕ) : ker (Z n).mulVecLin ≃ₗ[ℚ] ker (check n) :=
  LinearEquiv.ofBijective _ (toDiff_bijective n)

theorem recovery_iff (n : ℕ) :
    TasakaSpec.IsomorphismAt (2*n+12) ↔ finrank ℚ (ker (check n)) ≤ countOOS n := by
  rw [← (diffEquiv n).finrank_eq,isomorphism_iff_rank]
  have d := finrank_range_add_finrank_ker (Z n).mulVecLin
  rw [finrank_pi,card_Quad] at d
  have h := upper_bound n
  unfold Matrix.rank at *
  omega

#print axioms TasakaFour.Column.Recovery.toDiff_bijective
#print axioms TasakaFour.Column.Recovery.recovery_iff

end
end TasakaFour.Column.Recovery
