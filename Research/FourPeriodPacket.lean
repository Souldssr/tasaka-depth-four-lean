import FourPeriodCore

/-! # Retaining just the endpoint and the interior period component -/
namespace TasakaFour.Column.Recovery
noncomputable section
open Finset LinearMap
variable {n : ℕ} {q : Rows n}
open FaceConditions
variable {s m : ℕ} {F : Triple.Form}
open Module Moments
variable {r : ℕ} {f : Slice}

abbrev Packet (r : ℕ) := ℚ × ker (pairRows (r-2)).vecMulLinear

def coreMap (r : ℕ) : Slice →ₗ[ℚ] (Head r → ℚ) where
  toFun := core r
  map_add' u v := by
    funext i
    simp only [core,reflectPair,halves,Pi.add_apply]
    ring
  map_smul' a u := by
    funext i
    simp only [core,reflectPair,halves,Pi.smul_apply,RingHom.id_apply,smul_eq_mul]
    ring

def stamp (r : ℕ) : Slice →ₗ[ℚ] Packet r :=
  let p := ker (pairRows (r-2)).vecMulLinear
  ((LinearMap.proj 0 : (ℕ → ℚ) →ₗ[ℚ] ℚ).comp (LinearMap.proj r : Slice →ₗ[ℚ] (ℕ → ℚ))).prod
    (p.subtype.leftInverse.comp (coreMap (r-2)))

theorem packet_dim (r : ℕ) : finrank ℚ (Packet r) = 1 + periodDim (r-2) := by
  rw [Module.finrank_prod,Module.finrank_self,periodDim]

theorem stamp_zero (h : ∀ i j, f i j = -f j i)
    (e : ∀ i j, bin (i+1) i * lowerSum f (j+1) i =
      bin (j+1) j * lowerSum f (i+1) j)
    (z : stamp r f = 0) (i j : ℕ) (t : i+j=r) : f i j = 0 := by
  have a : f r 0 = 0 := congrArg Prod.fst z
  have b : f 0 r = 0 := by rw [h,a,neg_zero]
  rcases i with _|i
  · rwa [show j=r by omega]
  rcases j with _|j
  · rwa [show i+1=r by omega]
  obtain ⟨l,rfl⟩ : ∃ l, r=l+2 := ⟨i+j,by omega⟩
  let p := ker (pairRows l).vecMulLinear
  have c : p.subtype.leftInverse (core l f) = 0 := congrArg Prod.snd z
  have v : core l f = 0 := by
    let w : p := ⟨core l f,core_mem h e b⟩
    have s : w = 0 := (leftInverse_apply_of_inj p.ker_subtype w).symm.trans c
    exact congrArg Subtype.val s
  have x := congrFun v ⟨i,by omega⟩
  change reflectPair (halves f) (i+1) (l-i+1) = 0 at x
  rw [reflectPair,show l-i=j by omega,halves_eq h] at x
  exact (div_eq_zero_iff.mp x).resolve_right (mul_ne_zero (scale_ne _) (scale_ne _))

#print axioms TasakaFour.Column.Recovery.stamp_zero
#print axioms TasakaFour.Column.Recovery.packet_dim


end
end TasakaFour.Column.Recovery
