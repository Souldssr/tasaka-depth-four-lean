import FourEnds
import FourDefect

/-! # The action of a pair bracket involving the letter of weight three -/
namespace TasakaFour
noncomputable section
open Slots Finset LinearMap BrownThree
variable {n i j : ℕ}

namespace ThreePair

private theorem zero_transport (r : Rows n) (h : ∀ u, u.a ≠ 0 → r u = 0)
    (v : Quad n) :
    (Z n).vecMulLinear r v = r ((push4 n).symm v) := by
  change ∑ u, r u * Z n u v = _
  calc
    _ = ∑ u, r u * (if push4 n u = v then 1 else 0) := by
        apply sum_congr rfl
        intro u _
        by_cases e : u.a = 0
        · rw [Z_first _ _ e]
        · rw [h u e,zero_mul,zero_mul]
    _ = _ := by simp [← (push4 n).eq_symm_apply]

private theorem zero_transport_Y (r : Rows n) (h : ∀ u, u.b ≠ 0 → r u = 0)
    (v : Quad n) :
    (Y n).vecMulLinear r v = r ((tailCycle n).symm v) := by
  change ∑ u, r u * Y n u v = _
  calc
    _ = ∑ u, r u * (if tailCycle n u = v then 1 else 0) := by
        apply sum_congr rfl
        intro u _
        by_cases e : u.b = 0
        · rw [Y_second _ _ e]
        · rw [h u e,zero_mul,zero_mul]
    _ = _ := by simp [← (tailCycle n).eq_symm_apply]

private theorem local_difference (u v : Quad n) (e : u.b = 0) :
    Z n (tailCycle n u) v - Y n (flip n u) ((push4 n).symm v) =
      if v.a = u.c ∧ v.b = u.d then beta u.a v.c v.d else 0 := by
  have h : tailCycle n u = v ↔ flip n u = (push4 n).symm v := by
    rw [Equiv.eq_symm_apply]
    rfl
  simp only [Z,Y,Matrix.of_apply,h]
  simp only [tailCycle,flip,push4,Equiv.coe_fn_mk,
    Equiv.coe_fn_symm_mk,e, and_comm]
  ring

theorem transport (r : Rows n) (h : ∀ u, u.b ≠ 0 → r u = 0) (v : Quad n) :
    (Z n).vecMulLinear ((Y n).vecMulLinear (r - A n r)) v =
      ∑ u, r u * (if v.a = u.c ∧ v.b = u.d then beta u.a v.c v.d else 0) := by
  have ha : ∀ u : Quad n, u.a ≠ 0 → (Y n).vecMulLinear (A n r) u = 0 := by
    intro u hu
    change ∑ t, r (flip n t) * Y n t u = 0
    apply sum_eq_zero
    intro t _
    by_cases e : t.a = 0
    · have ne : t ≠ u := fun q => hu ((congrArg Quad.a q).symm.trans e)
      simp [Y,e,ne,hu]
    · rw [h _ e,zero_mul]
  rw [map_sub,map_sub,Pi.sub_apply,zero_transport _ ha]
  change (∑ u, (Y n).vecMulLinear r u * Z n u v) -
    (∑ u, r (flip n u) * Y n u ((push4 n).symm v)) = _
  rw [← (tailCycle n).sum_comp (fun u => (Y n).vecMulLinear r u * Z n u v),
    ← (flip n).sum_comp (fun u => r (flip n u) * Y n u ((push4 n).symm v)), ← sum_sub_distrib]
  apply sum_congr rfl
  intro u _
  rw [zero_transport_Y _ h,Equiv.symm_apply_apply,show flip n (flip n u) = u from rfl,
    ← mul_sub]
  by_cases e : u.b = 0
  · rw [local_difference _ _ e]
  · rw [h u e,zero_mul,zero_mul]

end ThreePair
end
end TasakaFour
