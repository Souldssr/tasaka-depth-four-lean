import FourLayerShift

/-! A relation at the origin without any vanishing hypothesis.
The first nonzero test coefficient includes both the linear and cubic shifts. -/
namespace TasakaFour.EvenRows.Graph.EdgeOrder
noncomputable section
open Finset BrownThree Polynomial
variable {f g : Tri}

namespace Probe
namespace Elimination
open Drift
variable {q r m j : ℕ}

namespace Layer
variable {k n a b i : ℕ}

def move8 (a b c x y p z : ℂ) :=
  (x+y)*pairMove a b c (x-y) p z + (x-y)*pairMove a b c (x+y) p z

set_option maxHeartbeats 1000000 in
theorem sample (a b c : ℂ) :
    move8 a b c 1 0 0 2 + move8 a b c 2 0 0 1 - move8 a b c 1 0 1 2 +
      move8 a b c 2 0 1 2 + move8 a b c 1 2 0 1 - move8 a b c 1 2 0 2 =
      1152*(b-a)+288*c := by
  unfold move8 pairMove move rim
  ring

theorem sample_read (p : Grade k g) (e : 1 ≤ k) :
    extract (2*k+6) (fun d => test (dress g) 1 2 d) =
      1152*(right k g-left k g)+288*cubic k g := by
  simp only [test,eight,read_plus,read_minus,read_mul,pair_read p e]
  exact sample _ _ _

theorem first_relation (p : Grade k g) (h : Residue g) (e : 1 ≤ k) :
    6*(entry g 0 1 - entry g 1 0) =
      (4*(k:ℂ)^2+7*k+24)*entry g 0 0 := by
  have z : (fun d => test (dress g) 1 2 d) = 0 := by
    funext d
    rw [test_eq,h.sum,mul_zero]
    rfl
  have v := sample_read p e
  rw [z,map_zero] at v
  have n : ((2:ℂ)*k+7) ≠ 0 := by
    exact_mod_cast (show 2*k+7 ≠ 0 by omega)
  apply mul_left_cancel₀ (mul_ne_zero (by norm_num : (192:ℂ) ≠ 0) n)
  unfold left right cubic at v
  linear_combination v

theorem constant_iff (p : Grade k g) (h : Residue g) (e : 1 ≤ k) :
    entry g 0 0 = 0 ↔ entry g 0 1 = entry g 1 0 := by
  have v := first_relation p h e
  have n : (4*(k:ℂ)^2+7*k+24) ≠ 0 := by
    exact_mod_cast (show 4*k^2+7*k+24 ≠ 0 by omega)
  constructor
  · intro z
    rw [z,mul_zero] at v
    exact sub_eq_zero.mp ((mul_eq_zero.mp v).resolve_left (by norm_num))
  intro z
  rw [z,sub_self,mul_zero] at v
  exact (mul_eq_zero.mp v.symm).resolve_left n

#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.Elimination.Layer.sample_read
#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.Elimination.Layer.first_relation
#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.Elimination.Layer.constant_iff
end Layer
end Elimination
end Probe

end
end TasakaFour.EvenRows.Graph.EdgeOrder
