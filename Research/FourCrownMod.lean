import FourCrownProbe
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.LinearAlgebra.Matrix.Nondegenerate

/-! A finite family of tests can rule out a whole sequence of homogeneous
polynomials. Only the exponent of the common quadratic is reduced. The
coefficients of the linear combination remain arbitrary complex numbers. -/
namespace TasakaFour.EvenRows.Graph.EdgeOrder
noncomputable section
open Finset BrownThree
variable {f g : Tri}

namespace Probe

variable {p s : ℕ}

theorem exponent (hp : p.Prime) (m : ℕ) :
    ∃ l < p, ∀ x : ZMod p, x^m = x^l := by
  have : Fact p.Prime := ⟨hp⟩
  have h := hp.two_le
  cases m with
  | zero => exact ⟨0,by omega,fun _ => rfl⟩
  | succ m =>
    have le := Nat.mod_lt m (show 0 < p-1 by omega)
    refine ⟨m%(p-1)+1,by omega,fun x => ?_⟩
    by_cases z : x = 0
    · simp [z]
    rw [pow_succ,pow_succ]
    conv_lhs => lhs; arg 2; rw [← Nat.mod_add_div m (p-1)]
    rw [pow_add,pow_mul,ZMod.pow_card_sub_one_eq_one z,one_pow,mul_one]

def block (m : ℕ) (r : Fin s → Mode) (z : Fin s → Point) :
    Matrix (Fin s) (Fin s) ℤ := Matrix.of fun i j => entry m (r j) (z i)

theorem lift_rank (hp : p.Prime) (r : Fin s → Mode) (z : Fin s → Point)
    (cert : ∀ l < p, ∃ W : Matrix (Fin s) (Fin s) ℤ,
      (block l r z * W).map (Int.castRingHom (ZMod p)) = 1) (m : ℕ) :
    ((block m r z).map (Int.castRingHom ℂ)).det ≠ 0 := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨l,hl,e⟩ := exponent hp m
  obtain ⟨W,hW⟩ := cert l hl
  have a : (block m r z).map (Int.castRingHom (ZMod p)) =
      (block l r z).map (Int.castRingHom (ZMod p)) := by
    ext i j
    have h : source (K:=ZMod p) m (r j) = source l (r j) := by
      funext t x y
      simp only [source,wave,e]
    change (entry m (r j) (z i) : ZMod p) = (entry l (r j) (z i) : ZMod p)
    rw [cast_entry,cast_entry,h]
  rw [Matrix.map_mul,← a] at hW
  have b := congrArg Matrix.det hW
  rw [Matrix.det_mul,Matrix.det_one] at b
  have nz : (block m r z).det ≠ 0 := by
    intro h
    rw [← RingHom.mapMatrix_apply,← RingHom.map_det,h,map_zero,zero_mul] at b
    exact zero_ne_one b
  rw [← RingHom.mapMatrix_apply,← RingHom.map_det]
  change ((block m r z).det : ℂ) ≠ 0
  exact_mod_cast nz

theorem eliminate (hp : p.Prime) (r : Fin s → Mode) (z : Fin s → Point)
    (cert : ∀ l < p, ∃ W : Matrix (Fin s) (Fin s) ℤ,
      (block l r z * W).map (Int.castRingHom (ZMod p)) = 1) (m : ℕ) (a : Fin s → ℂ)
    (h : ∀ b c d, test (dress (expansion m r a)) b c d = 0) : a = 0 := by
  apply Matrix.eq_zero_of_mulVec_eq_zero (lift_rank hp r z cert m)
  funext i
  change (∑ j, (entry m (r j) (z i) : ℂ) * a j) = 0
  simp only [cast_entry,← test_sum,h]

#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.eliminate
end Probe

end
end TasakaFour.EvenRows.Graph.EdgeOrder
