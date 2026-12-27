import TasakaFour

/-!
# Extracting a preimage in the last three positions

The (1,3)-unshuffle of an insertion has no terms obtained by deleting
one of the two newly split letters. Their coefficients cancel. This
gives an explicit lift, before imposing the period equation.
-/

namespace TasakaFour
noncomputable section
open Finset LinearMap Slots
variable {n : ℕ}

def lastTwo (n : ℕ) : Module.End ℚ (Rows n) :=
  perm (push3 n) + perm (push4 n)

def other (n : ℕ) : Module.End ℚ (Rows n) :=
  A n + lastTwo n

def cut (n : ℕ) : Module.End ℚ (Rows n) :=
  LinearMap.id + other n

theorem cut_apply (r : Rows n) (u : Quad n) :
    cut n r u = r u + (r (flip n u) + (r (push3 n u) + r (push4 n u))) := rfl

private theorem ite_neg (p : Prop) [Decidable p] (v : ℚ) :
    (if p then -v else 0) = -(if p then v else 0) := by split <;> simp

private theorem beta_flip (u v w : ℕ) :
    BrownThree.beta u v w = -BrownThree.beta u w v := by
  simp only [BrownThree.beta,neg_sub]

private theorem split_row (u v : Quad n) :
    Z n u v + (Z n u (flip n v) + (Z n u (push3 n v) + Z n u (push4 n v))) =
    (if u = v then 1 else 0) +
    (Y n ((flip n).symm u) v +
      (Y n ((push3 n).symm u) v + Y n ((push4 n).symm u) v)) := by
  simp only [Y,Z,Matrix.of_apply,Equiv.symm_apply_eq]
  dsimp only [flip,push3,push4,Equiv.coe_fn_mk,Equiv.coe_fn_symm_mk]
  simp only [beta_flip u.a v.b v.a, beta_flip u.a v.c v.a, beta_flip u.a v.d v.a,ite_neg,and_comm]
  ring!

private theorem shift (r : Rows n) (e : Quad n ≃ Quad n) (v : Quad n) :
    (∑ u, r (e u) * Y n u v) = ∑ u, r u * Y n (e.symm u) v := by
  simpa only [Equiv.symm_apply_apply] using
    e.sum_comp (fun u => r u * Y n (e.symm u) v)

theorem cut_Z (r : Rows n) :
    cut n ((Z n).vecMulLinear r) = r + (Y n).vecMulLinear (other n r) := by
  funext v
  rw [cut_apply]
  have e (u : Quad n) : other n r u =
      r (flip n u) + (r (push3 n u) + r (push4 n u)) := rfl
  simp only [Pi.add_apply, Matrix.vecMulLinear_apply, Matrix.vecMul, dotProduct,
    e, add_mul, sum_add_distrib, shift]
  simp only [← sum_add_distrib, ← mul_add, split_row]
  simp [mul_add,mul_ite,sum_add_distrib]

theorem lift_Z {r : Rows n} (h : (Z n).vecMulLinear r = 0) :
    (Y n).vecMulLinear (-other n r) = r := by
  have e := cut_Z r
  rw [h,map_zero] at e
  rw [map_neg]
  exact (eq_neg_of_add_eq_zero_left e.symm).symm

theorem ker_Z_le_range_Y (n : ℕ) :
    ker (Z n).vecMulLinear ≤ range (Y n).vecMulLinear :=
  fun r h => ⟨-other n r, lift_Z h⟩

#print axioms TasakaFour.ker_Z_le_range_Y

end
end TasakaFour
