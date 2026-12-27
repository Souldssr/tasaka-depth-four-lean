import FourSplit

/-! # Splitting into pairs -/

namespace TasakaFour
noncomputable section
open Finset LinearMap Slots
variable {n : ℕ}

def tailCycle (n : ℕ) : Quad n ≃ Quad n where
  toFun u := ⟨u.a,u.c,u.d,u.b,by have := u.total; omega⟩
  invFun u := ⟨u.a,u.d,u.b,u.c,by have := u.total; omega⟩
  left_inv _ := rfl
  right_inv _ := rfl

def tailCut (n : ℕ) : Module.End ℚ (Rows n) :=
  LinearMap.id + (B n + perm (tailCycle n))

def halfTurn (n : ℕ) := perm (half n)

def pairs (n : ℕ) : Module.End ℚ (Rows n) :=
  tailCut n + (halfTurn n).comp (tailCut n)

def firstMatrix (n : ℕ) : Matrix (Quad n) (Quad n) ℚ := Matrix.of fun u v =>
  X n (half n u) (half n v)

def firstOp (n : ℕ) := (firstMatrix n).vecMulLinear

theorem firstOp_eq (r : Rows n) :
    firstOp n r = halfTurn n ((X n).vecMulLinear (halfTurn n r)) := by
  funext v
  change (∑ u, r u * X n (half n u) (half n v)) =
    ∑ u, r (half n u) * X n u (half n v)
  exact (half n).sum_comp (fun u => r (half n u) * X n u (half n v))

theorem half_first (r : Rows n) :
    halfTurn n (firstOp n r) = (X n).vecMulLinear (halfTurn n r) := by
  rw [firstOp_eq]
  rfl

theorem half_half (r : Rows n) : halfTurn n (halfTurn n r) = r := rfl

theorem tailCut_section (r : Rows n) (i : Head n) :
    sectionAt (tailCut n r) i = BrownThree.delta _ (sectionAt r i) := by
  funext v
  rw [BrownThree.Tasaka.delta_eq]
  rfl

theorem tailCut_Y (t : Rows n) :
    tailCut n ((Y n).vecMulLinear t) = t + (X n).vecMulLinear (tailCut n t - t) := by
  apply section_ext
  intro i
  change sectionAt (tailCut n ((Y n).vecMulLinear t)) i =
    sectionAt t i + sectionAt ((X n).vecMulLinear (tailCut n t - t)) i
  rw [tailCut_section,Y_slice,X_slice,BrownThree.Tasaka.split_W]
  have e : sectionAt (tailCut n t - t) i = BrownThree.Tasaka.tail (sectionAt t i) := by
    change sectionAt (tailCut n t) i - sectionAt t i = _
    rw [tailCut_section,BrownThree.Tasaka.delta_eq,add_sub_cancel_left]
  rw [e]

theorem tailCut_X (r : Rows n) :
    tailCut n ((X n).vecMulLinear r) - (X n).vecMulLinear r = tailCut n r - r := by
  apply section_ext
  intro i
  change sectionAt (tailCut n ((X n).vecMulLinear r)) i - sectionAt ((X n).vecMulLinear r) i =
      sectionAt (tailCut n r) i - sectionAt r i
  rw [tailCut_section,tailCut_section,X_slice]
  simp only [BrownThree.Tasaka.delta_eq,add_sub_cancel_left,BrownThree.Tasaka.tail_U]

theorem tailCut_XY (r : Rows n) :
    tailCut n ((Y n).vecMulLinear ((X n).vecMulLinear r)) =
    (X n).vecMulLinear (tailCut n r) := by
  rw [tailCut_Y,tailCut_X,map_sub]
  abel

theorem other_eq (r : Rows n) : other n r = A n (tailCut n r) := by
  rfl

private theorem beta_flip (u v w : ℕ) :
    BrownThree.beta u v w = -BrownThree.beta u w v := by
  simp only [BrownThree.beta,neg_sub]

private theorem ite_neg (p : Prop) [Decidable p] (v : ℚ) :
    (if p then -v else 0) = -(if p then v else 0) := by split <;> simp

private theorem split_pairs_row (u v : Quad n) :
    (Z n u v + (Z n u (switch23 n v) + Z n u (tailCycle n v))) +
    (Z n u (half n v) + (Z n u (switch23 n (half n v)) + Z n u (tailCycle n (half n v)))) =
    (firstMatrix n u v + (firstMatrix n ((switch23 n).symm u) v +
      firstMatrix n ((tailCycle n).symm u) v)) +
    (firstMatrix n u (half n v) + (firstMatrix n ((switch23 n).symm u) (half n v) +
      firstMatrix n ((tailCycle n).symm u) (half n v))) := by
  simp only [Z,firstMatrix,X,Matrix.of_apply,(half n).injective.eq_iff,Equiv.symm_apply_eq]
  dsimp only [switch23,tailCycle,half,Equiv.coe_fn_mk,Equiv.coe_fn_symm_mk]
  simp only [beta_flip u.a v.c v.a,beta_flip u.a v.c v.b,beta_flip u.a v.d v.a,
    beta_flip u.a v.d v.b,ite_neg,and_comm]
  ring!

private theorem shift (r : Rows n) (e : Quad n ≃ Quad n) (v : Quad n) :
    (∑ u, r (e u) * firstMatrix n u v) = ∑ u, r u * firstMatrix n (e.symm u) v := by
  simpa only [Equiv.symm_apply_apply] using
    e.sum_comp (fun u => r u * firstMatrix n (e.symm u) v)

theorem pairs_Z (r : Rows n) :
    pairs n ((Z n).vecMulLinear r) =
      firstOp n (tailCut n r) + halfTurn n (firstOp n (tailCut n r)) := by
  funext v
  have c (p : Rows n) (v : Quad n) :
      tailCut n p v = p v + (p (switch23 n v) + p (tailCycle n v)) := rfl
  have e (p : Rows n) (v : Quad n) :
      pairs n p v = tailCut n p v + tailCut n p (half n v) := rfl
  have h (p : Rows n) (v : Quad n) : halfTurn n p v = p (half n v) := rfl
  simp only [e,c,Pi.add_apply,h,firstOp,Matrix.vecMulLinear_apply,Matrix.vecMul,
    dotProduct,add_mul,sum_add_distrib,shift]
  simp only [← sum_add_distrib,← mul_add,split_pairs_row]

#print axioms TasakaFour.pairs_Z
end
end TasakaFour
