import FourBlocks

/-!
# From four-letter annihilators to primitive tensors

Everything up to the final primitive test is unconditional. In particular,
neither a rank equality nor a presentation of the motivic Lie algebra is
assumed in the two unshuffle reductions.
-/
namespace TasakaFour
noncomputable section
open Finset LinearMap Slots BrownThree
variable {n : ℕ}

theorem last_rel_of_X {r : Rows n} (e : (X n).vecMulLinear r = 0) (x y : ℂ) :
    Rel (form r x y) := by
  intro z w
  have a (i : Head n) : pair _ (sectionAt r i) = 0 := by
    change sectionAt r i ∈ vp _
    rw [← Tasaka.ker_U,mem_ker,← X_slice,e]
    rfl
  have zero : (∑ i : Head n, powE i.val x * pair _ (sectionAt r i) y z w) = 0 := by
    simp only [a,Pi.zero_apply,mul_zero,sum_const_zero]
  simpa only [R,form_slice,pair_eval,mul_sub,mul_add,sum_add_distrib,
    sum_sub_distrib] using zero

theorem first_zero_iff {r : Rows n} : firstOp n r = 0 ↔ Front r := by
  constructor
  · intro h x y z w
    have hz : (X n).vecMulLinear (halfTurn n r) = 0 := by rw [← half_first,h,map_zero]
    have g := last_rel_of_X hz z w x y
    change R (form (r ∘ half n) z w) x y = 0 at g
    have b (v : ℂ) : form r (y-x) v z w = form r (x-y) v z w := by
      simp only [form,powE_swap _ y x]
    rw [b,b]
    simp only [R,form_half] at g
    linear_combination g
  · intro h
    rw [firstOp_eq,show halfTurn n r = r ∘ half n from rfl,h.vanish,map_zero]

theorem first_zero_X {r : Rows n} (h : Front r) :
    Front ((X n).vecMulLinear r) :=
  first_zero_iff.mp (by rw [first_X,first_zero_iff.mpr h,map_zero])

theorem front_neg {r : Rows n} (h : Front r) : Front (-r) :=
  first_zero_iff.mp (by rw [map_neg,first_zero_iff.mpr h,neg_zero])

theorem front_add {r s : Rows n} (h : Front r) (e : Front s) : Front (r+s) :=
  first_zero_iff.mp (by rw [map_add,first_zero_iff.mpr h,first_zero_iff.mpr e,add_zero])

def firstSpace (n : ℕ) := ker (firstOp n)
def stepSpace (n : ℕ) := ker (Y n).vecMulLinear
def C₃tail (n : ℕ) := (Y n).vecMulLinear.comp (X n).vecMulLinear
def C₄ (n : ℕ) := (Z n).vecMulLinear.comp (C₃tail n)

theorem C₄_apply (t : Rows n) :
    C₄ n t = (Z n).vecMulLinear ((Y n).vecMulLinear ((X n).vecMulLinear t)) := rfl

theorem tailCut_Z_zero {r : Rows n} (h : (Z n).vecMulLinear r = 0) :
    firstOp n (tailCut n r) = (X n).vecMulLinear (-halfTurn n (tailCut n r)) := by
  have hp := pairs_Z r
  rw [h,map_zero,half_first] at hp
  rw [map_neg]
  exact eq_neg_of_add_eq_zero_left hp.symm

/-- Each row in ker Z is a sum of a Tasaka image and the image under
the three-letter operator of a tensor killed by Brown's four-letter matrix. -/
theorem reduce_Z {r : Rows n} (h : (Z n).vecMulLinear r = 0) :
    ∃ a w : Rows n, Front a ∧ C₄ n w = 0 ∧
    r = (Z n - 1).vecMulLinear a + C₃tail n w := by
  let t := -other n r
  have ht : (Y n).vecMulLinear t = r := lift_Z h
  obtain ⟨v,hv⟩ := lift_disjoint (tailCut_Z_zero h)
  rw [← ht,tailCut_Y,map_add] at hv
  let w := v - (tailCut n t - t)
  let a := (X n).vecMulLinear w - t
  have ha : Front a := by
    apply first_zero_iff.mp
    simp only [a,w,map_sub,hv]
    abel
  have he : r = (Z n - 1).vecMulLinear a + C₃tail n w := by
    rw [sign_on_front ha]
    simp only [a,map_sub,ht,C₃tail,comp_apply]
    abel
  have hw := congrArg (Z n).vecMulLinear he
  rw [h,map_add,ha.image,zero_add] at hw
  exact ⟨a,w,ha,hw.symm,he⟩

theorem A_X (r : Rows n) :
    A n ((X n).vecMulLinear r) = (X n).vecMulLinear (A n r) := by
  rw [X_eq,X_eq,map_add,A_F]

theorem cut_C₄ (r : Rows n) : cut n (C₄ n r) = C₃tail n (cut n r) := by
  rw [C₄_apply,cut_Z,other_eq,tailCut_XY,A_X]
  change _ = (Y n).vecMulLinear ((X n).vecMulLinear (r + other n r))
  rw [other_eq,map_add,map_add]

theorem pairs_C₄ (r : Rows n) :
    pairs n (C₄ n r) = firstOp n ((X n).vecMulLinear (pairs n r)) := by
  rw [C₄_apply,pairs_Z,tailCut_XY,half_first]
  change _ = firstOp n ((X n).vecMulLinear (tailCut n r + halfTurn n (tailCut n r)))
  rw [map_add,map_add,first_X (halfTurn n _),firstOp_eq (halfTurn n _),half_half]

#print axioms TasakaFour.reduce_Z
#print axioms TasakaFour.cut_C₄
#print axioms TasakaFour.pairs_C₄
end
end TasakaFour
