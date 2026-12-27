import FourIndex

/-!
# The simultaneous relations

The operator R is the full two-letter relation, before projection to
positive even exponents. The Double.zero theorem allows one to lift an
identity after projection in the two rightmost positions.
-/
namespace TasakaFour
noncomputable section
open Finset BrownThree BrownThree.Tasaka
variable {n : ℕ}

def R (f : Bi) : Bi := fun x y => f x y + f (x-y) x - f (x-y) y
def L (f : Bi) : Bi := fun x y => f x y - f (x-y) y - f x (x-y)
def Rel (f : Bi) : Prop := ∀ x y, R f x y = 0

theorem Rel.skew {f : Bi} (h : Rel f) (ev : ∀ x y, f (-x) y = f x y)
    (x y : ℂ) : f x y + f y x = 0 := by
  have a := h x y
  have b := h y x
  unfold R at a b
  rw [← neg_sub x y, ev, ev] at b
  linear_combination a + b

theorem Rel.step {f : Bi} (h : Rel f) (ev : ∀ x y, f (-x) y = f x y)
    (x y : ℂ) : L f x y = 0 := by
  have e := h x y
  unfold L
  unfold R at e
  linear_combination e - h.skew ev x (x-y)

theorem Front.rel {p : Rows n} (h : Front p) (z w : ℂ) :
    Rel (fun x y => form p x y z w) := by
  intro x y
  have e := h x y z w
  have s (a : ℂ) : form p (y-x) a z w = form p (x-y) a z w := by
    simp only [form, powE_swap _ x y]
  rw [s,s] at e
  unfold R
  linear_combination e

theorem Middle.rel {p : Rows n} (h : Middle p) (x w : ℂ) :
    Rel (fun y z => form p x y z w) := by
  intro y z
  have e := h x y z w
  have s (a : ℂ) : form p x (z-y) a w = form p x (y-z) a w := by
    simp only [form, powE_swap _ y z]
  rw [s,s] at e
  unfold R
  linear_combination e

private theorem pos_pair (r : Coeff n) (x y z : ℂ) :
    pos2 (pair n r x) y z = encode n ((U n).vecMulLinear r) x y z := by
  have e : pos2 (pair n r x) y z =
      ∑ u, (r u : ℂ) * (powE u.a x * pos2 (two u.b u.c) y z) := by
    simp only [pos2, pair, combine_eval, pairRow, div_eq_mul_inv, sum_mul,
      ← sum_add_distrib, ← sum_sub_distrib]
    apply sum_congr rfl
    intro u _
    ring
  rw [e,encode,combine_eval,Matrix.vecMulLinear_apply]
  simp only [u_expand,Matrix.vecMul,dotProduct,Rat.cast_sum,Rat.cast_mul,mul_sum,sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro v _
  apply sum_congr rfl
  intro u _
  by_cases h : v.a = u.a
  · rw [mon,mon2,h]
    ring
  · have ne : u ≠ v := fun t => h (congrArg Idx.a t.symm)
    simp [U,ne,h]

theorem project_X (r : Rows n) (x y z w : ℂ) :
    form ((X n).vecMulLinear r) x y z w = pos2 (R (form r x y)) z w := by
  have e (a b : ℂ) : R (form r x y) a b =
      ∑ i : Head n, powE i.val x * pair _ (sectionAt r i) y a b := by
    simp only [R, form_slice, pair_eval, mul_add, mul_sub, sum_add_distrib, sum_sub_distrib]
  rw [form_slice]
  simp only [X_slice, ← pos_pair, pos2, e, div_eq_mul_inv, sum_mul,
    ← sum_add_distrib, ← sum_sub_distrib]
  apply sum_congr rfl
  intro u _
  ring

theorem Front.skew {p : Rows n} (h : Front p) :
    p ∘ flip n = -p := by
  apply eq_neg_of_add_eq_zero_left
  apply form_zero
  intro x y z w
  have e : ∀ a b, form p (-a) b z w = form p a b z w := by
    simp [form]
  have j : form (p ∘ flip n + p) x y z w =
      form (p ∘ flip n) x y z w + form p x y z w := by
    simp only [form,Pi.add_apply,Rat.cast_add,add_mul,sum_add_distrib]
  rw [j,form_flip]
  exact (h.rel z w).skew e y x

theorem Front.vanish {p : Rows n} (h : Front p) :
    (X n).vecMulLinear (p ∘ half n) = 0 := by
  apply form_zero
  intro x y z w
  have e (a b : ℂ) : R (form (p ∘ half n) x y) a b = 0 := by
    simp only [R,form_half]
    exact h.rel x y a b
  rw [project_X]
  simp [pos2,e]

private theorem expand_entry (u v : Quad n) :
    Z n u v = X n (half n u) (half n v) +
      Y n (flip n u) v - (if u = flip n v then 1 else 0) := by
  have fl : flip n u = v ↔ u = flip n v := (flip n).eq_symm_apply.symm
  simp only [Z,X,Y,Matrix.of_apply,(half n).injective.eq_iff,fl]
  dsimp only [half,flip,Equiv.coe_fn_mk,Equiv.coe_fn_symm_mk]
  ring!

private theorem expand_Z (p : Rows n) :
    (Z n).vecMulLinear p =
      ((X n).vecMulLinear (p ∘ half n)) ∘ half n +
      (Y n).vecMulLinear (p ∘ flip n) - (p ∘ flip n) := by
  funext v
  have a : (∑ u, p u * X n (half n u) (half n v)) =
      (X n).vecMulLinear (p ∘ half n) (half n v) :=
    (half n).sum_comp (fun u => p (half n u) * X n u (half n v))
  have b : (∑ u, p u * Y n (flip n u) v) = (Y n).vecMulLinear (p ∘ flip n) v :=
    (flip n).sum_comp (fun u => p (flip n u) * Y n u v)
  change (∑ u, p u * Z n u v) = _
  simp only [expand_entry,mul_sub,mul_add,sum_sub_distrib,sum_add_distrib,a,b,
    mul_ite,mul_one,mul_zero,sum_ite_eq',mem_univ,ite_true]
  rfl

/-- The restriction changes the sign, in the conventions of
Dietze, Manai, Nöbel and Wagner, Lemma 4.9. -/
theorem sign_on_front {p : Rows n} (h : Front p) :
    (Z n - 1).vecMulLinear p = -(Y n).vecMulLinear p := by
  have e : (Z n - 1).vecMulLinear p = (Z n).vecMulLinear p - p := by
    simp only [Matrix.vecMulLinear_apply,Matrix.vecMul_sub,Matrix.vecMul_one]
  rw [e, expand_Z, h.vanish, h.skew, map_neg]
  change (0 : Rows n) + _ - _ - _ = _
  abel

def defect (B : Form) : Form :=
  fun x y z w => B x y z w + B (x-y) x z w - B (x-y) y z w

def Joint (B : Form) : Prop := ∀ x y, Rel (defect B x y)

private theorem double_defect (r : Rows n) (x y : ℂ) :
    Double (R (defect (form r) x y)) := by
  let t (u : Quad n) := (r u : ℂ) * two u.a u.b x y
  have e : R (defect (form r) x y) =
      fun z w => ∑ u, t u * two u.c u.d z w := by
    funext z w
    simp only [R,defect,form,← sum_add_distrib,← sum_sub_distrib]
    apply sum_congr rfl
    intro u _
    unfold t two
    ring
  rw [e]
  suffices ∀ s : Finset (Quad n), Double (fun z w => ∑ u ∈ s, t u * two u.c u.d z w)
    from this univ
  intro s
  induction s using Finset.induction_on with
  | empty => simpa only [sum_empty,zero_mul] using (double_two 0 0).scale 0
  | @insert u s h ih =>
    simp only [sum_insert h]
    exact ((double_two u.c u.d).scale (t u)).add ih

theorem joint_of_front_X {r : Rows n} (h : Front ((X n).vecMulLinear r)) :
    Joint (form r) := by
  intro x y
  have e (z w : ℂ) : pos2 (R (defect (form r) x y)) z w = 0 := by
    have k := h.rel z w x y
    simp only [R,project_X,pos2] at k
    simp only [pos2,R,defect]
    linear_combination k
  exact (double_defect r x y).zero e

end
end TasakaFour
