import TasakaThree

/-!
# Four slots and the two lower depth blocks

In compressed coordinates the total weight is 2n + 12. All matrix actions
are on rows. No basis of the period space is needed.
-/
namespace TasakaFour
noncomputable section
open Finset BrownThree BrownThree.Tasaka
variable {n : ℕ}

@[ext] structure Quad (n : ℕ) where
  a : ℕ
  b : ℕ
  c : ℕ
  d : ℕ
  total : a + b + c + d = n
  deriving DecidableEq

abbrev Head (n : ℕ) := Fin (n+1)
abbrev Rows (n : ℕ) := Quad n → ℚ
abbrev Form := ℂ → ℂ → ℂ → ℂ → ℂ

def cons (i : Head n) (u : Idx (n-i.val)) : Quad n :=
  ⟨i.val, u.a, u.b, u.c, by have := i.isLt; have := u.total; omega⟩

def blocks (n : ℕ) : (Σ i : Head n, Idx (n-i.val)) ≃ Quad n where
  toFun t := cons t.1 t.2
  invFun u := ⟨⟨u.a, by have := u.total; omega⟩, ⟨u.b,u.c,u.d,by change u.b+u.c+u.d = n-u.a; have := u.total; omega⟩⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance (n : ℕ) : Fintype (Quad n) := Fintype.ofEquiv _ (blocks n)

def sectionAt (r : Rows n) (i : Head n) : Coeff (n-i.val) := r ∘ cons i

theorem section_ext {r s : Rows n} (h : ∀ i, sectionAt r i = sectionAt s i) : r = s := by
  funext u
  obtain ⟨⟨i,t⟩,rfl⟩ := (blocks n).surjective u
  exact congrFun (h i) t

theorem assemble (v : (i : Head n) → Coeff (n-i.val)) :
    ∃ b : Rows n, ∀ i, sectionAt b i = v i := by
  let e : (Σ i : Head n, Idx (n-i.val)) → ℚ := fun j => v j.1 j.2
  refine ⟨e ∘ (blocks n).symm, ?_⟩
  intro i
  funext u
  exact congrArg e ((blocks n).symm_apply_apply ⟨i,u⟩)

def X (n : ℕ) : Matrix (Quad n) (Quad n) ℚ := Matrix.of fun u v =>
  (if u = v then 1 else 0) + (if v.a = u.a ∧ v.b = u.b then beta u.c v.c v.d else 0)

def Y (n : ℕ) : Matrix (Quad n) (Quad n) ℚ := Matrix.of fun u v =>
  (if u = v then 1 else 0) + (if v.a = u.a ∧ v.d = u.d then beta u.b v.b v.c else 0) +
    (if v.a = u.a ∧ v.b = u.c then beta u.b v.c v.d else 0)

def Z (n : ℕ) : Matrix (Quad n) (Quad n) ℚ := Matrix.of fun u v =>
  (if u = v then 1 else 0) + (if v.c = u.c ∧ v.d = u.d then beta u.a v.a v.b else 0) +
    (if v.a = u.b ∧ v.d = u.d then beta u.a v.b v.c else 0) +
    (if v.a = u.b ∧ v.b = u.c then beta u.a v.c v.d else 0)

private theorem block_action (r : Rows n) (i : Head n)
    (T : Matrix (Quad n) (Quad n) ℚ)
    (S : Matrix (Idx (n-i.val)) (Idx (n-i.val)) ℚ)
    (zero : ∀ u v, v.a ≠ u.a → T u v = 0)
    (diag : ∀ u v, T (cons i u) (cons i v) = S u v) :
    sectionAt (T.vecMulLinear r) i = S.vecMulLinear (sectionAt r i) := by
  funext v
  change (∑ u, r u * T u (cons i v)) = ∑ u, r (cons i u) * S u v
  rw [← (blocks n).sum_comp (fun u => r u * T u (cons i v)), Fintype.sum_sigma]
  rw [sum_eq_single i]
  · exact sum_congr rfl fun u _ => congrArg (r (cons i u) * ·) (diag u v)
  · intro j _ h
    apply sum_eq_zero
    intro u _
    change r (cons j u) * T (cons j u) (cons i v) = 0
    rw [zero _ _ (show i.val ≠ j.val from fun e => h (Fin.ext e.symm)), mul_zero]
  · simp

private theorem cons_eq (i : Head n) (u v : Idx (n-i.val)) :
    cons i u = cons i v ↔ u = v := by
  constructor
  · intro h
    exact Idx.ext (congrArg Quad.b h) (congrArg Quad.c h) (congrArg Quad.d h)
  · exact congrArg _

theorem X_slice (r : Rows n) (i : Head n) :
    sectionAt ((X n).vecMulLinear r) i = (U _).vecMulLinear (sectionAt r i) := by
  apply block_action
  · intro u v h
    have ne : u ≠ v := fun e => h (congrArg Quad.a e.symm)
    simp [X,h,ne]
  · intro u v
    simp only [X, U, Matrix.of_apply, cons_eq]
    simp [cons]

theorem Y_slice (r : Rows n) (i : Head n) :
    sectionAt ((Y n).vecMulLinear r) i = (W _).vecMulLinear (sectionAt r i) := by
  apply block_action
  · intro u v h
    have ne : u ≠ v := fun e => h (congrArg Quad.a e.symm)
    simp [Y,h,ne]
  · intro u v
    simp only [Y, W, Matrix.of_apply, cons_eq]
    simp [cons]

def form (r : Rows n) : Form := fun x y z w =>
  ∑ u, (r u : ℂ) * (powE u.a x * (powE u.b y * (powE u.c z * powE u.d w)))

theorem form_slice (r : Rows n) (x y z w : ℂ) :
    form r x y z w = ∑ i : Head n, powE i.val x * encode _ (sectionAt r i) y z w := by
  unfold form
  rw [← (blocks n).sum_comp, Fintype.sum_sigma]
  apply sum_congr rfl
  intro i _
  rw [encode,combine_eval,mul_sum]
  apply sum_congr rfl
  intro u _
  simp only [blocks,Equiv.coe_fn_mk,cons,sectionAt,Function.comp_apply,mon]
  ring

open Polynomial in
theorem powers_ext (f : Head n → ℂ)
    (h : ∀ x, (∑ i : Head n, powE i.val x * f i) = 0) (i : Head n) : f i = 0 := by
  have e : (∑ j : Head n, C (f j) * Polynomial.X^(2*(j.val+1)) : ℂ[X]) = 0 := by
    apply Polynomial.funext
    intro x
    simpa only [eval_finsetSum, eval_mul, eval_C, eval_pow, eval_X,
      eval_zero, powE, mul_comm] using h x
  have he := congrArg (fun p : ℂ[X] => p.coeff (2*(i.val+1))) e
  have test (j : Head n) : 2*(i.val+1) = 2*(j.val+1) ↔ i = j := by
    rw [← Fin.val_inj]
    omega
  simpa only [finsetSum_coeff, coeff_C_mul_X_pow, test, coeff_zero, sum_ite_eq,
    mem_univ, ite_true] using he

theorem form_zero {r : Rows n} (h : ∀ x y z w, form r x y z w = 0) : r = 0 := by
  apply section_ext
  intro i
  apply encode_inj
  change _ = encode _ 0
  rw [map_zero]
  funext y z w
  exact powers_ext (fun j : Head n => encode _ (sectionAt r j) y z w)
    (fun x => (form_slice r x y z w).symm.trans (h x y z w)) i

def flip (n : ℕ) : Quad n ≃ Quad n where
  toFun u := ⟨u.b,u.a,u.c,u.d,by have := u.total; omega⟩
  invFun u := ⟨u.b,u.a,u.c,u.d,by have := u.total; omega⟩
  left_inv _ := rfl
  right_inv _ := rfl

def half (n : ℕ) : Quad n ≃ Quad n where
  toFun u := ⟨u.c,u.d,u.a,u.b,by have := u.total; omega⟩
  invFun u := ⟨u.c,u.d,u.a,u.b,by have := u.total; omega⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem form_flip (r : Rows n) (x y z w : ℂ) :
    form (r ∘ flip n) x y z w = form r y x z w := by
  unfold form
  rw [← (flip n).sum_comp (fun u => (r u : ℂ) *
    (powE u.a y * (powE u.b x * (powE u.c z * powE u.d w))))]
  apply sum_congr rfl
  intro u _
  simp only [flip,Equiv.coe_fn_mk,Function.comp_apply]
  ring

theorem form_half (r : Rows n) (x y z w : ℂ) :
    form (r ∘ half n) x y z w = form r z w x y := by
  unfold form
  rw [← (half n).sum_comp (fun u => (r u : ℂ) *
    (powE u.a z * (powE u.b w * (powE u.c x * powE u.d y))))]
  apply sum_congr rfl
  intro u _
  simp only [half,Equiv.coe_fn_mk,Function.comp_apply]
  ring

def Front (r : Rows n) : Prop := ∀ x y z w,
    form r x y z w = form r (y-x) y z w - form r (y-x) x z w

def Middle (r : Rows n) : Prop := ∀ x y z w,
    form r x y z w = form r x (z-y) z w - form r x (z-y) y w

theorem lift_middle {r : Rows n} (hr : (Y n).vecMulLinear r = 0) :
    ∃ b : Rows n, Middle b ∧ (X n).vecMulLinear b = r := by
  have he (i : Head n) : ∃ t : Coeff (n-i.val), Period t ∧
      (U _).vecMulLinear t = sectionAt r i := by
    have hw : sectionAt r i ∈ LinearMap.ker (W _).vecMulLinear := by
      rw [LinearMap.mem_ker, ← Y_slice, hr]
      rfl
    obtain ⟨t,ht⟩ := xi_surjective _ ⟨_,hw⟩
    exact ⟨t.val,(period_iff _).2 t.property,congrArg Subtype.val ht⟩
  choose v hv hU using he
  obtain ⟨b,hb⟩ := assemble v
  refine ⟨b,?_,?_⟩
  · intro x y z w
    simp only [form_slice,hb,← sum_sub_distrib,← mul_sub]
    exact sum_congr rfl fun i _ => congrArg (powE i.val x * ·) (hv i y z w)
  · apply section_ext
    intro i
    rw [X_slice,hb,hU]

end
end TasakaFour
