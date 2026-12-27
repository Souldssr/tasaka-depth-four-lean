import FourRelation

/-!
# A four-letter unshuffle

A mismatch between the two symmetrizations is a period tensor in
two overlapping pairs. The proved direct sum in depth three kills it.
-/
namespace TasakaFour
noncomputable section
open Finset BrownThree BrownThree.Tasaka
variable {n : ℕ}

def push3 (n : ℕ) : Quad n ≃ Quad n where
  toFun u := ⟨u.b,u.c,u.a,u.d,by have := u.total; omega⟩
  invFun u := ⟨u.c,u.a,u.b,u.d,by have := u.total; omega⟩
  left_inv _ := rfl
  right_inv _ := rfl

def push4 (n : ℕ) : Quad n ≃ Quad n where
  toFun u := ⟨u.b,u.c,u.d,u.a,by have := u.total; omega⟩
  invFun u := ⟨u.d,u.a,u.b,u.c,by have := u.total; omega⟩
  left_inv _ := rfl
  right_inv _ := rfl

def mismatch (r : Rows n) : Rows n := r ∘ push3 n + r ∘ push4 n - r

theorem form_mismatch (r : Rows n) (t x y z : ℂ) :
    form (mismatch r) t x y z = form r x y t z + form r x y z t - form r t x y z := by
  have a : form (r ∘ push3 n) t x y z = form r x y t z := by
    unfold form
    rw [← (push3 n).sum_comp (fun u => (r u : ℂ) *
      (powE u.a x * (powE u.b y * (powE u.c t * powE u.d z))))]
    apply sum_congr rfl
    intro u _
    simp only [push3,Equiv.coe_fn_mk,Function.comp_apply]
    ring
  have b : form (r ∘ push4 n) t x y z = form r x y z t := by
    unfold form
    rw [← (push4 n).sum_comp (fun u => (r u : ℂ) *
      (powE u.a x * (powE u.b y * (powE u.c z * powE u.d t))))]
    apply sum_congr rfl
    intro u _
    simp only [push4,Equiv.coe_fn_mk,Function.comp_apply]
    ring
  rw [← a, ← b]
  simp only [form,mismatch,Pi.sub_apply,Pi.add_apply,Rat.cast_sub,Rat.cast_add,
    sub_mul,add_mul,sum_add_distrib,sum_sub_distrib]

private theorem overlap_zero {r : Rows n}
    (h : ∀ t z, Rel (fun x y => form r t x y z))
    (g : ∀ t x, Rel (form r t x)) : r = 0 := by
  apply section_ext
  intro i
  apply Submodule.disjoint_def.mp (depth_three_kernel (n-i.val)).2
    (sectionAt r i)
  · change pair _ _ = 0
    funext x y z
    apply powers_ext (n:=n) (fun j => pair _ (sectionAt r j) x y z) _ i
    intro t
    have ht := g t x y z
    simp only [R, form_slice, ← sum_add_distrib, ← sum_sub_distrib, ← mul_add, ← mul_sub] at ht
    simp only [pair_eval]
    exact ht
  · apply (period_iff _).mp
    intro x y z
    have e := powers_ext (n:=n) (fun j => R (fun a b => encode _ (sectionAt r j) a b z) x y)
      (by
        intro t
        have ht := h t z x y
        simp only [R,form_slice,← sum_add_distrib,← sum_sub_distrib,← mul_add,← mul_sub] at ht
        exact ht) i
    have s (a : ℂ) : encode _ (sectionAt r i) (y-x) a z =
        encode _ (sectionAt r i) (x-y) a z := by
      simp only [encode,combine_eval,mon,powE_swap _ x y]
    rw [s,s]
    unfold R at e
    linear_combination e

theorem Middle.skew {r : Rows n} (h : Middle r) (t x y z : ℂ) :
    form r t x y z + form r t y x z = 0 :=
  (h.rel t z).skew (by simp [form]) x y

theorem unshuffle {r : Rows n} (h : Middle r) (g : Joint (form r)) (t x y z : ℂ) :
    form r t x y z = form r x y t z + form r x y z t := by
  have left (t z : ℂ) : Rel (fun x y => form (mismatch r) t x y z) := by
    intro x y
    have a := (g x y).skew (by simp [defect, form]) t z
    have b := h.rel t z x y
    simp only [R,form_mismatch]
    unfold defect at a
    unfold R at b
    linear_combination a - b
  have right (t x : ℂ) : Rel (form (mismatch r) t x) := by
    have e (a b : ℂ) :
        form (mismatch r) t x a b =
        form r x a b t - form r x t a b - form r t x a b := by
      rw [form_mismatch]
      linear_combination h.skew x a t b
    intro y z
    have a := g x t y z
    have b := g t x y z
    have c := h.rel x t y z
    simp only [R,e]
    simp only [R,defect] at a b c
    have s (a b d : ℂ) : form r (t-x) a b d = form r (x-t) a b d := by
      simp only [form,powE_swap _ x t]
    simp only [s] at b
    linear_combination c - a - b
  have hz := overlap_zero left right
  have e := form_mismatch r t x y z
  rw [hz] at e
  have k : form (0 : Rows n) t x y z = 0 := by simp [form]
  linear_combination e - k

/-- Edge values at a labelled quadruple. -/
def edge (r : Rows n) : Form := fun x y z w => form r z x y w

structure Equations (f : Form) : Prop where
  neg : ∀ x y z w, f (-x) y z w = f x y z w
  neg₃ : ∀ x y z w, f x y (-z) w = f x y z w
  skew : ∀ x y z w, f x y z w + f y x z w = 0
  sym : ∀ x y z w, f x y z w = f x y w z
  div : ∀ x y z w, f x y z w + f x z y w + f x w y z = 0
  single : ∀ x y z w, f x y z w = f (x-y) y z w + f x (x-y) z w
  cross : ∀ x y z w, L (fun a b => L (fun c d => f a c b d) y w) x z = 0

private theorem cross_step {r : Rows n} (g : Joint (form r)) (x y z w : ℂ) :
    L (fun a b => L (fun c d => edge r a c b d) y w) x z = 0 := by
  let F : Bi := fun a b => L (form r a b) y w
  have h : Rel F := by
    intro a b
    have e := (g a b).step (by simp [defect,form]) y w
    unfold L defect at e
    simp only [R,F,L]
    linear_combination e
  have k := h.step (by simp [F,L,form]) z x
  simp only [F,L] at k
  simp only [L,edge]
  have a (b c d : ℂ) : form r (x-z) b c d = form r (z-x) b c d := by
    simp only [form,powE_swap _ z x]
  have b (a c d : ℂ) : form r a (x-z) c d = form r a (z-x) c d := by
    simp only [form,powE_swap _ z x]
  simp only [a,b]
  linear_combination k

theorem edge_equations {r : Rows n} (h : Middle r) (g : Joint (form r)) :
    Equations (edge r) := by
  constructor
  · simp [edge,form]
  · simp [edge,form]
  · exact fun x y z w => h.skew z x y w
  · intro x y z w
    unfold edge
    linear_combination unshuffle h g z x y w - unshuffle h g w x y z
  · intro x y z w
    unfold edge
    linear_combination h.skew z x y w - unshuffle h g z y x w
  · intro x y z w
    have k := (h.rel z w).step (by simp [form]) x y
    unfold L at k
    unfold edge
    linear_combination k
  · exact cross_step g

theorem reduce_to_edges
    (kill : ∀ r : Rows n, Equations (edge r) → ∀ x y z w, edge r x y z w = 0)
    {p : Rows n} (hp : Front p) (hk : (Z n - 1).vecMulLinear p = 0) : p = 0 := by
  rw [sign_on_front hp, neg_eq_zero] at hk
  obtain ⟨r,hr,he⟩ := lift_middle hk
  have g := joint_of_front_X (r:=r) (he.symm ▸ hp)
  have h := kill r (edge_equations hr g)
  have hz := form_zero (r:=r) fun x y z w => h y z x w
  rw [← he,hz,map_zero]

#print axioms TasakaFour.reduce_to_edges
end
end TasakaFour
