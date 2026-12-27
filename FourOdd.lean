import FourRelation

/-!
# Original weights, matrix and period space

The conventions are those of Dietze, Manai, Nöbel and Wagner,
arXiv:1708.07210v2, (2.3), Definition 2.2 and §3. We index rational rows by
odd quadruples, without choosing an ordering. A polynomial is represented
by its coefficients. The period identity is evaluated at all complex points.
-/
namespace TasakaFour
noncomputable section
open Finset BrownThree
variable {N n : ℕ}

@[ext] structure OddQuad (N : ℕ) where
  a : ℕ
  b : ℕ
  c : ℕ
  d : ℕ
  lower : 3 ≤ a ∧ 3 ≤ b ∧ 3 ≤ c ∧ 3 ≤ d
  odd : a%2 = 1 ∧ b%2 = 1 ∧ c%2 = 1 ∧ d%2 = 1
  total : a+b+c+d = N
  deriving DecidableEq

instance (N : ℕ) : Fintype (OddQuad N) :=
  Fintype.ofInjective (fun u : OddQuad N =>
    (⟨u.a, by have := u.total; omega⟩, ⟨u.b, by have := u.total; omega⟩,
     ⟨u.c, by have := u.total; omega⟩) :
      OddQuad N → Fin (N+1) × Fin (N+1) × Fin (N+1)) (by
        intro u v h
        simp only [Prod.mk.injEq, Fin.mk.injEq] at h
        have := u.total
        have := v.total
        apply OddQuad.ext <;> omega)

theorem OddQuad.weight (u : OddQuad N) : ∃ n, N = 2*n+12 := by
  have := u.lower
  have := u.odd
  have := u.total
  exact ⟨(N-12)/2, by omega⟩

def oddIndex (n : ℕ) : Quad n ≃ OddQuad (2*n+12) where
  toFun u := ⟨2*u.a+3,2*u.b+3,2*u.c+3,2*u.d+3,by omega,by omega,by have := u.total; omega⟩
  invFun v := ⟨(v.a-3)/2,(v.b-3)/2,(v.c-3)/2,(v.d-3)/2,by
    have := v.lower
    have := v.odd
    have := v.total
    omega⟩
  left_inv u := by apply Quad.ext <;> dsimp <;> omega
  right_inv v := by
    have := v.lower
    have := v.odd
    apply OddQuad.ext <;> dsimp <;> omega

def E₄ (N : ℕ) : Matrix (OddQuad N) (OddQuad N) ℚ := Matrix.of fun u v =>
  (if u=v then 1 else 0) +
  (if v.c=u.c ∧ v.d=u.d then signedBinomial u.a v.a v.b else 0) +
  (if v.a=u.b ∧ v.d=u.d then signedBinomial u.a v.b v.c else 0) +
  (if v.a=u.b ∧ v.b=u.c then signedBinomial u.a v.c v.d else 0)

theorem E₄_eq (u v : Quad n) :
    E₄ (2*n+12) (oddIndex n u) (oddIndex n v) = Z n u v := by
  simp only [E₄,Z,Matrix.of_apply,(oddIndex n).injective.eq_iff]
  simp only [oddIndex,Equiv.coe_fn_mk,signed_eq_beta,Nat.add_right_cancel_iff,
    Nat.mul_right_inj (by decide : (2:ℕ) ≠ 0)]

abbrev V (N : ℕ) := OddQuad N → ℚ

def oddForm (p : V N) (x y z w : ℂ) : ℂ :=
  ∑ u, (p u : ℂ) * (x^(u.a-1) * (y^(u.b-1) * (z^(u.c-1) * w^(u.d-1))))

def OddPeriod (p : V N) : Prop := ∀ x y z w : ℂ,
  oddForm p x y z w = oddForm p (y-x) y z w - oddForm p (y-x) x z w

def W₄ (N : ℕ) : Submodule ℚ (V N) where
  carrier := {p | OddPeriod p}
  zero_mem' := by
    intro x y z w
    simp [oddForm]
  add_mem' := by
    intro p q hp hq x y z w
    have e (a b : ℂ) : oddForm (p+q) a b z w = oddForm p a b z w + oddForm q a b z w := by
      simp only [oddForm,Pi.add_apply,Rat.cast_add,add_mul,sum_add_distrib]
    rw [e,e,e,hp x y z w,hq x y z w]
    abel
  smul_mem' := by
    intro c p hp x y z w
    have e (a b : ℂ) : oddForm (c • p) a b z w = (c:ℂ) * oddForm p a b z w := by
      simp only [oddForm,Pi.smul_apply,smul_eq_mul,Rat.cast_mul,mul_assoc,mul_sum]
    rw [e,e,e,hp x y z w,mul_sub]

theorem mem_W₄ (p : V N) : p ∈ W₄ N ↔ OddPeriod p := Iff.rfl

theorem oddForm_eq (p : V (2*n+12)) : oddForm p = form (p ∘ oddIndex n) := by
  funext x y z w
  rw [oddForm, ← (oddIndex n).sum_comp (fun u => (p u : ℂ) *
    (x^(u.a-1) * (y^(u.b-1) * (z^(u.c-1) * w^(u.d-1)))))]
  simp only [form,powE,oddIndex,Equiv.coe_fn_mk,Function.comp_apply,
    show ∀ a : ℕ, 2*a+3-1=2*(a+1) by intro a; omega]

theorem odd_period (p : V (2*n+12)) : OddPeriod p ↔ Front (p ∘ oddIndex n) := by
  unfold OddPeriod Front
  rw [oddForm_eq]

theorem odd_action (p : V (2*n+12)) :
    (E₄ (2*n+12)).vecMulLinear p ∘ oddIndex n = (Z n).vecMulLinear (p ∘ oddIndex n) := by
  funext v
  simp only [Function.comp_apply,Matrix.vecMulLinear_apply,Matrix.vecMul,dotProduct]
  rw [← (oddIndex n).sum_comp (fun i => p i * E₄ _ i (oddIndex n v))]
  simp only [E₄_eq]

theorem odd_sub_action (p : V (2*n+12)) :
    (E₄ (2*n+12) - 1).vecMulLinear p ∘ oddIndex n =
    (Z n - 1).vecMulLinear (p ∘ oddIndex n) := by
  have e := odd_action p
  simp only [Matrix.vecMulLinear_apply] at e
  simp only [Matrix.vecMulLinear_apply,Matrix.vecMul_sub,Matrix.vecMul_one]
  funext v
  exact congrArg (fun a => a - p (oddIndex n v)) (congrFun e v)

theorem compress_zero {p : V (2*n+12)} (h : p ∘ oddIndex n = 0) : p = 0 := by
  funext i
  obtain ⟨u,rfl⟩ := (oddIndex n).surjective i
  exact congrFun h u

theorem oddForm_zero {p : V N} (h : ∀ x y z w, oddForm p x y z w = 0) : p = 0 := by
  by_cases hN : ∃ n, N = 2*n+12
  · obtain ⟨k,rfl⟩ := hN
    rw [oddForm_eq] at h
    exact compress_zero (form_zero h)
  · have : IsEmpty (OddQuad N) := ⟨fun u => hN u.weight⟩
    exact Subsingleton.elim _ _

end
end TasakaFour
