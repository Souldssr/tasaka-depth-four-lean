import FourInjective

/-!
# The intersection of the three adjacent period spaces

In every weight the middle period space is disjoint from the sum of
the outer two. This is an immediate application of middle_joint_zero,
independent of the interpretation of the left kernel of E₄.
-/
namespace TasakaFour
noncomputable section
variable {N n : ℕ}

private theorem form_add (a b : Rows n) (x y z w : ℂ) :
    form (a+b) x y z w = form a x y z w + form b x y z w := by
  simp only [form,Pi.add_apply,Rat.cast_add,add_mul,Finset.sum_add_distrib]

theorem joint_of_sum {a d : Rows n} (ha : Front a)
    (hd : ∀ x y, Rel (form d x y)) : Joint (form (a + d)) := by
  intro x y
  have e (z w : ℂ) : defect (form (a+d)) x y z w = defect (form d) x y z w := by
    have k := ha.rel z w x y
    simp only [defect,form_add]
    unfold R at k
    linear_combination k
  intro z w
  have u := hd x y z w
  have v := hd (x-y) x z w
  have t := hd (x-y) y z w
  simp only [R,e]
  unfold defect
  unfold R at u v t
  linear_combination u + v - t

/-- The period equation after a chosen reordering of the variables. -/
def periodAt (N : ℕ) (s : ℂ → ℂ → ℂ → ℂ → ℂ × ℂ × ℂ × ℂ) : Submodule ℚ (V N) :=
  let eval (p : V N) (x y z w : ℂ) :=
    let u := s x y z w
    oddForm p u.1 u.2.1 u.2.2.1 u.2.2.2
  { carrier := {p | ∀ x y z w, eval p x y z w = eval p (y-x) y z w - eval p (y-x) x z w}
    zero_mem' := by
      intro x y z w
      simp [eval,oddForm]
    add_mem' := by
      intro p q hp hq x y z w
      have e (a b : ℂ) : eval (p+q) a b z w = eval p a b z w + eval q a b z w := by
        simp only [eval,oddForm,Pi.add_apply,Rat.cast_add,add_mul,Finset.sum_add_distrib]
      rw [e,e,e,hp x y z w,hq x y z w]
      abel
    smul_mem' := by
      intro c p hp x y z w
      have e (a b : ℂ) : eval (c • p) a b z w = (c:ℂ) * eval p a b z w := by
        simp only [eval,oddForm,Pi.smul_apply,smul_eq_mul,Rat.cast_mul,mul_assoc,Finset.mul_sum]
      rw [e,e,e,hp x y z w,mul_sub] }

def P₁₂ (N : ℕ) := W₄ N
def P₂₃ (N : ℕ) := periodAt N (fun y z x w => (x,y,z,w))
def P₃₄ (N : ℕ) := periodAt N (fun z w x y => (x,y,z,w))

theorem mem_P₂₃ (p : V N) : p ∈ P₂₃ N ↔ ∀ x y z w,
    oddForm p x y z w = oddForm p x (z-y) z w - oddForm p x (z-y) y w :=
  ⟨fun h x y z w => h y z x w, fun h y z x w => h x y z w⟩

theorem mem_P₃₄ (p : V N) : p ∈ P₃₄ N ↔ ∀ x y z w,
    oddForm p x y z w = oddForm p x y (w-z) w - oddForm p x y (w-z) z :=
  ⟨fun h x y z w => h z w x y, fun h z w x y => h x y z w⟩

private theorem last_rel {p : V (2*n+12)} (h : p ∈ P₃₄ (2*n+12)) (x y : ℂ) :
    Rel (form (p ∘ oddIndex n) x y) := by
  intro z w
  have e := (mem_P₃₄ _).mp h x y z w
  rw [oddForm_eq] at e
  have s (a : ℂ) : form (p ∘ oddIndex n) x y (w-z) a =
      form (p ∘ oddIndex n) x y (z-w) a := by
    simp only [form,BrownThree.powE_swap _ z w]
  rw [s,s] at e
  unfold R
  linear_combination e

/-- B ∩ (A + D) = 0 with A, B, D in the original odd indices. -/
theorem middle_disjoint (N : ℕ) : Disjoint (P₂₃ N) (P₁₂ N ⊔ P₃₄ N) := by
  apply Submodule.disjoint_def.mpr
  intro b hb h
  by_cases hN : ∃ n, N = 2*n+12
  · obtain ⟨n,rfl⟩ := hN
    obtain ⟨a,ha,d,hd,rfl⟩ := Submodule.mem_sup.mp h
    have mid := (mem_P₂₃ _).mp hb
    rw [oddForm_eq] at mid
    exact compress_zero (p:=a+d)
      (middle_joint_zero (r:=a ∘ oddIndex n + d ∘ oddIndex n) mid
        (joint_of_sum ((odd_period a).mp ha) (last_rel hd)))
  · have : IsEmpty (OddQuad N) := ⟨fun u => hN u.weight⟩
    exact Subsingleton.elim _ _

theorem middle_intersection (N : ℕ) : P₂₃ N ⊓ (P₁₂ N ⊔ P₃₄ N) = ⊥ :=
  (middle_disjoint N).eq_bot

#print axioms TasakaFour.middle_intersection
end
end TasakaFour
