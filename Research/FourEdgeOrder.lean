import FourEdgeInjective

/-! # Multiplicity in the distance between two corresponding edges -/
namespace TasakaFour.EvenRows
noncomputable section
open Finset BrownThree
namespace Graph
variable {n : ℕ} {u : Quad n} {v : Rows n}
variable {K : ℕ → Bi}
namespace EdgeOrder
variable {F G : Box} {f g : Tri} {i j k m : ℕ}

def Order (k : ℕ) (F : Box) : Prop :=
  ∀ i, i < k → ∀ x y z, extract i (fun a => F a x y z) = 0

theorem Order.weaken (v : Order k F) (e : m ≤ k) : Order m F :=
  fun i hi => v i (hi.trans_le e)

theorem Order.factor (v : Order k F) (p : Regular F) :
    ∃ B : Box, Regular B ∧ ∀ a x y z, F a x y z = a^k * B a x y z := by
  induction k with
  | zero => exact ⟨F,p,fun _ _ _ _ => by rw [pow_zero,one_mul]⟩
  | succ i ih =>
    obtain ⟨B,b,hb⟩ := ih (v.weaken (Nat.le_succ i))
    have z (x y z : ℂ) : B 0 x y z = 0 := by
      have t := v i (Nat.lt_succ_self i) x y z
      have q := b.line var1 (cn1 x) (cn1 y) (cn1 z)
      simp only [hb] at t
      have u := extract_shift q i 0
      rw [Nat.add_zero,extract_zero q] at u
      exact u.symm.trans t
    obtain ⟨L,l,hl⟩ := b.divide z
    exact ⟨L,l,fun a x y z => by rw [hb,hl,pow_succ,mul_assoc]⟩

theorem order_of_factor (p : Regular G) (h : ∀ a x y z, F a x y z = a^k * G a x y z) :
    Order k F := by
  intro i hi x y z
  simp only [h]
  exact extract_low (p.line var1 (cn1 x) (cn1 y) (cn1 z)) hi

theorem Regular.cancel (p : Regular F) (v : ∀ a x y z, a ≠ 0 → F a x y z = 0)
    (a x y z : ℂ) : F a x y z = 0 :=
  cancel_off (p.line var1 (cn1 x) (cn1 y) (cn1 z)) (fun t => v t x y z) a

structure Correspondence (F : Box) : Prop where
  reg : Regular F
  left : ∀ a x y z, F a x (x+a-y) z = -F a x y z
  right : ∀ a x y z, F a x y (x-z) = -F a x y z
  even : ∀ a x y z, F (-a) (-x) (-y) (-z) = F a x y z
  swap : ∀ a x y z, F a (x+a) (y+a) (z+a) = -F (-a) x z y

theorem Correspondence.at_zero (u : Correspondence F) (p : Regular G)
    (h : ∀ a x y z, F a x y z = a^k * G a x y z) : Mirrors (G 0) := by
  have l : Regular (fun a x y z => G a x (x+a-y) z + G a x y z) :=
    Poly.add (p.subst (.var 0) (.var 1) (((Poly.var 1).add (.var 0)).sub (.var 2)) (.var 3)) p
  have r : Regular (fun a x y z => G a x y (x-z) + G a x y z) :=
    Poly.add (p.subst (.var 0) (.var 1) (.var 2) ((Poly.var 1).sub (.var 3))) p
  constructor
  · intro x y z
    have b := l.cancel (fun a x y z ha => by
      apply mul_left_cancel₀ (pow_ne_zero k ha)
      rw [mul_add,← h,← h,u.left,neg_add_cancel,mul_zero]) 0 x y z
    rw [add_zero] at b
    exact eq_neg_of_add_eq_zero_left b
  · intro x y z
    exact eq_neg_of_add_eq_zero_left (r.cancel (fun a x y z ha => by
      apply mul_left_cancel₀ (pow_ne_zero k ha)
      rw [mul_add,← h,← h,u.right,neg_add_cancel,mul_zero]) 0 x y z)

#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Order.factor
end EdgeOrder
end Graph
end
end TasakaFour.EvenRows
