import FourAvoid

/-!
# One-step reflection of a two-letter right null vector

If two f=0 and f is symmetric about the shifted diagonal,
the last coefficient of each new triangular row exceeds one.
This also rules out a three-letter tensor which solves the
two-letter system in its first pair and is symmetric in its last pair.
-/
namespace TasakaFour.Column
noncomputable section
open Finset
variable {f : Slice}

theorem bin_next_gt (i : ℕ) : 1 < bin (i+1) i := by
  unfold bin
  have h : 1 < Nat.choose (2*(i+1+1)) (2*(i+1)) := by
    rw [show 2*(i+1+1)=(2*i+3).succ by omega,show 2*(i+1)=(2*i+1).succ by omega,
      Nat.choose_succ_succ]
    have := Nat.choose_pos (by omega : 2*i+1 ≤ 2*i+3)
    have := Nat.choose_pos (by omega : (2*i+1).succ ≤ 2*i+3)
    omega
  exact_mod_cast h

theorem two_second_low (eq : ∀ i j, two f i j = 0) {l : ℕ}
    (lo : ∀ i j, i<l → f i j = 0) : ∀ i j, i ≤ l → f j i = 0 := by
  intro i
  induction i using Nat.strong_induction_on with
  | h i ih =>
    intro j hi
    have e := eq i j
    have z : jump i j f = 0 := by
      apply jump_low
      intro k hk
      rw [ih _ hk _ (by omega),lo _ _ (by omega)]
    rwa [two,z,add_zero] at e

theorem two_lead (eq : ∀ i j, two f i j = 0) {l : ℕ}
    (lo : ∀ i j, i<l → f i j = 0) (x : ℕ) :
    f x (l+1) = bin (l+1) l * f l (x+1) := by
  have e := eq (l+1) x
  rw [two,jump,sum_range_succ] at e
  have z : ∑ i ∈ range l, bin (l+1) i * (f (l+1+x-i) i - f i (l+1+x-i)) = 0 := by
    apply sum_eq_zero
    intro i hi
    have := mem_range.mp hi
    rw [two_second_low eq lo i _ (by omega),lo i _ this,sub_zero,mul_zero]
  rw [z,show l+1+x-l=x+1 by omega,two_second_low eq lo l _ le_rfl] at e
  linear_combination e

theorem two_reflection (eq : ∀ i j, two f i j = 0)
    (refl : ∀ i j, f i (j+1) = f j (i+1)) : ∀ i j, f i j = 0 := by
  intro i
  induction i using Nat.strong_induction_on with
  | h i ih =>
    intro j
    cases j with
    | zero => exact two_second_low eq (l := 0) (by intro a _ h; omega) 0 i le_rfl
    | succ j =>
      have e := two_lead eq (l := i) (fun k t h => ih k h t) j
      rw [← refl i j] at e
      have p : bin (i+1) i - 1 ≠ 0 := (sub_pos.mpr (bin_next_gt i)).ne'
      apply (mul_eq_zero.mp (show (bin (i+1) i - 1)*f i (j+1)=0 by linear_combination -e)).resolve_left p

theorem two_symmetric_zero (F : Triple.Form)
    (eq : ∀ a b c, two (fun i j => F i j c) a b = 0)
    (sym : ∀ a b c, F a b c = F a c b) : ∀ i j k, F i j k = 0 := by
  intro i
  induction i using Nat.strong_induction_on with
  | h i ih =>
    have lo (c a b : ℕ) (h : a < i) : F a b c = 0 := ih a h b c
    have lead (x k : ℕ) : F x k (i+1) = bin (i+1) i * F i (x+1) k := by
      rw [sym x k]
      exact two_lead (f := fun a b => F a b k) (fun a b => eq a b k) (lo k) x
    have r (a b : ℕ) : F a (b+1) (i+1) = F b (a+1) (i+1) := by
      rw [lead,lead,sym i (a+1) (b+1)]
    have z := two_reflection (f := fun a b => F a b (i+1)) (fun a b => eq a b (i+1)) r
    intro j k
    cases j with
    | zero =>
      exact two_second_low (f := fun a b => F a b k) (fun a b => eq a b k) (lo k) 0 i (by omega)
    | succ j =>
      exact (mul_eq_zero.mp ((lead j k).symm.trans (z j k))).resolve_left (by
        have := bin_next_gt i; linarith)

theorem two_outer_zero (F : Triple.Form)
    (eq : ∀ a b c, two (fun i j => F i j c) a b = 0)
    (sym : ∀ a b c, F a b c = F c b a) : ∀ i j k, F i j k = 0 := by
  intro i
  induction i using Nat.strong_induction_on with
  | h i ih =>
    have lo (c a b : ℕ) (h : a < i) : F a b c = 0 := ih a h b c
    have lead (x k : ℕ) : F x (i+1) k = bin (i+1) i * F i (x+1) k :=
      two_lead (f := fun a b => F a b k) (fun a b => eq a b k) (lo k) x
    have r (a b : ℕ) : F a (b+1) i = F b (a+1) i := by
      have e := sym b (i+1) a
      rw [lead,lead,sym i _ a,sym i _ b] at e
      exact mul_left_cancel₀ (by have := bin_next_gt i; linarith : bin (i+1) i ≠ 0) e
    intro j k
    rw [sym i j k]
    exact two_reflection (f := fun a b => F a b i) (fun a b => eq a b i) r k j

#print axioms TasakaFour.Column.two_outer_zero
#print axioms TasakaFour.Column.two_lead
#print axioms TasakaFour.Column.two_reflection
#print axioms TasakaFour.Column.two_symmetric_zero
end
end TasakaFour.Column
