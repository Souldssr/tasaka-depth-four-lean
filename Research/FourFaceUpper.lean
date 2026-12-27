import FourTwoUpper

/-!
# The maximal active slice on the second face

If part is zero above m in its first variable then its last two variables
are bounded by m+1. The same cutoff on each variable holds for the skew
part of the last face in the first two slots. Both boundary values are
explicit.
-/
namespace TasakaFour.Column.FaceConditions
noncomputable section
open Finset
variable {n A m l r : ℕ} {q : Tensor}

def High (q : Tensor) (A m : ℕ) : Prop :=
  ∀ a b c, m < a → part q A a b c = 0

def skew (q : Tensor) (A i j k : ℕ) : ℚ := q i j k (A+1) - q j i k (A+1)

theorem High.mono (h : High q A m) (le : m ≤ l) : High q A l :=
  fun a b c gt => h a b c (by omega)

theorem skew_pair (a b c : ℕ) : skew q A a b c = -skew q A b a c := by
  unfold skew
  ring

theorem rest_skew (a b c : ℕ) :
    rest q A a b c - rest q A b a c =
    skew q A a b c - part q A a b c + part q A b a c := by
  unfold rest skew
  ring

variable (p : FaceConditions n A q)
include p

theorem part_moment (a b c : ℕ) :
    part q A a b c = ∑ i ∈ range b, bin b i * skew q A i (b+a-i) c := by
  rw [part,p.back,jump,← sum_neg_distrib]
  apply sum_congr rfl
  intro i _
  unfold skew
  ring

theorem high_second (h : High q A m) (a b c : ℕ) (gt : m+1 < b) :
    part q A a b c = 0 := by
  obtain ⟨b,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : b ≠ 0)
  rw [p.part_shift,h b _ _ (by omega),zero_div,mul_zero]

theorem high_third (h : High q A m) (a b c : ℕ) (gt : m+1 < c) :
    part q A a b c = 0 := by
  rw [p.part_sym,p.high_second h _ _ _ gt]

theorem skew_upper (h : High q A m) :
    ∀ i j k, m+1 < j → skew q A i j k = 0 := by
  intro i
  induction i using Nat.strong_induction_on with
  | h i ih =>
    intro j k gt
    have e := h (j-1) (i+1) k (by omega)
    rw [p.part_moment,sum_range_succ] at e
    have z : (∑ x ∈ range i, bin (i+1) x * skew q A x (i+1+(j-1)-x) k) = 0 := by
      apply sum_eq_zero
      intro x hx
      have := mem_range.mp hx
      rw [ih x this _ _ (by omega),mul_zero]
    rw [z,zero_add,show i+1+(j-1)-i=j by omega] at e
    exact (mul_eq_zero.mp e).resolve_left (adjacent_ne _)

theorem skew_end (h : High q A m) (i j k : ℕ) (gt : m+1 < k) :
    skew q A i j k = 0 := by
  apply sub_eq_zero.mpr
  apply jump_detect (fun a b => q a b k (A+1)) (i+j) _ i j rfl
  intro a b _
  have e := p.high_third h b a k gt
  rwa [part,p.back,neg_eq_zero] at e

theorem skew_top (h : High q A m) (i k : ℕ) :
    skew q A i (m+1) k = part q A m (i+1) k / bin (i+1) i := by
  have e := p.part_moment m (i+1) k
  rw [sum_range_succ] at e
  have z : (∑ x ∈ range i, bin (i+1) x * skew q A x (i+1+m-x) k) = 0 := by
    apply sum_eq_zero
    intro x hx
    have := mem_range.mp hx
    rw [p.skew_upper h _ _ _ (by omega),mul_zero]
  rw [z,zero_add,show i+1+m-i=m+1 by omega] at e
  rw [e,mul_div_cancel_left₀ _ (adjacent_ne _)]

theorem rest_top_diff (h : High q A m) (i k : ℕ) :
    rest q A i (m+1) k - rest q A (m+1) i k =
      (1-bin (m+1) m) * (part q A m (i+1) k / bin (i+1) i) := by
  rw [rest_skew,p.skew_top h,p.part_shift i m k,h (m+1) _ _ (by omega)]
  ring

#print axioms TasakaFour.Column.FaceConditions.skew_top
#print axioms TasakaFour.Column.FaceConditions.rest_top_diff

end
end TasakaFour.Column.FaceConditions
