import FourFaceUpper

/-!
# Elimination above the largest active slice

Write W for the binary null vector obtained on subtracting the second
face from the last. At and above the last active index m of U, the
shifted reflection is forced on W_{m+1}. This is the weighted version
of the upper-face argument.
-/
namespace TasakaFour.Column.FaceConditions
noncomputable section
open Finset
variable {n A m l r : ℕ} {q : Tensor}

def Cut (q : Tensor) (A m : ℕ) : Prop :=
  ∀ i j k, m+1 < j → rest q A i j k = 0

variable (p : FaceConditions n A q)
include p

theorem rest_end (h : High q A m) (i j : ℕ) :
    rest q A i j (m+2) = rest q A j i (m+2) := by
  apply sub_eq_zero.mp
  rw [rest_skew,p.skew_end h _ _ _ (by omega),p.high_third h _ _ _ (by omega),
    p.high_third h _ _ _ (by omega)]
  ring

theorem rest_boundary (h : High q A m) (c : Cut q A m) (i j : ℕ) :
    rest q A (m+1) i (j+1) / bin (j+1) j =
    rest q A i j (m+2) + (bin (m+1) m-1) * part q A m (i+1) (j+1) /
      (bin (i+1) i * bin (j+1) j) := by
  have e := p.rest_top_diff h i (j+1)
  rw [two_boundary (p.rest_kernel i) (c i)] at e
  rw [show rest q A (m+1) i (j+1) =
      bin (j+1) j * rest q A i j (m+2) -
      (1-bin (m+1) m) * (part q A m (i+1) (j+1) / bin (i+1) i) by linear_combination -e,
    sub_div,mul_div_cancel_left₀ _ (adjacent_ne _),← mul_div_assoc,div_div]
  ring

theorem rest_at_high (h : High q A m) (c : Cut q A m) :
    ∀ i j, rest q A (m+1) i j = 0 := by
  apply two_scaled_zero (p.rest_kernel _)
  intro i j
  rw [p.rest_boundary h c,p.rest_boundary h c,p.rest_end h i j,p.part_sym m (i+1),
    mul_comm (bin (i+1) i)]

theorem descend (h : High q A m) (c : Cut q A (m+1)) : Cut q A m := by
  intro i j k gt
  rcases eq_or_lt_of_le (show m+2 ≤ j by omega) with t|t
  · subst j
    have a := h.mono (l:=m+1) (by omega)
    have r := p.rest_top_diff a i k
    rw [p.rest_at_high a c,h _ _ _ (by omega),zero_div,mul_zero,sub_zero] at r
    exact r
  exact c _ _ _ t

theorem cut (h : High q A m) : Cut q A m := by
  suffices ∀ t r, High q A r → A ≤ r+t → Cut q A r from this A m h (by omega)
  intro t
  induction t with
  | zero =>
    intro r _ b i j k gt
    have z : q i j k (A+1) = 0 := by
      by_contra ne
      have := p.box _ _ _ _ ne
      omega
    have u : q i (A+1) j k = 0 := by
      by_contra ne
      have := p.box _ _ _ _ ne
      omega
    rw [rest,part,z,u,sub_zero]
  | succ t ih =>
    intro r hr b
    exact p.descend hr (ih (r+1) (hr.mono (by omega)) (by omega))

theorem rest_upper_zero (h : High q A m) (i j k : ℕ) (lt : m < i) :
    rest q A i j k = 0 := by
  have l := h.mono (l:=i-1) (by omega)
  simpa only [show i-1+1=i by omega] using p.rest_at_high l (p.cut l) j k

theorem rest_upper_edge (h : High q A m) (i k : ℕ) :
    rest q A i (m+1) k =
      (1-bin (m+1) m) * (part q A m (i+1) k / bin (i+1) i) := by
  have r := p.rest_top_diff h i k
  rwa [p.rest_upper_zero h (m+1) _ _ (by omega),sub_zero] at r

theorem rest_upper_end (h : High q A m) (i j : ℕ) :
    rest q A i j (m+2) =
      (1-bin (m+1) m) * part q A m (i+1) (j+1) / (bin (i+1) i * bin (j+1) j) := by
  have e := p.rest_boundary h (p.cut h) i j
  rw [p.rest_upper_zero h (m+1) _ _ (by omega),zero_div] at e
  linear_combination -e

#print axioms TasakaFour.Column.FaceConditions.cut
#print axioms TasakaFour.Column.FaceConditions.rest_upper_zero
#print axioms TasakaFour.Column.FaceConditions.rest_upper_end

end
end TasakaFour.Column.FaceConditions
