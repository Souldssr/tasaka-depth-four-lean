import FourTwoOrthogonal
import FourSideCap
import FourTwoUpper

/-! # A sharp cap in depth three when the alternating part is zero -/
namespace TasakaFour.Column
noncomputable section
open Finset BrownThree Moments LinearMap
variable {f g : Slice} {n s a b m x i j : ℕ} {q : Rows n}
namespace Triple
variable {W : Form}

/-- The complete alternation of a three-letter array vanishes. -/
def NoAlt (W : Form) : Prop := ∀ a b c, W a b c - W a c b + W b c a - W b a c +
    W c a b - W c b a = 0

theorem Full.middle_bound (e : Full W) (l : ∀ a b c, m<c → W a b c = 0) :
    ∀ a b c, m<b → W a b c = 0 := by
  intro a b c hb
  induction c using Nat.strong_induction_on generalizing b with
  | h c ih =>
    have v := e c b a
    have t : jump c b (fun i j => W a i j) = 0 := by
      apply jump_low
      intro i hi
      rw [l a i _ (by omega),ih i hi _ (by omega)]
    rw [jump_vanish (g:=fun i j => W i j b) (fun i j _ => by rw [l _ _ _ hb,l _ _ _ hb]),
      t,add_zero,add_zero] at v
    exact v

theorem Full.on_middle (e : Full W) (l : ∀ a b c, m<c → W a b c = 0)
    (x y : ℕ) : W x m y = -jump y x (fun i j => W i j m) := by
  have v := e y m x
  rw [jump_vanish (g:=fun i j => W x i j) (fun _ _ t =>
    (e.middle_bound l _ _ _ t).trans (l _ _ _ t).symm),add_zero] at v
  exact eq_neg_of_add_eq_zero_left v

theorem NoAlt.first_empty (u : NoAlt W) (e : Full W)
    (h : ∀ a b c, m<a → W a b c = 0)
    (l : ∀ a b c, m<c → W a b c = 0) (i j : ℕ) : W m i j = 0 := by
  apply two_disjoint (f:=W m) (g:=fun i j => W i j m) (s:=i+j) _ _ rfl
  · intro a b _
    have v := e a b m
    rw [jump_vanish (g:=fun i j => W i j b) (fun _ _ t =>
      (h _ _ _ t).trans (e.middle_bound l _ _ _ t).symm),add_zero] at v
    exact v
  intro a b _
  have v := u m a b
  rw [e.on_middle l a b,e.on_middle l b a] at v
  unfold two
  linear_combination v

theorem NoAlt.middle_two (u : NoAlt W) (e : Full W)
    (h : ∀ a b c, m<a → W a b c = 0)
    (l : ∀ a b c, m<c → W a b c = 0) (i j : ℕ) :
    two (fun a b => W a m b) i j = 0 := by
  have r (a b : ℕ) : W a m b - W b m a = W a b m - W b a m := by
    have v := u m a b
    rw [u.first_empty e h l,u.first_empty e h l] at v
    linear_combination -v
  rw [two,jump_eq (h:=fun a b => W a b m) (fun _ _ _ => r _ _),e.on_middle l,neg_add_cancel]

end Triple

#print axioms TasakaFour.Column.Triple.NoAlt.first_empty
#print axioms TasakaFour.Column.Triple.NoAlt.middle_two
end
end TasakaFour.Column
