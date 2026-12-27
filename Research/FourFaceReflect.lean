import FourTwoReflect

/-!
# Symmetry on a single maximal face

Interchanging the final two letters on the face d=m is enough
when the second index is strictly below m. Interchanging them
on the maximal first slice is also enough when the second index
does not exceed that first index.
-/
namespace TasakaFour.Column
noncomputable section
variable {n m : ℕ} {q : Tensor}

namespace Triple
variable {F : Form}

def Full (F : Form) : Prop := ∀ a b c,
  F c b a + jump a c (fun i j => F i j b) + jump a b (fun i j => F c i j) = 0

theorem Full.last (e : Full F) (h : ∀ i j k, F i j k = F i k j) :
    ∀ i j k, F i j k = 0 := by
  refine two_symmetric_zero F ?_ h
  intro a b c
  have r := e a c b
  rw [h b c a] at r
  rw [jump_vanish (g := fun i j => F b i j) (fun i j _ => h b i j),add_zero] at r
  exact r

theorem Full.first (e : Full F) (h : ∀ i j k, F i j k = F j i k) :
    ∀ i j k, F i j k = 0 := by
  have u := two_outer_zero (fun i j k => F k i j) (by
    intro a b c
    have r := e a b c
    rw [jump_vanish (g := fun i j => F i j b) (fun i j _ => h i j b),add_zero] at r
    exact r) (fun i j k => h _ _ _)
  exact fun i j k => u j k i

end Triple

theorem maximal_last_full (he : Equation n q) {u : ℕ} (hb : Box n u q)
    (tail : ∀ a b c d, q a b c d ≠ 0 → c ≤ m ∧ d ≤ m)
    (sym : ∀ a b c, q a b c m = q a b m c) : Triple.Full (triL q m) := by
  intro a b c
  have e := move_all he hb a c b m
  have z : jump a m (fun i j => q c b i j) = 0 := by
    apply jump_vanish
    intro i j hi
    have u (i j : ℕ) (h : m < i ∨ m < j) : q c b i j = 0 := by
      by_contra ne
      have := tail c b i j ne
      omega
    rw [u _ _ (by omega),u _ _ (by omega)]
  rw [z,add_zero,← sym] at e
  exact e

theorem maximal_last_zero (he : Equation n q) {u : ℕ} (hb : Box n u q)
    (tail : ∀ a b c d, q a b c d ≠ 0 → b < m ∧ c ≤ m ∧ d ≤ m)
    (sym : ∀ a b c, q a b c m = q a b m c) :
    ∀ a b c, q a b c m = 0 := by
  have eq := maximal_last_full he hb (fun a b c d e => (tail a b c d e).2) sym
  apply eq.first
  intro a b c
  unfold triL
  rw [sym,sym b a]
  by_cases ht : a+b+m+c=n
  · exact third_sym he (fun x y z t h =>
      ⟨(tail x y z t h).1,(tail x y z t h).2.1⟩) a b c ht
  have off (a b : ℕ) (h : a+b+m+c≠n) : q a b m c = 0 :=
    not_not.mp fun e => h (hb _ _ _ _ e).1
  rw [off a b ht,off b a (by omega)]

theorem maximal_first_zero (he : Equation n q) {u : ℕ} (hb : Box n u q)
    (head : ∀ a b c d, q a b c d ≠ 0 → a ≤ m ∧ b ≤ m)
    (sym : ∀ a b c, q m a b c = q m a c b) : ∀ a b c, q m a b c = 0 := by
  have eq : Triple.Full (q m) := by
    intro a b c
    have e := move_all he hb a m c b
    have z : jump a m (fun i j => q i j c b) = 0 := by
      apply jump_vanish
      intro i j hi
      have u (i j : ℕ) (h : m < i ∨ m < j) : q i j c b = 0 := by
        by_contra ne
        have := head i j c b ne
        omega
      rw [u _ _ (by omega),u _ _ (by omega)]
    rw [z,add_zero] at e
    exact e
  exact eq.last sym

#print axioms TasakaFour.Column.Triple.Full.last
#print axioms TasakaFour.Column.Triple.Full.first
#print axioms TasakaFour.Column.maximal_last_zero
#print axioms TasakaFour.Column.maximal_first_zero
end
end TasakaFour.Column
