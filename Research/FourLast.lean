import FourTail
import FourFront

/-!
# The leading slice with the largest entry in the last slot

The slice with the same entry in position three is determined by the
last slice. The corresponding statement at position two involves the
two-letter operator on the remaining pair.
-/
namespace TasakaFour.Column
noncomputable section
open Finset
variable {n m : ℕ} {q : Tensor}

def jump (a k : ℕ) (g : Slice) : ℚ :=
  ∑ i ∈ range a, bin a i * (g (a+k-i) i - g i (a+k-i))

theorem jump_flip (a k : ℕ) (g : Slice) :
    g a k + pair a (a+k) g = g k a + jump a k g := advance a k g

theorem jump_vanish {a k : ℕ} {g : Slice}
    (h : ∀ i j, k < i → g i j = g j i) : jump a k g = 0 := by
  unfold jump
  apply sum_eq_zero
  intro i hi
  have := mem_range.mp hi
  rw [h (a+k-i) i (by omega),sub_self,mul_zero]

theorem move_to_end (he : Equation n q) (a b c d : ℕ) (ht : a+b+c+d=n) :
    q b c d a + jump a b (fun i j => q i j c d) +
      jump a c (fun i j => q b i j d) + jump a d (fun i j => q b c i j) = 0 := by
  have t := he a b c d ht
  have i := jump_flip a b (fun i j => q i j c d)
  have j := jump_flip a c (fun i j => q b i j d)
  have k := jump_flip a d (fun i j => q b c i j)
  linear_combination t - i - j - k

/-- Values with the maximum in slot three are determined on the entire
face, including the overlap where the last two entries are equal. -/
theorem last_face (he : Equation n q)
    (hm : ∀ a b c d, q a b c d ≠ 0 → c ≤ m ∧ d ≤ m)
    (a b c : ℕ) (ht : a+b+c+m=n) :
    q b c m a = -jump a b (fun i j => q i j c m) - jump a c (fun i j => q b i j m) := by
  have v : jump a m (fun i j => q b c i j) = 0 := by
    apply jump_vanish
    intro i j hi
    have l : q b c i j = 0 := by
      by_contra h
      exact hi.not_ge (hm _ _ _ _ h).1
    have r : q b c j i = 0 := by
      by_contra h
      exact hi.not_ge (hm _ _ _ _ h).2
    exact l.trans r.symm
  linear_combination move_to_end he a b c m ht - v

theorem second_face (he : Equation n q) (hm : Tail m q)
    (a b d : ℕ) (ht : a+b+m+d=n) :
    q b m a d + pair a (a+d) (fun i j => q b m i j) =
      -jump a b (fun i j => q i j m d) := by
  have v : jump a m (fun i j => q b i j d) = 0 := by
    apply jump_vanish
    intro i j hi
    have l : q b i j d = 0 := by
      by_contra h
      exact hi.not_ge (hm _ _ _ _ h).1
    have r : q b j i d = 0 := by
      by_contra h
      exact hi.not_ge (hm _ _ _ _ h).2.1
    exact l.trans r.symm
  have i := jump_flip a b (fun i j => q i j m d)
  have j := jump_flip a m (fun i j => q b i j d)
  linear_combination he a b m d ht - i - j - v

/-- A three-way overlap only involves the first adjacent difference. -/
theorem corner (he : Equation n q) (hm : Tail m q)
    (a b : ℕ) (ht : a+b+m+m=n) :
    q b m m a = -jump a b (fun i j => q i j m m) := by
  rw [last_face he (fun i j k l h => (hm i j k l h).2) a b m ht]
  have v : jump a m (fun i j => q b i j m) = 0 := by
    apply jump_vanish
    intro i j hi
    have l : q b i j m = 0 := by
      by_contra h
      exact hi.not_ge (hm _ _ _ _ h).1
    have r : q b j i m = 0 := by
      by_contra h
      exact hi.not_ge (hm _ _ _ _ h).2.1
    exact l.trans r.symm
  rw [v,sub_zero]

#print axioms TasakaFour.Column.last_face
#print axioms TasakaFour.Column.second_face
#print axioms TasakaFour.Column.corner
end
end TasakaFour.Column
