import FourCompatible

/-! # A two-letter equation on each of the outside differences -/
namespace TasakaFour.Column
noncomputable section
open Finset Triple

def diffL (q : Tensor) (b c : ℕ) : Slice := fun i j => q b c i j - q c b i j
def diffR (q : Tensor) (b c : ℕ) : Slice := fun i j => q i j b c - q i j c b
def triL (q : Tensor) (d : ℕ) : Triple.Form := fun i j k => q i j k d
def triR (q : Tensor) (d : ℕ) : Triple.Form := q d
def two (f : Slice) (a d : ℕ) := f d a + jump a d f

theorem two_eq (f : Slice) (a d : ℕ) :
    two f a d = f a d + pair a (a+d) f := (jump_flip a d f).symm

theorem jump_sub (f g : Slice) (a b : ℕ) :
    jump a b (fun i j => f i j - g i j) = jump a b f - jump a b g := by
  unfold jump
  rw [← sum_sub_distrib]
  apply sum_congr rfl
  intro _ _
  ring

variable {q : Tensor} {n m S : ℕ}

theorem move_all (he : Equation n q) (hb : Box n m q) (a b c d : ℕ) :
    q b c d a + jump a b (fun i j => q i j c d) +
      jump a c (fun i j => q b i j d) + jump a d (fun i j => q b c i j) = 0 := by
  by_cases ht : a+b+c+d=n
  · exact move_to_end he a b c d ht
  have z (i j k l : ℕ) (hs : i+j+k+l=a+b+c+d) : q i j k l = 0 := by
    by_contra ne
    exact ht (hs.symm.trans (hb i j k l ne).1)
  have vanish (k : ℕ) (g : Slice)
      (h : ∀ i j, i+j=a+k → g i j = 0) : jump a k g = 0 := by
    unfold jump
    apply sum_eq_zero
    intro i hi
    have := mem_range.mp hi
    rw [h _ _ (by omega),h _ _ (by omega),sub_zero,mul_zero]
  rw [z _ _ _ _ (by omega),vanish b _ (fun i j _ => z i j c d (by omega)),
    vanish c _ (fun i j _ => z b i j d (by omega)),vanish d _ (fun i j _ => z b c i j (by omega))]
  simp

theorem outerL (he : Equation n q) (hb : Box n m q) (a b c d : ℕ) :
    two (diffL q b c) a d +
      jump a b (fun i j => Triple.cut (triL q d) i j c) -
      jump a c (fun i j => Triple.cut (triL q d) i j b) = 0 := by
  unfold two diffL Triple.cut triL
  rw [jump_sub,jump_sub,jump_sub]
  linear_combination move_all he hb a b c d - move_all he hb a c b d

theorem outerR (he : Equation n q) (hb : Box n m q) (a b c d : ℕ) :
    two (diffR q b c) a d + Triple.comm (triR q d) b c a +
      jump a b (fun i j => Triple.cut (triR q d) i j c) -
      jump a c (fun i j => Triple.cut (triR q d) i j b) = 0 := by
  unfold two diffR Triple.comm Triple.cut triR
  rw [jump_sub,jump_sub,jump_sub]
  linear_combination move_all he hb a d b c - move_all he hb a d c b

theorem compatibleL (he : Equation n q) (hb : Box n m q) (h : Above q S) (d : ℕ) :
    Compatible S (triL q d) := by
  refine ⟨fun a b c hs => h.left a b c d hs,fun a b c hs => h.mid a b c d hs,?_⟩
  intro a b c hs
  have v : diffL q b c = fun _ _ => 0 := by
    funext i j
    exact sub_eq_zero.mpr (h.left b c i j hs)
  have e := outerL he hb a b c d
  rw [v,show two (fun _ _ => 0) a d = 0 by simp [two,jump],zero_add] at e
  exact sub_eq_zero.mp e

theorem compatibleR (he : Equation n q) (hb : Box n m q) (h : Above q S) (d : ℕ) :
    Compatible S (triR q d) := by
  refine ⟨fun a b c hs => h.mid d a b c hs,fun a b c hs => h.right d a b c hs,?_⟩
  intro a b c hs
  have v : diffR q b c = fun _ _ => 0 := by
    funext i j
    exact sub_eq_zero.mpr (h.right i j b c hs)
  have k : Triple.comm (triR q d) b c a = 0 := by
    unfold Triple.comm Triple.cut triR
    rw [h.mid d b c a hs,h.right d a b c hs,sub_self]
  have e := outerR he hb a b c d
  rw [v,show two (fun _ _ => 0) a d = 0 by simp [two,jump],k,zero_add,zero_add] at e
  exact sub_eq_zero.mp e

#print axioms TasakaFour.Column.compatibleL
#print axioms TasakaFour.Column.compatibleR
end
end TasakaFour.Column
