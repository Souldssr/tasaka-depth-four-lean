import FourAltFaces

/-!
# A strictly triangular equation for the final face

When B < D, the third face is symmetric in the first two slots.
The alternating difference of its two defining equations consequently
involves only an ordinary three-letter commutator on the last face.
This conclusion does not require vanishing of the alternating test.
-/
namespace TasakaFour.Column.Recovery
noncomputable section
open Finset LinearMap
variable {n : ℕ} {p q : Rows n}
variable {A B C D : ℕ}

def triangular (s : ℕ) (H : Triple.Form) : Prop :=
  ∀ a x y, a+x+y=s →
    (∑ i ∈ range a, bin a i * (H i (a+x-i) y - H i (a+y-i) x)) = 0

theorem third_move (hz : Vanishes (Z n) q) (p : Peaks q A B C D) (x y a : ℕ) :
    third q D x y a =
      -jump a x (fun i j => values q i j y D) -
      jump a y (fun i j => values q x i j D) := by
  have e := move_all (equation_of_column hz) (unbounded_box q) a x y D
  have z : jump a D (fun i j => values q x y i j) = 0 := by
    have hd := (p.caps hz).2
    have l (i j : ℕ) (h : D < i ∨ D < j) : values q x y i j = 0 := by
      by_contra ne
      have := p.val _ _ _ _ ne
      omega
    apply jump_vanish
    intro i j hi
    rw [l _ _ (by omega),l _ _ (by omega)]
  rw [z] at e
  unfold third
  linear_combination e

theorem last_compare (hz : Vanishes (Z n) q) (p : Peaks q A B C D)
    (a x y : ℕ) :
    third q D x y a - third q D y x a =
      ∑ i ∈ range a, bin a i * (frontComm (values q) i (a+x-i) y D -
        frontComm (values q) i (a+y-i) x D) := by
  rw [third_move hz p,third_move hz p]
  simp only [jump,← sum_neg_distrib,← sum_sub_distrib]
  apply sum_congr rfl
  intro i _
  unfold frontComm
  ring

theorem last_triangular (hz : Vanishes (Z n) q) (p : Peaks q A B C D)
    (lt : B < D) :
    triangular (n-D) (fun i j k => frontComm (values q) i j k D) := by
  intro a x y _
  rw [← last_compare hz p,third_symm hz p lt x y,sub_self]

theorem triangular_first {s : ℕ} {H : Triple.Form} (h : triangular s H)
    {l x y : ℕ} (ht : l+1+x+y=s) (z : ∀ i j k, i < l → H i j k = 0) :
    H l (x+1) y = H l (y+1) x := by
  have e := h (l+1) x y ht
  rw [sum_range_succ] at e
  have t : (∑ i ∈ range l, bin (l+1) i *
      (H i (l+1+x-i) y - H i (l+1+y-i) x)) = 0 := by
    apply sum_eq_zero
    intro i hi
    rw [z _ _ _ (mem_range.mp hi),z _ _ _ (mem_range.mp hi),sub_zero,mul_zero]
  rw [t,zero_add,show l+1+x-l=x+1 by omega,show l+1+y-l=y+1 by omega] at e
  exact sub_eq_zero.mp ((mul_eq_zero.mp e).resolve_left (by have := bin_next_gt l; linarith))

theorem face_reflect (hz : Vanishes (Z n) q) (p : Peaks q A B C D) (lt : B < D)
    {x y : ℕ} (ht : x+y+1+D=n) :
    frontComm (values q) 0 (x+1) y D = frontComm (values q) 0 (y+1) x D :=
  triangular_first (last_triangular hz p lt) (l:=0) (x:=x) (y:=y)
    (by omega) (by intro i _ _ hi; omega)

#print axioms TasakaFour.Column.Recovery.last_triangular
#print axioms TasakaFour.Column.Recovery.face_reflect

end
end TasakaFour.Column.Recovery
