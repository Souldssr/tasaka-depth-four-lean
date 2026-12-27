import FourShortRead

/-! # What remains at the last maximum after shortening the readings -/
namespace TasakaFour.Column.Recovery
noncomputable section
open Finset LinearMap
variable {n : ℕ} {q : Rows n}
open FaceConditions
variable {s m : ℕ} {F : Triple.Form}
variable {A B C D : ℕ}

theorem tri_or (hz : Vanishes (Z n) q) (p : Peaks q A B C D) (h : B<D ∨ C<D) :
    TriJac (n-D) (commFace q D) := by
  rcases h with h|h
  · exact tri_last hz p h
  refine ⟨?_,?_,?_,?_⟩
  · intro i j k ne
    by_contra b
    exact ne (by rw [comm_split,
      show leftFace q D i j k = 0 from not_not.mp (fun u => b (left_wt q D i j k u)),
      show rightFace q D i j k = 0 from not_not.mp (fun u => b (right_wt q D i j k u)),add_zero])
  · intro i j k
    unfold commFace frontComm
    ring
  · intro i j k
    unfold commFace frontComm
    ring
  intro a x y _
  have z (i j : ℕ) : third q D i j a = 0 :=
    not_not.mp fun he => h.not_ge (p.val _ _ _ _ he).2.2.1
  unfold commFace
  rw [← last_compare hz p,z,z,sub_zero]

theorem short_comm (hz : Vanishes (Z n) q) (z : shortRead n q = 0)
    (p : Peaks q A B C D) (ha : A ≤ D) (h : B<D ∨ C<D) :
    ∀ i j k, commFace q D i j k = 0 :=
  short_tip z p ha (p.caps hz).2 (tri_or hz p h)

theorem short_tie (hz : Vanishes (Z n) q) (z : shortRead n q = 0)
    (p : Peaks q A B C D) (ha : A ≤ D) : C=D := by
  rcases (p.caps hz).2.eq_or_lt with e|e
  · exact e
  have l := short_left z p e.le
  have r : edgeRead (rightFace q D) := by
    intro i j k ij jk
    have b := short_comm hz z p ha (Or.inr e) i j k
    rwa [comm_split,l _ _ _ ij jk,zero_add] at b
  obtain ⟨i,j,k,a,b,ne⟩ := sorted_last hz p e l r
  exact (ne (short_sorted z a b (lt_of_le_of_lt (p.val i j k D ne).2.2.1 e))).elim

theorem short_third (hz : Vanishes (Z n) q) (z : shortRead n q = 0)
    (p : Peaks q A B C D) (ha : A ≤ D) (h : B<D) (x y a : ℕ) :
    third q D x y a =
      lowerSum (level (leftFace q D) y) a x + lowerSum (level (leftFace q D) x) a y := by
  have e (i j k : ℕ) : values q k i j D - values q k j i D = leftFace q D i j k := by
    have w := short_comm hz z p ha (Or.inl h) i j k
    rw [comm_split,rightFace] at w
    linear_combination -w
  rw [third_move hz p,sub_eq_add_neg]
  simp only [jump,← sum_neg_distrib,lowerSum,level]
  congr 1
  · apply sum_congr rfl
    intro i _
    unfold leftFace
    ring
  · apply sum_congr rfl
    intro i _
    rw [e (a+y-i) i x]
    unfold leftFace
    ring

theorem short_active (hz : Vanishes (Z n) q) (z : shortRead n q = 0)
    (p : Peaks q A B C D) (ha : A ≤ D) (h : B<D) :
    ∃ i j k, leftFace q D i j k ≠ 0 := by
  obtain ⟨u,hu,b⟩ := p.third
  have v : third q D u.a u.b u.d ≠ 0 := by
    rw [third,← short_tie hz z p ha,← b,values_at]
    exact hu
  by_contra! zero
  apply v
  simp only [short_third hz z p ha h,lowerSum,level,zero,mul_zero,sum_const_zero,add_zero]

#print axioms TasakaFour.Column.Recovery.short_tie
#print axioms TasakaFour.Column.Recovery.short_third
#print axioms TasakaFour.Column.Recovery.short_active

end
end TasakaFour.Column.Recovery
