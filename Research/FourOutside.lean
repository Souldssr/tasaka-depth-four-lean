import FourBoxRim

/-! # Recovering the moments above the last face

The third face is symmetric and the corners vanish if one of
the two interior maxima is strictly smaller than the last.
The descent also applies to ties with those same two properties.
-/
namespace TasakaFour.Column.Recovery
noncomputable section
open Finset LinearMap
variable {n : ℕ} {q : Rows n}
open FaceConditions
variable {s m : ℕ} {F : Triple.Form}
variable {A B C D : ℕ}

def ThirdEven (q : Rows n) (D : ℕ) : Prop :=
  ∀ x y a, third q D x y a = third q D y x a

theorem tri_of_thirds (hz : Vanishes (Z n) q) (p : Peaks q A B C D) (h : ThirdEven q D) :
    TriJac (n-D) (commFace q D) := by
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
  unfold commFace
  rw [← last_compare hz p,h x y,sub_self]

structure Isolated (q : Rows n) (A B C D : ℕ) : Prop extends Peaks q A B C D where
  hz : Vanishes (Z n) q
  first_le : A≤D
  second_le : B≤D
  gap : B<D ∨ C<D ∨ (ThirdEven q D ∧
    ∀ x i, values q x i D D = 0 ∧ values q x D i D = 0)
  large : 3 ≤ D

def PanelsZero (q : Rows n) (D : ℕ) : Prop :=
  ∀ r k, r+k+D=n → 0<r → 3*r<4*(k+1) → k<D →
    stamp r (panelMap n k D q) = 0

namespace Isolated
variable (p : Isolated q A B C D)
include p

theorem box : Box n D (values q) := by
  intro i j k d ne
  have := p.val i j k d ne
  have := p.first_le
  have := p.second_le
  have := (p.caps p.hz).2
  exact ⟨(unbounded_box q _ _ _ _ ne).1,by omega,by omega,by omega,by omega⟩

theorem limits : D ≤ n ∧ n < 3*D := by
  obtain ⟨u,h,e⟩ := p.last
  have := u.total
  refine ⟨by omega,?_⟩
  by_contra! le
  have z : q=0 := bounded_zero p.hz (fun v hv =>
    (p.box v.a v.b v.c v.d (by rwa [values_at])).2) le
  exact h (by rw [z]; rfl)

theorem thirds (i j k : ℕ) : third q D i j k = third q D j i k := by
  rcases p.gap with h|h|h
  · exact third_symm p.hz p.toPeaks h i j k
  · have v (a b : ℕ) : third q D a b k = 0 :=
      not_not.mp fun ne => h.not_ge (p.val _ _ _ _ ne).2.2.1
    rw [v,v]
  exact h.1 i j k

theorem mid_zero (small : B<D ∨ C<D) (i a : ℕ) : third q D i (D-1) a = 0 := by
  rcases small with h|h
  · have t := top_two (equation_of_column p.hz) p.box (end_zero p.hz) p.large
    have := p.large
    rw [third,t.mid _ _ _ _ (by omega)]
    exact not_not.mp fun ne => h.not_ge (p.val _ _ _ _ ne).2.1
  exact not_not.mp fun ne => h.not_ge (p.val _ _ _ _ ne).2.2.1

theorem last_edge (i j : ℕ) : values q i j D D = values q i D j D := by
  by_cases small : B<D ∨ C<D
  case neg =>
    rcases p.gap with b|c|e
    · exact (small (Or.inl b)).elim
    · exact (small (Or.inr c)).elim
    exact (e.2 i j).1.trans (e.2 i j).2.symm
  have h (a b : ℕ) : values q a b (D-1) D = values q b a (D-1) D := by
    rw [rim_swap p.hz p.toPeaks a b _ (by omega),
      rim_swap p.hz p.toPeaks b a _ (by omega)]
    exact p.thirds _ _ _
  have l := p.large
  have e := third_move p.hz p.toPeaks i (D-1) (j+1)
  have v : jump (j+1) i (fun a b => values q a b (D-1) D) = 0 :=
    jump_vanish fun a b _ => h a b
  rw [p.mid_zero small,v,jump,sum_range_succ] at e
  have w : (∑ a ∈ Finset.range j, bin (j+1) a *
      (values q i (j+1+(D-1)-a) a D - values q i a (j+1+(D-1)-a) D)) = 0 := by
    have z (b c : ℕ) (g : D<b ∨ D<c) : values q i b c D = 0 := by
      by_contra ne
      have := p.box _ _ _ _ ne
      omega
    apply sum_eq_zero
    intro a ha
    have := mem_range.mp ha
    rw [z _ _ (by omega),z _ _ (by omega),sub_zero,mul_zero]
  rw [w,zero_add,show j+1+(D-1)-j=D by omega] at e
  exact (sub_eq_zero.mp ((mul_eq_zero.mp (show bin (j+1) j *
    (values q i D j D - values q i j D D)=0 by linear_combination e)).resolve_left
      (adjacent_ne j))).symm

theorem last_rim (i j k : ℕ) (e : i+j+k+D=n)
    (h : D ≤ 3*k) (a : D ≤ k+i+1) (b : D ≤ k+j+1) :
    values q i j k D = third q D i j k :=
  (box_rim (S:=k+D) (equation_of_column p.hz) p.box (end_zero p.hz) p.large
    i j (by omega) (by omega) (by omega) (by omega) k D rfl).2.2

theorem left_rim (i j k : ℕ) (e : i+j+k+D=n)
    (h : D ≤ 3*k) (a : D ≤ k+i+1) (b : D ≤ k+j+1) :
    leftFace q D i j k = 0 := by
  rw [leftFace,p.last_rim i j k e h a b,p.last_rim j i k (by omega) h b a,
    p.thirds i j k,sub_self]

theorem comm_zero (z : PanelsZero q D) (i j k : ℕ) : commFace q D i j k = 0 := by
  have t := tri_of_thirds p.hz p.toPeaks p.thirds
  by_contra bad
  obtain ⟨m,c,x,y,u⟩ := t.peak ⟨i,j,k,bad⟩
  have b : m<D := by
    by_contra! g
    have v (a b d : ℕ) (h : D < a ∨ D < b ∨ D < d) : values q a b d D = 0 := by
      by_contra ne
      have := p.box _ _ _ _ ne
      omega
    apply u
    rw [commFace,frontComm,v x _ _ (by omega),v (m+1) _ _ (by omega),
      v y x _ (by omega),v y _ _ (by omega)]
    ring
  obtain ⟨a,b',e,ab,w,ne⟩ := t.top_quarter c ⟨x,y,u⟩
  have := p.limits
  exact ne (stamp_zero (f:=level (commFace q D) m) (fun a b => t.skew a b m)
    (t.scale c) (z (a+b') m (by omega) (by omega) (by omega) b) a b' rfl)

variable (z : PanelsZero q D)
include z

omit z in
theorem third_ge (x y a : ℕ) (h : D ≤ a) : third q D x y a = 0 := by
  rcases h.eq_or_lt with eq|lt
  · subst a
    have v : values q x y D D = 0 := by
      rcases p.gap with b|c|e
      · rw [p.last_edge]
        exact not_not.mp fun ne => b.not_ge (p.val _ _ _ _ ne).2.1
      · exact not_not.mp fun ne => c.not_ge (p.val _ _ _ _ ne).2.2.1
      exact (e.2 x y).1
    exact v
  exact not_not.mp fun ne => lt.not_ge (p.val _ _ _ _ ne).2.2.2

theorem early (i j k : ℕ) (h : D ≤ j) : values q i j k D = values q j i k D := by
  rcases h.eq_or_lt with eq|lt
  · subst j
    have e := p.comm_zero z i D k
    rw [commFace,frontComm,p.last_edge] at e
    linear_combination e
  have l : values q i j k D = 0 := not_not.mp fun ne => lt.not_ge (p.box _ _ _ _ ne).2.2.1
  have r : values q j i k D = 0 := not_not.mp fun ne => lt.not_ge (p.box _ _ _ _ ne).2.1
  rw [l,r]

theorem third_eq (x y a : ℕ) :
    third q D x y a =
      lowerSum (level (leftFace q D) y) a x + lowerSum (level (leftFace q D) x) a y := by
  have e (i j k : ℕ) : values q k i j D - values q k j i D = leftFace q D i j k := by
    have w := p.comm_zero z i j k
    rw [comm_split,rightFace] at w
    linear_combination -w
  rw [third_move p.hz p.toPeaks,sub_eq_add_neg]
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

theorem outside {a x y : ℕ} (ha : D ≤ a) (hx : x ≤ y)
    (ih : ∀ t, t < y → ∀ i j, leftFace q D i j t = 0) :
    pair a (a+x) (fun i j => values q i j y D) = 0 := by
  have v := p.third_eq z x y a
  rw [p.third_ge _ _ _ ha] at v
  have t : lowerSum (level (leftFace q D) y) a x = 0 := by
    rcases hx.eq_or_lt with rfl|lt
    · linarith
    have u : lowerSum (level (leftFace q D) x) a y = 0 := by
      apply sum_eq_zero
      intro i _
      rw [level,ih x lt,mul_zero]
    rw [u] at v
    linarith
  have h := jump_flip a x (fun i j => values q i j y D)
  rw [p.early z x a y ha] at h
  refine (add_left_cancel h).trans ?_
  have w : jump a x (fun i j => values q i j y D) =
      -lowerSum (level (leftFace q D) y) a x := by
    rw [jump,lowerSum,← sum_neg_distrib]
    apply sum_congr rfl
    intro i _
    unfold level leftFace
    ring
  rw [w,t,neg_zero]

end Isolated

#print axioms TasakaFour.Column.Recovery.Isolated.comm_zero
#print axioms TasakaFour.Column.Recovery.Isolated.outside


end
end TasakaFour.Column.Recovery
