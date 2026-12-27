import FourThreeAlternation

/-! # Adjacent maxima for a three-letter column with zero alternation -/
namespace TasakaFour.Column
noncomputable section
open Finset BrownThree Moments LinearMap
variable {f g : Slice} {n s a b m x i j : ℕ} {q : Rows n}
namespace Triple
open FaceConditions Recovery
variable {W : Form} {A B C : ℕ}

theorem Full.next_slot (e : Full W) (h : ∀ a b c, A<a → W a b c = 0) :
    ∀ a b c, A+1<b → W a b c = 0 := by
  intro i j k t
  have z : ∀ a x, A+1 ≤ x → jump a x (fun u v => W u v k) = 0 := by
    intro a x hx
    have r := e a k x
    rw [h _ _ _ (by omega),jump_vanish (g:=W x) (fun u v _ => by
      rw [h _ _ _ (by omega),h _ _ _ (by omega)]),add_zero,zero_add] at r
    exact r
  rw [(jump_cap _ _).mp z _ _ t,h _ _ _ (by omega)]

theorem NoAlt.last_empty (u : NoAlt W) (e : Full W)
    (h : ∀ a b c, m<a → W a b c = 0)
    (v : ∀ a b c, m≤b → W a b c = 0)
    (l : ∀ a b c, m+1<c → W a b c = 0) (i j : ℕ) : W i j (m+1) = 0 := by
  have top (a b : ℕ) : two (W m) a b = 0 := by
    have t := e a b m
    rw [jump_vanish (g:=fun i j => W i j b) (fun _ _ t =>
      (h _ _ _ t).trans (v _ _ _ t.le).symm),add_zero] at t
    exact t
  have s (a b : ℕ) : W a b (m+1) = W b a (m+1) := by
    have r := u (m+1) a b
    rw [h _ _ _ (by omega),h _ _ _ (by omega),v a (m+1) _ (by omega),v b (m+1) _ (by omega)] at r
    linarith
  have edge (a b : ℕ) : W m a (b+1) / bin (b+1) b = W a b (m+1) := by
    have t := e (b+1) m a
    have u1 (i j : ℕ) : W i j m - W j i m = W m j i - W m i j := by
      have r := u m i j
      rw [v i _ _ le_rfl,v j _ _ le_rfl] at r
      linarith
    rw [v a _ _ le_rfl,jump_eq (h:=fun i j => W m j i) (fun i j _ => u1 i j),
      jump_edge (W a) m b (fun i j hj => (l _ _ _ hj).trans (v _ _ _ (by omega)).symm),
      v a _ _ (by omega)] at t
    have k := top (b+1) a
    simp only [two,jump] at k t
    have p : ∑ i ∈ Finset.range (b+1), bin (b+1) i * (W m i (b+1+a-i) - W m (b+1+a-i) i) =
        - ∑ i ∈ Finset.range (b+1), bin (b+1) i * (W m (b+1+a-i) i - W m i (b+1+a-i)) := by
      rw [← sum_neg_distrib]
      apply sum_congr rfl
      intros
      ring
    apply (div_eq_iff (adjacent_ne b)).mpr
    linear_combination k + t - p
  have z := two_scaled_zero top (fun a b => by rw [edge,edge,s])
  rw [← edge,z,zero_div]

theorem NoAlt.limits (u : NoAlt W) (e : Full W)
    (h : ∀ a b c, A<a → W a b c = 0)
    (v : ∀ a b c, B<b → W a b c = 0)
    (l : ∀ a b c, C<c → W a b c = 0)
    (a : ∃ i j, W A i j ≠ 0) (b : ∃ i j, W i B j ≠ 0) (c : ∃ i j, W i j C ≠ 0) :
    A<C ∧ B≤A+1 ∧ B≤C ∧ C≤B+1 := by
  obtain ⟨r,t,x⟩ := a
  obtain ⟨k,d,y⟩ := b
  obtain ⟨i,j,z⟩ := c
  have w : A<C := lt_of_not_ge fun p =>
    x (u.first_empty e h (fun _ _ _ f => l _ _ _ (by omega)) _ _)
  refine ⟨w,le_of_not_gt (fun g => y (e.next_slot h _ _ _ g)),
    le_of_not_gt (fun g => y (e.middle_bound l _ _ _ g)),?_⟩
  by_contra! p
  obtain ⟨m,rfl⟩ : ∃ m, C=m+1 := Nat.exists_eq_succ_of_ne_zero (by omega)
  exact z (u.last_empty e (fun _ _ _ f => h _ _ _ (by omega))
    (fun _ _ _ f => v _ _ _ (by omega)) l _ _)

end Triple

#print axioms TasakaFour.Column.Triple.NoAlt.limits
end
end TasakaFour.Column
