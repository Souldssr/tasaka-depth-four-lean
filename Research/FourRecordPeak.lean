import FourRecordTie

/-! # Support of the remaining third face

At a tie with B < D, the largest skew pair on the last face is
one step above the largest of the first two entries on the third
face. Their coefficients differ by an explicit binomial.
-/
namespace TasakaFour.Column.Recovery
noncomputable section
open Finset LinearMap
variable {n : ℕ} {q : Rows n}
open FaceConditions
variable {s m : ℕ} {F : Triple.Form}
variable {A B C D : ℕ}

theorem record_third (hz : Vanishes (Z n) q) (z : record n q = 0)
    (p : Peaks q A B C D) (h : B<D) (x y a : ℕ) :
    third q D x y a =
      lowerSum (level (leftFace q D) y) a x + lowerSum (level (leftFace q D) x) a y := by
  have e (i j k : ℕ) : values q k i j D - values q k j i D = leftFace q D i j k := by
    have w := record_comm hz p z (Or.inl h) i j k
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

theorem record_active (hz : Vanishes (Z n) q) (z : record n q = 0)
    (p : Peaks q A B C D) (h : B<D) :
    ∃ i j k, leftFace q D i j k ≠ 0 := by
  obtain ⟨u,hu,b⟩ := p.third
  have v : third q D u.a u.b u.d ≠ 0 := by
    rw [third,← record_tie hz p z,← b,values_at]
    exact hu
  by_contra! zero
  apply v
  simp only [record_third hz z p h,lowerSum,level,zero,mul_zero,sum_const_zero,add_zero]


theorem pair_peak (wt : ∀ i j k, F i j k ≠ 0 → i+j+k=s)
    (sk : ∀ i j k, F i j k = -F j i k) (a : ∃ i j k, F i j k ≠ 0) :
    ∃ m, capped (m+1) F ∧ ∃ i j, F i (m+1) j ≠ 0 := by
  classical
  obtain ⟨x,y,z,h⟩ := a
  let v := (Finset.range (s+1)).filter fun j => ∃ i k, F i j k ≠ 0
  have mem (i j k : ℕ) (ne : F i j k ≠ 0) : j ∈ v :=
    mem_filter.mpr ⟨mem_range.mpr (by have := wt _ _ _ ne; omega),i,k,ne⟩
  have rev (i j k : ℕ) (ne : F i j k ≠ 0) : i ∈ v :=
    mem j i k (fun b => by apply ne; rw [sk,b,neg_zero])
  have hv : v.Nonempty := ⟨y,mem x y z h⟩
  have pos : v.max' hv ≠ 0 := by
    have := le_max' v _ (mem x y z h)
    have := le_max' v _ (rev x y z h)
    intro b
    have eq : x=y := by omega
    rw [eq] at h
    exact h (neg_eq_self.mp (sk y y z).symm)
  obtain ⟨m,e⟩ := Nat.exists_eq_succ_of_ne_zero pos
  refine ⟨m,?_,?_⟩
  · intro i j k bad
    by_contra ne
    have := le_max' v _ (mem i j k ne)
    have := le_max' v _ (rev i j k ne)
    omega
  · have t := (mem_filter.mp (max'_mem v hv)).2
    rw [e] at t
    exact t


theorem edge_stop (h : edgeRead F) (sk : ∀ i j k, F i j k = -F j i k)
    (cap : capped (m+1) F) (i j k : ℕ) (hk : m ≤ k) : F i j k = 0 := by
  have z (x y : ℕ) (e : x<y) : F x y k = 0 := by
    rcases le_or_gt y (m+1) with t|t
    · exact h x y k e (by omega)
    exact cap _ _ _ (Or.inr t)
  rcases lt_trichotomy i j with l|rfl|l
  · exact z _ _ l
  · exact neg_eq_self.mp (sk i i k).symm
  rw [sk,z _ _ l,neg_zero]

theorem left_sk (q : Rows n) (D i j k : ℕ) :
    leftFace q D i j k = -leftFace q D j i k := by unfold leftFace; ring

section
variable (hz : Vanishes (Z n) q) (p : Peaks q A B C D) (z : record n q = 0)
    (lt : B<D) (cap : capped (m+1) (leftFace q D))
include hz p z lt cap

theorem third_cap (x y t : ℕ) (e : m<x) : third q D x y t = 0 := by
  have h := edge_stop (record_edge hz p z (Or.inl lt)) (left_sk q D) cap
  rw [record_third hz z p lt]
  have a : lowerSum (level (leftFace q D) y) t x = 0 := by
    apply sum_eq_zero
    intro i hi
    have := mem_range.mp hi
    rw [level,cap _ _ _ (by omega),mul_zero]
  have b : lowerSum (level (leftFace q D) x) t y = 0 := by
    apply sum_eq_zero
    intro i _
    rw [level,h _ _ x e.le,mul_zero]
  rw [a,b,add_zero]

theorem third_value (i k : ℕ) :
    third q D m k (i+1) = bin (i+1) i * leftFace q D i (m+1) k := by
  have h := edge_stop (record_edge hz p z (Or.inl lt)) (left_sk q D) cap
  rw [record_third hz z p lt]
  have b : lowerSum (level (leftFace q D) m) (i+1) k = 0 := by
    apply sum_eq_zero
    intro l _
    rw [level,h _ _ m le_rfl,mul_zero]
  rw [b,add_zero,lowerSum,sum_range_succ]
  have a : (∑ l ∈ Finset.range i, bin (i+1) l * level (leftFace q D) k l (i+1+m-l)) = 0 := by
    apply sum_eq_zero
    intro l hl
    have := mem_range.mp hl
    rw [level,cap _ _ _ (by omega),mul_zero]
  rw [a,zero_add,show i+1+m-i=m+1 by omega]
  rfl

end

theorem record_witness (hz : Vanishes (Z n) q) (p : Peaks q A B C D) (z : record n q = 0)
    (lt : B<D) :
    ∃ m i k, capped (m+1) (leftFace q D) ∧ k<m ∧ i≤m ∧ m≤B ∧ m≤A ∧
      i+m+1+k+D=n ∧ leftFace q D i (m+1) k ≠ 0 ∧ third q D m k (i+1) ≠ 0 := by
  obtain ⟨m,c,i,k,h⟩ := pair_peak (left_wt q D) (left_sk q D) (record_active hz z p lt)
  have j : i≤m := by
    by_contra! e
    rcases (show i=m+1 ∨ m+1 < i by omega) with r|r
    · rw [r] at h
      exact h (neg_eq_self.mp (left_sk q D (m+1) (m+1) k).symm)
    exact h (c _ _ _ (Or.inl r))
  have b : k<m := lt_of_not_ge fun bad =>
    h (edge_stop (record_edge hz p z (Or.inl lt)) (left_sk q D) c _ _ k bad)
  have t : third q D m k (i+1) ≠ 0 := by
    rw [third_value hz p z lt c]
    exact mul_ne_zero (adjacent_ne _) h
  have u := (p.val _ _ _ _ t).1
  have v := (p.val _ _ _ _ (show third q D k m (i+1) ≠ 0 by rw [third_symm hz p lt]; exact t)).2.1
  have w : i+(m+1)+k+D=n := by
    by_contra r
    exact h (by rw [leftFace,off_weight _ _ _ _ _ r,off_weight _ (m+1) i k D (by omega),sub_zero])
  exact ⟨m,i,k,c,b,j,v,u,by omega,h,t⟩

#print axioms TasakaFour.Column.Recovery.third_cap
#print axioms TasakaFour.Column.Recovery.third_value
#print axioms TasakaFour.Column.Recovery.record_witness


end
end TasakaFour.Column.Recovery
