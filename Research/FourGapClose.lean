import FourGapRead

/-! # Excluding a gap of four between the last and first maxima -/
namespace TasakaFour.Column.Recovery
noncomputable section
open Finset LinearMap
variable {n : ℕ} {q : Rows n}
open FaceConditions
variable {s m : ℕ} {F : Triple.Form}
variable {A B C D : ℕ}

theorem gap_sorted (z : gapRead n q = 0) {i j k : ℕ} (a : i ≤ j) (b : j ≤ k)
    (c : k+4 ≤ D) : values q i j k D = 0 := by
  by_cases w : i+j+k+D=n
  · obtain ⟨u,f⟩ := sorted_index (n:=n-3) (i:=i) (j:=j) (k:=k) (d:=D-3)
      (by omega) a b (by omega)
    have h := gap_at z (.inl u)
    simp only [gapEntry,f,show D-3+3=D by omega] at h
    exact h
  exact off_weight _ _ _ _ _ w

theorem gap_left (z : gapRead n q = 0) {i j k : ℕ} (a : i < j) (b : j ≤ k+1)
    (c : k+4 ≤ D) : leftFace q D i j k = 0 := by
  by_cases w : i+j+k+D=n
  · obtain ⟨u,f⟩ := edge_index (n:=n-4) (i:=i) (j:=j) (k:=k) (d:=D-4)
      (by omega) a b (by omega)
    have h := gap_at z (.inr (.inl u))
    simp only [gapEntry,f,show D-4+1+3=D by omega,show j-1+1=j by omega] at h
    exact h
  exact not_not.mp fun ne => w (by
    by_cases t : values q i j k D = 0
    · have e : values q j i k D ≠ 0 := fun u => ne (by rw [leftFace,t,u,sub_zero])
      have := (unbounded_box q _ _ _ _ e).1
      omega
    exact (unbounded_box q _ _ _ _ t).1)

section
variable (hz : Vanishes (Z n) q) (z : gapRead n q = 0)
variable (p : Peaks q A B C D) (h : A+4 ≤ D)
include hz p z h

theorem gap_strict : C < D := by
  rcases (p.caps hz).2.eq_or_lt with e|e
  · obtain ⟨d,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : D ≠ 0)
    have := (p.caps hz).1
    obtain ⟨u,hu,eu⟩ := p.third
    have ne : third q (d+1) u.a u.b u.d ≠ 0 := by
      rw [third,show d+1=C by omega,← eu,values_at]
      exact hu
    obtain ⟨i,j,r,a,b⟩ := before_nonzero hz p (by omega) _ _ _ ne
    have bd : j+2 ≤ d := by
      by_contra bad
      have g : values q i j d u.d = 0 :=
        not_not.mp fun t => by have := p.val _ _ _ _ t; omega
      have l : values q j i d u.d = 0 :=
        not_not.mp fun t => by have := p.val _ _ _ _ t; omega
      exact b (by rw [before,leftFace,g,l,sub_zero])
    have v : u.d ≠ 0 := by
      intro w
      exact ne (by rw [third,w,end_zero hz])
    have := p.top u hu
    have := u.total
    exact (b (gap_before z (by omega) a bd (by omega) (by omega))).elim
  exact e

theorem gap_comm : ∀ i j k, commFace q D i j k = 0 := by
  have hc := gap_strict hz z p h
  have hb := (p.caps hz).1
  have t := tri_or hz p (Or.inr hc)
  by_contra! bad
  obtain ⟨m,c,act⟩ := t.peak bad
  have b : m+2≤D := by
    obtain ⟨u,v,ne⟩ := act
    by_contra gt
    have x (a i : ℕ) : values q a i (m+1) D = 0 :=
      not_not.mp fun n => by have := p.val _ _ _ _ n; omega
    have y (a i : ℕ) : values q a (m+1) i D = 0 :=
      not_not.mp fun n => by have := p.val _ _ _ _ n; omega
    have z (a i : ℕ) : values q (m+1) a i D = 0 :=
      not_not.mp fun n => by have := p.val _ _ _ _ n; omega
    exact ne (by rw [commFace,frontComm,y,z,x,y]; ring)
  obtain ⟨i,j,r,a,b',ne⟩ := t.top_quarter c act
  obtain ⟨u,hu,e⟩ := p.last
  have := u.total
  exact ne (gap_tip z (by omega) a b' b)

theorem gap_false : False := by
  have hc := gap_strict hz z p h
  have both (i j k : ℕ) (ij : i<j) (jk : j≤k+1) :
      leftFace q D i j k = 0 ∧ rightFace q D i j k = 0 := by
    have c := gap_comm hz z p h i j k
    rw [comm_split] at c
    by_cases a : k+4 ≤ D
    · have l := gap_left z ij jk a
      exact ⟨l,by linarith⟩
    have x (u v : ℕ) : values q k u v D = 0 :=
      not_not.mp fun ne => by have := p.val _ _ _ _ ne; omega
    have r : rightFace q D i j k = 0 := by rw [rightFace,x,x,sub_zero]
    exact ⟨by linarith,r⟩
  have l : edgeRead (leftFace q D) := fun i j k a b => (both i j k a b).1
  have r : edgeRead (rightFace q D) := fun i j k a b => (both i j k a b).2
  obtain ⟨i,j,k,a,b,ne⟩ := sorted_last hz p hc l r
  obtain ⟨f,g⟩ := face_symmetric hz p hc l r
  have cap : k ≤ A := (p.val k i j D (by rw [f,g]; exact ne)).1
  exact ne (gap_sorted z a b (by omega))

end

theorem gap_le (hz : Vanishes (Z n) q) (z : gapRead n q = 0) (p : Peaks q A B C D) :
    D ≤ A+3 := le_of_not_gt (fun h => gap_false hz z p h)

#print axioms TasakaFour.Column.Recovery.gap_strict
#print axioms TasakaFour.Column.Recovery.gap_comm
#print axioms TasakaFour.Column.Recovery.gap_le

end
end TasakaFour.Column.Recovery
