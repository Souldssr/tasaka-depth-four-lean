import FourTriangularDescent

/-! # Tests on the first three letters of the last face -/
namespace TasakaFour.Column.Recovery
noncomputable section
open Finset LinearMap
variable {n : ℕ} {p q : Rows n}
variable {A B C D : ℕ}

def leftFace (q : Rows n) (D : ℕ) : Triple.Form := fun i j k =>
  values q i j k D - values q j i k D

def rightFace (q : Rows n) (D : ℕ) : Triple.Form := fun i j k =>
  values q k j i D - values q k i j D

def commFace (q : Rows n) (D : ℕ) : Triple.Form :=
  fun i j k => frontComm (values q) i j k D

theorem left_wt (q : Rows n) (D i j k : ℕ) (h : leftFace q D i j k ≠ 0) :
    i+j+k=n-D := by
  by_contra t
  apply h
  rw [leftFace,off_weight _ _ _ _ _ (by omega),off_weight _ _ _ _ _ (by omega),sub_zero]

theorem right_wt (q : Rows n) (D i j k : ℕ) (h : rightFace q D i j k ≠ 0) :
    i+j+k=n-D := by
  by_contra t
  apply h
  rw [rightFace,off_weight _ _ _ _ _ (by omega),off_weight _ _ _ _ _ (by omega),sub_zero]

theorem face_comm_zero (hz : Vanishes (Z n) q) (p : Peaks q A B C D)
    (lt : B < D) (h : edgeRead (commFace q D)) :
    ∀ i j k, frontComm (values q) i j k D = 0 := by
  refine (last_triangular hz p lt).zero ?_ ?_ h
  · intro i j k ne
    by_contra t
    apply ne
    rw [frontComm,off_weight _ _ _ _ _ (by omega),off_weight _ _ _ _ _ (by omega),
      off_weight _ _ _ _ _ (by omega),off_weight _ _ _ _ _ (by omega)]
    norm_num
  intro i j k
  unfold frontComm
  ring

theorem link_last (hz : Vanishes (Z n) q) (p : Peaks q A B C D) (lt : C < D) :
    linked (n-D) (leftFace q D) (rightFace q D) := by
  intro a x y _
  have b := third_move hz p x y a
  have z : third q D x y a = 0 := not_not.mp fun ne =>
    lt.not_ge (p.val x y D a ne).2.2.1
  rw [z] at b
  unfold leftFace rightFace
  have k : -jump a x (fun i j => values q i j y D) =
      jump a y (fun i j => values q x i j D) := by linarith
  simp only [jump,← sum_neg_distrib] at k
  refine Eq.trans ?_ k
  apply sum_congr rfl
  intro i _
  ring

/-- Strictness of the third cap, together with two samples, makes
the final slice fully symmetric. -/
theorem face_symmetric (hz : Vanishes (Z n) q) (p : Peaks q A B C D) (lt : C < D)
    (l : edgeRead (leftFace q D)) (r : edgeRead (rightFace q D)) :
    (∀ i j k, values q i j k D = values q j i k D) ∧
    (∀ i j k, values q k i j D = values q k j i D) := by
  obtain ⟨u,v⟩ := (link_last hz p lt).zero (left_wt q D) (right_wt q D)
    (fun i j k => by unfold leftFace; ring) (fun i j k => by unfold rightFace; ring) l r
  exact ⟨fun i j k => sub_eq_zero.mp (u i j k),fun i j k => (sub_eq_zero.mp (v i j k)).symm⟩

theorem sorted_last (hz : Vanishes (Z n) q) (p : Peaks q A B C D) (lt : C < D)
    (l : edgeRead (leftFace q D)) (r : edgeRead (rightFace q D)) :
    ∃ i j k, i ≤ j ∧ j ≤ k ∧ values q i j k D ≠ 0 := by
  obtain ⟨f,g⟩ := face_symmetric hz p lt l r
  obtain ⟨u,hu,e⟩ := p.last
  have ne : values q u.a u.b u.c D ≠ 0 := by rw [← e,values_at]; exact hu
  have first (a b c : ℕ) (hab : a ≤ b) (h : values q a b c D ≠ 0) :
      ∃ i j k, i ≤ j ∧ j ≤ k ∧ values q i j k D ≠ 0 := by
    rcases le_total b c with bc|bc
    · exact ⟨a,b,c,hab,bc,h⟩
    rw [g] at h
    rcases le_total a c with ac|ac
    · exact ⟨a,c,b,ac,bc,h⟩
    rw [f] at h
    exact ⟨c,a,b,ac,hab,h⟩
  rcases le_total u.a u.b with ab|ab
  · exact first _ _ _ ab ne
  rw [f] at ne
  exact first _ _ _ ab ne

#print axioms TasakaFour.Column.Recovery.face_comm_zero
#print axioms TasakaFour.Column.Recovery.link_last
#print axioms TasakaFour.Column.Recovery.face_symmetric
#print axioms TasakaFour.Column.Recovery.sorted_last

end
end TasakaFour.Column.Recovery
