import FourPeriodRecord

/-! # The remaining vectors have a tie, regardless of the first two bounds -/
namespace TasakaFour.Column.Recovery
noncomputable section
open Finset LinearMap
variable {n : ℕ} {q : Rows n}
open FaceConditions
variable {s m : ℕ} {F : Triple.Form}
variable {A B C D : ℕ}

section
variable (hz : Vanishes (Z n) q) (p : Peaks q A B C D) (z : record n q = 0)
include hz p z

theorem record_comm (h : B<D ∨ C<D) : ∀ i j k, commFace q D i j k = 0 := by
  have t := tri_or hz p h
  by_contra! bad
  obtain ⟨m,c,act⟩ := t.peak bad
  obtain ⟨i,j,e,ij,b,ne⟩ := t.top_quarter c act
  obtain ⟨u,hu,hd⟩ := p.last
  have pos : 0<D := by
    by_contra! eq
    have a := end_zero hz u.a u.b u.c
    rw [show 0=u.d by omega,values_at] at a
    exact hu a
  have := u.total
  have a := record_panel z (r:=i+j) (k:=m) (d:=D) (by omega) (by omega) pos (by omega)
  exact ne (stamp_zero (f:=level (commFace q D) m) (fun a b => t.skew a b m)
    (t.scale c) a i j rfl)

theorem record_edge (h : B<D ∨ C<D) : edgeRead (leftFace q D) := by
  intro i j k ij jk
  rcases lt_or_ge (k+2) D with a|a
  · exact record_left z ij jk a
  rcases h with b|c
  · exact rim_front hz p b i j k a
  rw [leftFace,rim_zero hz p c _ _ _ a,rim_zero hz p c _ _ _ a,sub_zero]

theorem record_edge_right (h : B<D ∨ C<D) : edgeRead (rightFace q D) := by
  intro i j k a b
  have t := record_comm hz p z h i j k
  rwa [comm_split,record_edge hz p z h _ _ _ a b,zero_add] at t

theorem record_tie : C = D := by
  rcases (p.caps hz).2.eq_or_lt with e|e
  · exact e
  obtain ⟨i,j,k,ij,jk,ne⟩ := sorted_last hz p e
    (record_edge hz p z (Or.inr e)) (record_edge_right hz p z (Or.inr e))
  rcases lt_or_ge (k+2) D with a|a
  · exact (ne (record_sorted z ij jk a)).elim
  exact (ne (rim_zero hz p e i j k a)).elim

end

theorem record_before (hz : Vanishes (Z n) q) (p : Peaks q A B C (D+1))
    (z : record n q = 0) (a : A<D) (b : B<D) : C < D+1 := by
  by_contra! le
  have e : C=D+1 := le_antisymm (p.caps hz).2 le
  obtain ⟨u,hu,hc⟩ := p.third
  have h : third q (D+1) u.a u.b u.d ≠ 0 := by
    rw [third,← e,← hc,values_at]
    exact hu
  have dp : 0 < u.d := by
    by_contra! bad
    exact h (by rw [third,show u.d=0 by omega,end_zero hz])
  obtain ⟨i,j,ij,lt,ne⟩ := before_nonzero hz p b _ _ _ h
  have wt := u.total
  have t : j<D := by
    by_contra! ge
    have x : values q i j D u.d = 0 :=
      not_not.mp fun v => ge.not_gt ((p.val _ _ _ _ v).2.1.trans_lt b)
    have y : values q j i D u.d = 0 :=
      not_not.mp fun v => ge.not_gt ((p.val _ _ _ _ v).1.trans_lt a)
    exact ne (by rw [before,leftFace,x,y,sub_zero])
  have v := record_panel z (r:=i+j) (k:=D) (d:=u.d) (by omega) (by omega) dp (by omega)
  have l : panelMap n D u.d q = before q D u.d := by
    funext x y
    change commFace q u.d x y D = leftFace q u.d x y D
    have s (i j : ℕ) : values q D i j u.d = 0 :=
      not_not.mp fun v => a.not_ge (p.val _ _ _ _ v).1
    rw [comm_split,rightFace,s,s,sub_zero,add_zero]
  rw [l] at v
  exact ne (stamp_zero (before_skew q D u.d) (before_scale hz p b u.d) v i j rfl)

theorem record_position (hz : Vanishes (Z n) q) (p : Peaks q A B C D)
    (z : record n q = 0) :
    C=D ∧ D≤A+2 ∧ (D=A+2 → B=A+1) := by
  have e := record_tie hz p z
  have w := (p.caps hz).1
  have h : D ≤ A+1 ∨ D ≤ B+1 := by
    by_contra! bad
    obtain ⟨d,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : D≠0)
    have := record_before hz p z (by omega) (by omega)
    omega
  exact ⟨e,by omega,by omega⟩

#print axioms TasakaFour.Column.Recovery.record_comm
#print axioms TasakaFour.Column.Recovery.record_tie
#print axioms TasakaFour.Column.Recovery.record_position


end
end TasakaFour.Column.Recovery
