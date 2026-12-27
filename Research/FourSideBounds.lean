import FourSidePanel

/-! # The extremal side difference in a strict last maximum -/
namespace TasakaFour.Column.Recovery
noncomputable section
open Finset LinearMap
variable {n : ℕ} {q : Rows n}
open FaceConditions
variable {s m : ℕ} {F : Triple.Form}
variable {A B C D : ℕ}

namespace SidePeak
variable (p : SidePeak q A B C D m)
include p

omit p in
theorem row_symmetric (e : ∀ i j, topPair q D m i j = topPair q D m j i)
    (i j : ℕ) : sideRow q D m i j = topPair q D m i j := by
  rw [sideRow,two,jump_vanish (g:=topPair q D m) (fun a b _ => e a b),add_zero,e j i]

theorem narrow (a : A<D) (large : 6≤D) (le : 2*D+m≤n) :
    ∃ i j, i<j ∧ i+m+D+j=n ∧ j≤D ∧ topPair q D m i j ≠ topPair q D m j i := by
  by_contra! no
  have eq (i j : ℕ) (l : i<j) : topPair q D m i j = topPair q D m j i := by
    by_cases t : i+m+D+j=n ∧ j≤D
    · exact no i j l t.1 t.2
    have u : topPair q D m i j = 0 := by
      by_contra ne
      have := p.box m D i j ne
      omega
    have v : topPair q D m j i = 0 := by
      by_contra ne
      have := p.box m D j i ne
      omega
    rw [u,v]
  have sy (i j : ℕ) : topPair q D m i j = topPair q D m j i := by
    rcases lt_trichotomy i j with l|rfl|l
    · exact eq _ _ l
    · rfl
    exact (eq j i l).symm
  have cap := p.first_gap a (by omega)
  have z := p.panel_zero (by omega) (fun i j => by
    rw [row_symmetric sy,row_symmetric sy,sy])
  obtain ⟨b,i,j,hi,hj,ne⟩ := p.tight z
  have w := comm_wt q D i (m+2) j ne
  have v := (box_rim (S:=m+D) (equation_of_column p.hz) p.box (end_zero p.hz)
    (by omega) (j+1) (i+1) (by omega) (by omega) (by omega) (by omega) m D rfl).1
  have u : values q D m (j+1) (i+1) = 0 := not_not.mp fun e =>
    a.not_ge (p.val _ _ _ _ e).1
  have r := p.panel_formula z j i
  rw [row_symmetric sy,topPair,v,u] at r
  exact (neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero (adjacent_ne j) (adjacent_ne i)) ne)) r.symm

end SidePeak

theorem side_peak (hz : Vanishes (Z n) q) (p : Peaks q A B C D)
    (hb : Box n D (values q)) (test : PanelsZero q D) (ns : ¬ThirdEven q D) :
    ∃ m, SidePeak q A B C D m := by
  classical
  let F := sideDiff q D
  have a : ∃ x y z, F x y z ≠ 0 := by
    by_contra! t
    exact ns (fun i j k => sub_eq_zero.mp (t i j k))
  obtain ⟨x,y,z,h⟩ := a
  let v := (Finset.range (D+1)).filter fun j => ∃ i k, F i j k ≠ 0
  have mem (i j k : ℕ) (ne : F i j k ≠ 0) : j ∈ v := by
    refine mem_filter.mpr ⟨mem_range.mpr ?_,i,k,ne⟩
    by_contra! gt
    have u : third q D i j k = 0 :=
      not_not.mp fun e => (show D<j by omega).not_ge (hb _ _ _ _ e).2.2.1
    have w : third q D j i k = 0 :=
      not_not.mp fun e => (show D<j by omega).not_ge (hb _ _ _ _ e).2.1
    exact ne (by rw [show F=sideDiff q D from rfl,sideDiff,u,w,sub_zero])
  have rev (i j k : ℕ) (ne : F i j k ≠ 0) : i ∈ v :=
    mem j i k (fun b => by apply ne; exact (side_skew q D i j k).trans (neg_eq_zero.mpr b))
  have hv : v.Nonempty := ⟨y,mem x y z h⟩
  have pos : v.max' hv ≠ 0 := by
    have := le_max' v _ (mem x y z h)
    have := le_max' v _ (rev x y z h)
    intro b
    have eq : x=y := by omega
    rw [eq] at h
    exact h (neg_eq_self.mp (side_skew q D y y z).symm)
  obtain ⟨m,e⟩ := Nat.exists_eq_succ_of_ne_zero pos
  refine ⟨m,p,hz,hb,test,?_,?_⟩
  · intro i j k bad
    by_contra ne
    have := le_max' v _ (mem i j k ne)
    have := le_max' v _ (rev i j k ne)
    omega
  · have t := (mem_filter.mp (max'_mem v hv)).2
    rw [e] at t
    exact t

theorem CornerLimits.side_peak (p : CornerLimits q A B C D) (a : A≤D) (b : B≤D) :
    ∃ m, SidePeak q A B C D m := by
  have ne := (p.split.resolve_left (by omega)).2.2.2
  have hb : Box n D (values q) := by
    intro i j k d ne
    have := p.val i j k d ne
    have := (p.caps p.hz).2
    exact ⟨(unbounded_box q _ _ _ _ ne).1,by omega,by omega,by omega,by omega⟩
  obtain ⟨u,h,e⟩ := p.last
  have := p.high
  have := u.total
  have w : n-D < rimSpan n := by unfold rimSpan; omega
  have t := congrFun p.measured ⟨n-D,w⟩
  change faceProbe n (n-D) (n-(n-D)) (rimL n (n-D)) q = 0 at t
  rw [rimL,show n-(n-D)=D by omega] at t
  exact Recovery.side_peak p.hz p.toPeaks hb (face_zero (by omega) t).2.2 ne

theorem CornerLimits.side_bounds (p : CornerLimits q A B C D) (hn : 48≤n) (h : A<D) :
    A+1=D ∧ B=D ∧ C=D ∧ ∃ m, SidePeak q A B C D m ∧
      m+3≤D ∧ n≤D+3*m+5 ∧ pureAbove q D (m+1) ∧
      (2*D+m≤n → ∃ i j, i<j ∧ i+m+D+j=n ∧ j≤D ∧
        topPair q D m i j ≠ topPair q D m j i) := by
  obtain ⟨a,b,c,_⟩ := p.last_skew h
  obtain ⟨m,t⟩ := p.side_peak h.le b.le
  have := p.high
  exact ⟨a,b,c,m,t,t.first_gap h (by omega),t.bounds.2,t.higher,t.narrow h (by omega)⟩

#print axioms TasakaFour.Column.Recovery.SidePeak.narrow
#print axioms TasakaFour.Column.Recovery.CornerLimits.side_peak
#print axioms TasakaFour.Column.Recovery.CornerLimits.side_bounds


end
end TasakaFour.Column.Recovery
