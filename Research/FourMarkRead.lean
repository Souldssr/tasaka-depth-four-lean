import FourFaceRead

/-!
# Switching to the face test leaves the upper bound intact

At a strict third position either of the two measurements can be
used. The four-letter bracket is the negative middle difference.
-/
namespace TasakaFour.Column.Curvature
noncomputable section
open Finset LinearMap
variable {n : ℕ} {q : Rows n} {f : Tensor}
open BrownThree Module
variable {s t : ℕ}
open FaceConditions Recovery
variable {P W : Triple.Form} {l : ℕ}
variable {F G : Tensor}
variable {A B C D m k : ℕ}

theorem HighThird.link_face (h : HighThird q C) (e : FaceRead q) : HighThird.Link q C := by
  have v (i j k : ℕ) : face (values q) C i j k = -mid (values q) C i j k := by
    unfold face bracket mid frontComm backComm between
    rw [h.out C i j k (by omega),h.out C j i k (by omega),h.out C k i j (by omega),
      h.out C k j i (by omega),h.at_last i j k]
    ring
  have t (i j k : ℕ) : mid (values q) C i j k = 0 := by
    by_contra ne
    obtain ⟨m,c,b⟩ := h.tri.peak ⟨i,j,k,ne⟩
    obtain ⟨x,y,s,p,r,nz⟩ := h.tri.top_quarter c b
    have sm : m+3 ≤ C := by
      by_contra bad
      exact nz (h.middle_short _ _ _ (by omega))
    have z := e m C (x+y) (by omega) (by omega) sm (by omega)
    have p' : level (face (values q) C) m = -level (mid (values q) C) m :=
      funext fun a => funext fun d => v a d m
    rw [p',map_neg,neg_eq_zero] at z
    exact nz (stamp_zero (f:=level (mid (values q) C) m)
      (fun _ _ => h.tri.skew _ _ _) (h.tri.scale c) z x y rfl)
  intro x y a
  apply sub_eq_zero.mp
  rw [← h.row]
  simp only [lowerSum,level,t,mul_zero,sum_const_zero]

structure MarkRead (q : Rows n) : Prop where
  eqn : Vanishes (Z n) q
  sym : PairZero (values q)
  faceRead : FaceRead q
  upper : UpperRead q
  edge : EdgeRead q

namespace MarkRead
variable (w : MarkRead q) (p : Peaks q A B C D)
include w p

theorem near (hd : 4 ≤ D) : D ≤ A+1 ∨ D ≤ B+2 := by
  by_contra! bad
  have := p.caps w.eqn
  have l (m : ℕ) (c : C ≤ m) (d : D ≤ m+1) : HighThird q m ∧ HighThird.LowSecond q m := by
    refine ⟨⟨w.eqn,w.sym,?_,by omega,w.edge.clear m (by omega)⟩,?_⟩
    · intro i j k t ne
      have := p.val _ _ _ _ ne
      omega
    intro i k t
    by_contra ne
    have := p.val _ _ _ _ ne
    omega
  by_cases eq : C=D
  · obtain ⟨h,bs⟩ := l D (by omega) (by omega)
    obtain ⟨v,z,vc⟩ := p.third
    rw [← values_at q v,vc,eq] at z
    obtain ⟨t,st⟩ := Nat.exists_eq_succ_of_ne_zero
      (show v.d ≠ 0 by intro r; rw [r,end_zero w.eqn] at z; contradiction)
    rw [st,h.link_face w.faceRead,h.excluded_of_link bs (h.link_face w.faceRead) w.upper,mul_zero] at z
    contradiction
  obtain ⟨h,bs⟩ := l (D-1) (by omega) (by omega)
  obtain ⟨v,z,vd⟩ := p.last
  rw [← values_at q v,show v.d=D-1+1 by omega,
    h.excluded_of_link bs (h.link_face w.faceRead) w.upper] at z
  contradiction

end MarkRead

#print axioms TasakaFour.Column.Curvature.HighThird.excluded_of_link
#print axioms TasakaFour.Column.Curvature.HighThird.link_face
#print axioms TasakaFour.Column.Curvature.MarkRead.near
end
end TasakaFour.Column.Curvature
