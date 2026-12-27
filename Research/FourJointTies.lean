import FourJointRead
import FourMarkTies

/-! # The two middle maxima in the shared tests -/
namespace TasakaFour.Column.Curvature
noncomputable section
open Finset LinearMap
variable {n : ℕ} {q : Rows n} {f : Tensor}
open BrownThree Module
variable {s t : ℕ}
open FaceConditions Recovery
variable {P W : Triple.Form} {l : ℕ}
variable {F G : Tensor}
variable {A B C D m d r k : ℕ}

theorem LocalFace.simple (u : LocalFace q m) (e : Vanishes (Z n) q)
    (b : Box n m (values q)) (w : PairZero (values q)) (hm : 3 ≤ m)
    (v : BalancedMark (values q) m) : SimpleFace (values q) m := by
  have p := (binary_iff_tri (equation_of_column e) b w).mp
    ((binary_iff_balanced (equation_of_column e) b).mpr v)
  apply simple_of_zero e b w hm
  intro i j k
  by_contra ne
  obtain ⟨l,c,h⟩ := p.peak ⟨i,j,k,ne⟩
  obtain ⟨x,y,t,r,_,nz⟩ := p.top_quarter c h
  have sm : l+3 ≤ m := by
    by_contra bad
    exact nz (face_short e b w hm p _ _ _ (by omega))
  have mn : m ≤ n := by have := (bracket_bound b _ _ _ _ nz).1; omega
  have z := u l (x+y) (by omega) (by omega) sm (by omega)
  exact nz (stamp_zero (f:=level (face (values q) m) l)
    (fun _ _ => p.skew _ _ _) (p.scale c) z x y rfl)

namespace LocalFace
variable (w : LocalFace q D) (e : Vanishes (Z n) q) (u : PairZero (values q))
    (p : Peaks q A B C D) (box : Box n D (values q))
include w e u p box

theorem last_simple (a : A < D) (h : 3≤D) :
    SimpleFace (values q) D ↔ ThirdEven q D := by
  have f : SimpleFace (values q) D ↔ BalancedMark (values q) D :=
    ⟨SimpleFace.balanced,w.simple e box u h⟩
  rw [f]
  have z (x y r : ℕ) : values q D x y r = 0 :=
    not_not.mp fun ne => a.not_ge (p.val _ _ _ _ ne).1
  unfold BalancedMark ThirdEven
  simp only [Recovery.third,z,sub_self,sub_eq_zero]

theorem tied (a : A < D) (h : 3≤D) : B=D ↔ C=D := by
  constructor
  · intro eq
    by_contra ne
    have c := (p.caps e).2
    have z (i j k : ℕ) : values q i j D k = 0 :=
      not_not.mp fun v => ne (le_antisymm c (p.val _ _ _ _ v).2.2.1)
    have v := (w.last_simple e u p box a h).mpr (by
      intro x y r
      simp only [Recovery.third,z])
    obtain ⟨u,t,s⟩ := p.second
    have y := (v.without_third z u.a u.c u.d).2
    rw [← eq,← s,values_at] at y
    exact t y
  intro eq
  by_contra ne
  have b : B < D := by have := p.caps e; omega
  have f := (w.last_simple e u p box a h).mpr (third_symm e p b)
  obtain ⟨u,v,s⟩ := p.third
  rw [← values_at q u,s,eq,f.across,transit,transit] at v
  have z (x y j k : ℕ) (t : x=D ∨ y=D) : values q x y j k = 0 :=
    not_not.mp fun v => by have := p.val _ _ _ _ v; omega
  exact v (by rw [z _ _ _ _ (by omega),z _ _ _ _ (by omega),z _ _ _ _ (by omega),
    z _ _ _ _ (by omega)]; ring)

end LocalFace

namespace JointRead
variable (w : JointRead q) (p : Peaks q A B C D)
include w p

theorem last_box : Box n D (values q) := by
  intro i j k d ne
  have := p.val _ _ _ _ ne
  have := p.caps w.eqn
  have := w.last p
  exact ⟨(unbounded_box q _ _ _ _ ne).1,by omega,by omega,by omega,by omega⟩

theorem lower (hn : 48≤n) : 12≤D := by
  obtain ⟨v,hv,_⟩ := p.last
  rw [← values_at q v] at hv
  have := w.last_box p _ _ _ _ hv
  omega

theorem last_simple (a : A < D) (h : 3≤D) :
    SimpleFace (values q) D ↔ ThirdEven q D :=
  (w.marked p a).last_simple w.eqn w.sym p (w.last_box p) a h

theorem tied (a : A < D) (h : 3≤D) : B=D ↔ C=D :=
  (w.marked p a).tied w.eqn w.sym p (w.last_box p) a h

end JointRead

#print axioms TasakaFour.Column.Curvature.JointRead.last_simple
#print axioms TasakaFour.Column.Curvature.JointRead.tied
end
end TasakaFour.Column.Curvature
