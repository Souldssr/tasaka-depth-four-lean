import FourSeparateFailure

/-! # A gap of at least two from both initial positions -/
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

namespace SeparateRead
variable (w : SeparateRead q) (p : Peaks q A B C D)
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

theorem tied (a : A < D) (h : 3≤D) : B=D ↔ C=D :=
  (w.marked p a).tied w.eqn w.sym p (w.last_box p) a h

theorem penultimate (hd : 4≤D) (a : A+2≤D) (b : B+2≤D) : C+1=D ∧ B+2=D := by
  have r : C < D := by
    have := (p.caps w.eqn).2
    have := w.tied p (by omega) (by omega)
    omega
  have h : HighThird q (D-1) := by
    refine ⟨w.eqn,w.sym,?_,by omega,w.edge.clear _ (by omega)⟩
    intro i j k d z
    have := p.val _ _ _ _ z
    omega
  constructor
  · by_contra bad
    obtain ⟨m,rfl⟩ : ∃ m, D=m+2 := ⟨D-2,by omega⟩
    have c : FrontBound m (values q) := by
      intro i j k d ne
      have := p.val _ _ _ _ ne
      omega
    have l : ∀ i j k d, values q i j k d ≠ 0 → d ≤ m+2 :=
      fun i j k d z => (p.val i j k d z).2.2.2
    obtain ⟨v,z,e⟩ := p.last
    rw [← values_at q v,e,c.constant w.sym (equation_of_column w.eqn) (unbounded_box q)
      (D:=m+1) (by omega) l] at z
    let k := v.a+v.b+v.c
    have nz : values q 0 0 k (m+2) ≠ 0 := by
      rw [c.constant w.sym (equation_of_column w.eqn) (unbounded_box q)
        (D:=m+1) (by omega) l,zero_add,zero_add]
      exact z
    have t := (unbounded_box q _ _ _ _ nz).1
    rcases le_or_gt m (k+1) with small|large
    · exact nz (tail_moments w.eqn c l (by omega) _ _ _ small)
    exact nz (w.axis p b (by omega) (by omega))
  by_contra bad
  have bs : HighThird.LowSecond q (D-1) := by
    intro i k t
    by_contra z
    have := p.val _ _ _ _ z
    omega
  obtain ⟨v,z,vd⟩ := p.last
  rw [← values_at q v,show v.d=D-1+1 by omega,
    h.exclude_local bs (h.link_local (w.marked p (by omega))) (w.upper p (by omega))] at z
  contradiction

theorem limits (hn : 48 ≤ n) :
    A≤D ∧ B≤D ∧ C≤D ∧ D≤A+3 ∧ (A<D → (B=D ↔ C=D)) ∧
      (A+2≤D → B+2≤D → C+1=D ∧ B+2=D) := by
  have := w.last p
  have := p.caps w.eqn
  have := w.lower p hn
  have f := w.penultimate p (by omega)
  refine ⟨by omega,by omega,by omega,?_,fun a => w.tied p a (by omega),f⟩
  by_contra! v
  have := f (by omega) (by omega)
  omega

end SeparateRead

#print axioms TasakaFour.Column.Curvature.SeparateRead.penultimate
#print axioms TasakaFour.Column.Curvature.SeparateRead.limits
end
end TasakaFour.Column.Curvature
