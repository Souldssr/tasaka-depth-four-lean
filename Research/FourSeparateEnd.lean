import FourSeparateLimits

/-! # The final two levels of a separated witness -/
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

theorem top_symmetric (hd : 3≤D) (a : A<D) (b : B<D) : SymEnd q D := by
  have c := w.tied p a hd
  have r := (p.caps w.eqn).2
  have t : FrontBound (D-1) (values q) := by
    intro i j k d h
    have := p.val _ _ _ _ h
    omega
  intro i j k
  refine ⟨t.symm w.sym D i j k (by omega),?_⟩
  apply jump_detect (fun y z => values q i y z D) (j+k) _ j k rfl
  intro v x _
  rw [neg_jump]
  change -lowerSum (level (mid (values q) D) i) v x = 0
  rw [t.row w.sym (equation_of_column w.eqn) (unbounded_box q) _ _ _ _ (by omega),neg_neg]
  apply sum_eq_zero
  intro u hu
  have := mem_range.mp hu
  have z : values q i x u (v+D-u) = 0 := by
    by_contra ne
    have := p.val _ _ _ _ ne
    omega
  rw [z,mul_zero]

theorem far_bound (hd : 4 ≤ D) (a : A+2 ≤ D) (b : B+2 ≤ D) : HighThird q C := by
  have := w.penultimate p hd a b
  refine ⟨w.eqn,w.sym,?_,by omega,w.edge.clear C (by omega)⟩
  intro i j k d z
  have := p.val _ _ _ _ z
  omega

theorem far_faces (hd : 4 ≤ D) (a : A+2 ≤ D) (b : B+2 ≤ D) :
    SymEnd q D ∧ SymEnd q C ∧
      (∀ x y t, values q x y C (t+1) = bin (t+1) t * values q x y t D) ∧
      (∀ x y k, values q x y k D ≠ 0 → x+4 ≤ D ∧ y+4 ≤ D ∧ k+4 ≤ D) := by
  have h := w.far_bound p hd a b
  obtain ⟨hc,_⟩ := w.penultimate p hd a b
  have r := w.marked p (show A<C by omega)
  subst D
  refine ⟨fun i j k => ⟨h.bound.symm h.sym _ i j k (by omega),h.upper i j k⟩,
    fun i j k => ⟨h.at_last i j k,sub_eq_zero.mp (h.mid_local r j k i)⟩,h.link_local r,?_⟩
  intro x y k ne
  have lo (i j r : ℕ) (e : values q i j r (C+1) ≠ 0) : r+4 ≤ C+1 := by
    by_contra bad
    exact e (h.upper_short _ _ _ (by omega))
  refine ⟨lo y k x ?_,lo x k y ?_,lo x y k ne⟩
  · rwa [h.upper y k x,h.bound.symm h.sym _ y x k (by omega)]
  rwa [h.upper x k y]


theorem terminal_gap (hd : 4≤D) (a : A+2 ≤ D) (b : B+2 ≤ D) (x y k : ℕ)
    (s : values q x y k D ≠ 0) : (0<x ∨ 0<y) ∧ k+min x y+2≤D := by
  have e := (unbounded_box q _ _ _ _ s).1
  have u := (w.far_faces p hd a b).2.2.2 x y k s
  have := w.penultimate p hd a b
  constructor
  · by_contra! bad
    exact s (by rw [show x=0 by omega,show y=0 by omega]; exact w.axis p b (by omega) (by omega))
  by_contra! bad
  have t := (w.far_faces p hd a b).1
  have t1 : values q k y x D ≠ 0 := by
    rwa [(t k y x).2,(t k x y).1,(t x k y).2]
  have u' (i j m : ℕ) (nz : values q i j m D ≠ 0) (g : 4*D≤3*(m+D))
      (g1 : 2*D≤m+D+i+1) (g2 : 2*D≤m+D+j+1) : False := by
    have wt := (unbounded_box q _ _ _ _ nz).1
    have z := (box_rim (S:=m+D) (equation_of_column w.eqn) (w.last_box p) (end_zero w.eqn)
      (by omega) i j (by omega) g g1 g2 m D rfl).2.2
    rw [z] at nz
    have := p.val _ _ _ _ nz
    omega
  by_cases h : 4*D≤3*(k+D)
  · exact u' x y k s h (by omega) (by omega)
  exact u' k y x t1 (by omega) (by omega) (by omega)

end SeparateRead

#print axioms TasakaFour.Column.Curvature.SeparateRead.top_symmetric
#print axioms TasakaFour.Column.Curvature.SeparateRead.far_faces
#print axioms TasakaFour.Column.Curvature.SeparateRead.terminal_gap
end
end TasakaFour.Column.Curvature
