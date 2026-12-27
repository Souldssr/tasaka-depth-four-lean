import FourHighThird

/-! # The two outermost moments of the middle pair -/
namespace TasakaFour.Column.Curvature
noncomputable section
open Finset LinearMap
variable {n : ℕ} {q : Rows n} {f : Tensor}
open BrownThree Module
variable {s t : ℕ}
open FaceConditions Recovery
variable {P W : Triple.Form} {l : ℕ}
variable {A B C D k m r : ℕ}

namespace HighThird
variable (h : HighThird q C)
include h

theorem first_exchange (i j z t : ℕ) (near : 2*C ≤ i+j+2) :
    values q i j z t = values q j i z t := by
  by_cases e : i=j
  · rw [e]
  rw [h.out _ _ _ _ (by omega),h.out _ _ _ _ (by omega)]

theorem short_middle (x v t : ℕ) (near : C ≤ v+2)
    (right : ∀ i j, i+j=v+C+t → values q x 0 i j = values q x 0 j i) :
    values q x v C t = 0 := by
  by_contra ne
  have := h.pos
  have wt := (unbounded_box q _ _ _ _ ne).1
  have e := (equation_of_column h.eqn) (v+C) x 0 t (by omega)
  have u : pair (v+C) (v+C+x) (fun i j => values q i j 0 t) = 0 :=
    by
      apply pair_sym
      intro i j sm
      exact h.first_exchange i j 0 t (by omega)
  rw [h.out _ _ _ _ (by omega),u,pair_sym right,Nat.add_zero,zero_add,zero_add,add_zero] at e
  have g : Band (fun i j => values q x i j t) (v+C) v 0 := by
    intro i j sm lt nz
    have uj : j ≤ C := by
      by_contra bad
      exact nz ((h.out x i j t (by omega)).trans (h.out x j i t (by omega)).symm)
    omega
  have z := g.initial (fun k hk => by rw [show k=0 by omega,Nat.sub_zero]; exact e) v C rfl
  exact ne (z.trans (h.out _ _ _ _ (by omega)))

theorem top_middle (x v t : ℕ) (near : C ≤ v+1) :
    values q x v C t = 0 := by
  by_cases e : t=0
  · rw [e,end_zero h.eqn]
  have b : Box n (C+1) (values q) := by
    intro i j k d ne
    have := h.caps _ _ _ _ ne
    have := (unbounded_box q _ _ _ _ ne).1
    omega
  have := h.pos
  have r := top_two (equation_of_column h.eqn) b (end_zero h.eqn) (by omega)
  exact h.short_middle x v t (by omega) fun i j sm => r.right x 0 i j (by omega)

theorem near_middle (x i j d : ℕ) (near : 2*C ≤ i+j+1) :
    values q x i j d = 0 := by
  by_contra ne
  have := h.caps _ _ _ _ ne
  rw [show j=C by omega,h.top_middle _ _ _ (by omega)] at ne
  contradiction

end HighThird
#print axioms TasakaFour.Column.Curvature.HighThird.top_middle
end
end TasakaFour.Column.Curvature
