import FourHeadInterior

/-! # Bounds and exceptional values at the first two maxima -/
namespace TasakaFour.Column.Curvature
noncomputable section
open Finset LinearMap
variable {n : ℕ} {q : Rows n} {f : Tensor}
open BrownThree Module
variable {s t : ℕ}
open FaceConditions Recovery
variable {P W : Triple.Form} {l : ℕ}
variable {F G : Tensor}
variable {A B C D m : ℕ}

theorem strict_head (p : Peaks q A B C D) (e : Vanishes (Z n) q)
    (w : PairZero (values q)) (h : D < max A B) :
    A=B ∧ Head (values q) A ∧ ∃ i j k, marked (values q) A i j k ≠ 0 := by
  have cd := (p.caps e).2
  have b : Box n (max A B) (values q) := by
    intro i j k t v
    have := p.val _ _ _ _ v
    have y := (unbounded_box q) _ _ _ _ v
    exact ⟨y.1,by omega,by omega,by omega,by omega⟩
  have r : Head (values q) (max A B) := head (equation_of_column e) b w (by
    intro i j k t y
    by_contra z
    have := p.val _ _ _ _ z
    omega)
  have ab : A=B := by
    rcases lt_trichotomy A B with u|u|u
    · rw [max_eq_right u.le] at r
      have z (i j k : ℕ) : values q B i j k = 0 :=
        not_not.mp fun v => u.not_ge (p.val _ _ _ _ v).1
      obtain ⟨v,hv,t⟩ := p.second
      have y := (r.zero (fun i j k => by rw [lead,z,z,sub_zero]) v.a v.c v.d).2
      rw [← t,values_at] at y
      exact (hv y).elim
    · exact u
    rw [max_eq_left u.le] at r
    have z (i j k : ℕ) : values q i A j k = 0 :=
      not_not.mp fun v => u.not_ge (p.val _ _ _ _ v).2.1
    have a := r.full.last (fun i j k => by
      simpa only [cutFirst,z,sub_zero] using r.symmetric i j k)
    obtain ⟨v,hv,t⟩ := p.first
    have y := a v.b v.c v.d
    rw [← t,values_at] at y
    exact (hv y).elim
  rw [max_eq_left ab.ge] at r
  refine ⟨ab,r,?_⟩
  by_contra! z
  obtain ⟨v,hv,t⟩ := p.first
  have y := (r.of_marked_zero z v.b v.c v.d).1
  rw [← t,values_at] at y
  exact hv y

theorem strict_bound (p : Peaks q A B C D) (e : Vanishes (Z n) q)
    (w : PairZero (values q)) (h : D < max A B) :
    n < A+2*C+D ∧ ∀ i j k, C < i →
      values q A i j k = 0 ∧ values q i A j k = 0 := by
  obtain ⟨_,r,v⟩ := strict_head p e w h
  have z := r.first_bound (r:=C) (unbounded_box q) (fun i j k t =>
    not_not.mp fun y => t.not_ge (p.val _ _ _ _ y).2.2.1)
  refine ⟨?_,z⟩
  by_contra! g
  have m (i j k : ℕ) (t : values q A i j k ≠ 0) : i=C ∧ j=C := by
    have := p.val _ _ _ _ t
    have ij := (unbounded_box q) _ _ _ _ t
    have u : i ≤ C := le_of_not_gt fun l => t (z _ _ _ l).1
    omega
  have y := r.full.first (fun i j k => by
    by_cases a : i=j
    · rw [a]
    have u : values q A i j k = 0 := not_not.mp fun t => a ((m _ _ _ t).1.trans (m _ _ _ t).2.symm)
    have t : values q A j i k = 0 := not_not.mp fun t => a ((m _ _ _ t).2.trans (m _ _ _ t).1.symm)
    rw [u,t])
  obtain ⟨i,j,k,t⟩ := v
  exact t (by rw [marked,backComm,y,y,y,y]; ring)

theorem strict_alternatives (p : Peaks q A B C D) (e : Vanishes (Z n) q)
    (w : PairZero (values q)) (h : D < max A B) :
    (n=A+3 ∧ marked (values q) A 0 3 0 ≠ 0) ∨
      (A+4 ≤ n ∧ ∃ U : Triple.Form, Hollow (n-A) U ∧ ∃ i j k, U i j k ≠ 0) := by
  obtain ⟨_,r,v⟩ := strict_head p e w h
  have wt (i j k : ℕ) (l : marked (values q) A i j k ≠ 0) : i+j+k=n-A := by
    by_contra g
    apply l
    rw [marked,backComm,off_weight _ _ _ _ _ (by omega),off_weight _ _ _ _ _ (by omega),
      off_weight _ _ _ _ _ (by omega),off_weight _ _ _ _ _ (by omega)]
    ring
  rcases r.node.axis_or_interior wt v with ⟨s,z⟩|⟨s,b,z⟩
  · exact Or.inl ⟨by omega,z⟩
  exact Or.inr ⟨by omega,_,b,z⟩

#print axioms TasakaFour.Column.Curvature.strict_head
#print axioms TasakaFour.Column.Curvature.strict_bound
#print axioms TasakaFour.Column.Curvature.strict_alternatives
end
end TasakaFour.Column.Curvature
