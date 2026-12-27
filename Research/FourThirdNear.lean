import FourThirdTie

/-! # Two terminal moments when only the final index can reach the top -/
namespace TasakaFour.Column.Curvature
noncomputable section
open Finset LinearMap
variable {n : ℕ} {q : Rows n} {f : Tensor}
open BrownThree Module
variable {s t : ℕ}
open FaceConditions Recovery
variable {P W : Triple.Form} {l : ℕ}
variable {A B C D k m r : ℕ}

theorem tail_moments (hz : Vanishes (Z n) q) (c : FrontBound m (values q))
    (last : ∀ x y z t, values q x y z t ≠ 0 → t ≤ m+2) (hm : 1 ≤ m)
    (x y k : ℕ) (near : m ≤ k+1) : values q x y k (m+2) = 0 := by
  by_contra ne
  have xy := (unbounded_box q _ _ _ _ ne).1
  let s := k+(m+2)
  have band : Band (values q x y) s k 1 := by
    intro i j sm lt nz
    by_cases z : values q x y i j = 0
    · have v : values q x y j i ≠ 0 := fun t => nz (z.trans t.symm)
      have := c _ _ _ _ v
      unfold s at sm
      omega
    have := last _ _ _ _ z
    unfold s at sm
    omega
  have a : values q x y k (m+2) = values q x y (m+2) k := by
    refine band.initial ?_ k (m+2) rfl
    intro t ht
    have lt : 2*m ≤ s-t := by unfold s; omega
    have e := (equation_of_column hz) (s-t) x y t (by unfold s; omega)
    have u : pair (s-t) (s-t+x) (fun i j => values q i j y t) = 0 := by
      apply pair_sym
      intro i j sm
      by_cases eq : i=j
      · rw [eq]
      rw [c.out _ _ _ _ (by omega),c.out _ _ _ _ (by omega)]
    have v : pair (s-t) (s-t+y) (fun i j => values q x i j t) = 0 := by
      apply pair_sym
      intro i j sm
      by_cases eq : i=j
      · rw [eq]
      rw [c.out _ _ _ _ (by omega),c.out _ _ _ _ (by omega)]
    rw [c.out _ _ _ _ (by omega),u,v,show s-t+t=s by unfold s; omega,
      zero_add,zero_add,zero_add] at e
    exact e
  exact ne (a.trans (c.out _ _ _ _ (by omega)))

namespace ThirdWitness
variable (w : ThirdWitness q) (p : Peaks q A B C D)
include w p

theorem near_front (hd : 3 ≤ D) : D ≤ max (max A B) C + 1 := by
  by_contra bad
  obtain ⟨m,rfl⟩ : ∃ m, D=m+2 := ⟨D-2,by omega⟩
  have c : FrontBound m (values q) := by
    intro i j k d ne
    have := p.val _ _ _ _ ne
    omega
  have l : ∀ i j k d, values q i j k d ≠ 0 → d ≤ m+2 :=
    fun i j k d h => (p.val i j k d h).2.2.2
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
  exact nz (w.upper k (m+1) 1 (by omega) le_rfl (by omega) (by omega)).1

theorem penultimate (hd : 4 ≤ D) (a : A+2 ≤ D) (b : B+2 ≤ D) :
    C+1 = D ∧ B+2 = D := by
  have := w.near_front p (by omega)
  have := w.no_tie p (by omega) (by omega) (by omega)
  have := sharp_third w.eqn w.sym p w.third w.upper w.edge hd
  omega

end ThirdWitness

#print axioms TasakaFour.Column.Curvature.tail_moments
#print axioms TasakaFour.Column.Curvature.ThirdWitness.near_front
#print axioms TasakaFour.Column.Curvature.ThirdWitness.penultimate
end
end TasakaFour.Column.Curvature
