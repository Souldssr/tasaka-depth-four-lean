import FourJetNode

/-!
# The exceptional three-letter sum and the remaining interior problem

The restriction at sum three is one scalar. At every other sum a
nonzero node gives a nonzero alternating equation away from all axes.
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

structure Hollow (s : ℕ) (P : Triple.Form) : Prop extends Jacobi P where
  wt : ∀ i j k, P i j k ≠ 0 → i+j+k=s
  axes : ∀ i j k, i=0 ∨ j=0 ∨ k=0 → P i j k = 0
  curve : ∀ i j k, curvature P i j k = 0

theorem Node.hollow (p : Node P) (wt : ∀ i j k, P i j k ≠ 0 → i+j+k=s) :
    Hollow s (interior P) := by
  have sk (x y z : ℕ) : interior P x y z = -interior P y x z := by
    rw [interior,interior,p.swap]
    unfold gradient
    ring
  have j (x y z : ℕ) : interior P x y z + interior P y z x + interior P z x y = 0 := by
    simp only [interior,gradient,Nat.add_comm]
    linear_combination p.cycle x y z
  refine ⟨⟨sk,j⟩,?_,?_,?_⟩
  · intro i j k n
    by_contra h
    have z (i j k : ℕ) (t : i+j+k≠s) : P i j k = 0 := not_not.mp (mt (wt i j k) t)
    exact n (by rw [interior,gradient,z _ _ _ h,z _ _ _ (by omega),z _ _ _ (by omega)]; ring)
  · have z (a b : ℕ) : interior P 0 a b = 0 := by
      rw [interior,gradient,zero_add,neg_eq_self.mp (p.swap 0 0 (a+b)).symm]
      ring
    have t (a b : ℕ) : interior P a 0 b = 0 := by rw [sk,z,neg_zero]
    intro x y u e
    rcases e with rfl|rfl|rfl
    · exact z _ _
    · exact t _ _
    simpa only [z,t,add_zero] using j x y 0
  intro x y a
  rw [← p.curve x y a]
  have e (i j k : ℕ) : rotateThree (interior P) a i j k = rotateThree P a i j k := by
    simp only [rotateThree,interior,gradient,add_assoc,add_comm,add_left_comm]
    ring
  simp only [curvature,e]

theorem Hollow.small (p : Hollow s P) (hs : s ≤ 3) (i j k : ℕ) : P i j k = 0 := by
  by_contra ne
  have := p.wt i j k ne
  have z : ¬(i=0 ∨ j=0 ∨ k=0) := fun h => ne (p.axes _ _ _ h)
  have ij : i=j := by omega
  subst j
  exact ne (neg_eq_self.mp (p.swap _ _ _).symm)

theorem three_point {u : ℕ → ℚ} (p : Jet.Compatible 3 u) (z : u 0 = u 3)
    (i : ℕ) (hi : i ≤ 3) : u i = u 0 := by
  have a := p 0 3 0 rfl
  have b := p 0 2 1 rfl
  norm_num [wedge,lowerSum,Jet.translated,sum_range_succ,bin,Nat.choose] at a b
  interval_cases i <;> linarith

theorem Node.axis_or_interior (p : Node P)
    (wt : ∀ i j k, P i j k ≠ 0 → i+j+k=s) (v : ∃ i j k, P i j k ≠ 0) :
    (s=3 ∧ P 0 3 0 ≠ 0) ∨
    (4 ≤ s ∧ Hollow s (interior P) ∧ ∃ i j k, interior P i j k ≠ 0) := by
  have w := p.hollow wt
  by_cases ne : ∃ i j k, interior P i j k ≠ 0
  · obtain ⟨i,j,k,t⟩ := ne
    exact Or.inr ⟨le_of_not_gt (fun z => t (w.small (by omega) _ _ _)),w,i,j,k,t⟩
  push Not at ne
  have d := Jet.of_interior (s:=s) (P:=P) (fun i j k _ => ne i j k)
  obtain ⟨i,j,k,t⟩ := v
  have h := wt _ _ _ t
  have r : s=3 := not_not.mp (fun h' => t (d.zero p h' _ _ _ h))
  rw [r] at h d ⊢
  left
  refine ⟨rfl,fun e => t ?_⟩
  have a := d 0 3 0 rfl
  have y := three_point (d.compatible p) (sub_eq_zero.mp (a.symm.trans e))
  rw [d i j k h]
  dsimp only
  rw [y i (by omega),y j (by omega),sub_self]

#print axioms TasakaFour.Column.Curvature.Node.hollow
#print axioms TasakaFour.Column.Curvature.Node.axis_or_interior
end
end TasakaFour.Column.Curvature
