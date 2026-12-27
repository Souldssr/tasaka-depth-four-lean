import FourCrownPeak

/-! A uniform obstruction to variation bounded by a small fraction of one
nonzero value. Only the central line and two comparison lines are needed. -/
namespace TasakaFour.EvenRows.Graph.EdgeOrder
noncomputable section
open Finset BrownThree
variable {f g : Tri}

variable {n : ℕ} {v : Rows n}

/-- For a common upper bound on the change at fixed energy, only the
three indicated comparisons are used. The conclusion holds also at Q = 0. -/
theorem Residue.bound (h : Residue g) (t x y : ℂ) {D : ℝ}
    (r : ∀ a b c w : ℂ, energy a b c = 46*w^2 → ‖energy a b c‖ ≤ ‖energy t x y‖ →
      ‖g a b c - central g w‖ ≤ D) :
    ‖g t x y‖ ≤ 9/2 * D := by
  obtain ⟨v,e,m⟩ := energy_match t x y
  have l := r t x y v e le_rfl
  have z : Variation g ‖v‖ D := by
    intro u hu w
    have k : ‖u‖^2 ≤ ‖v‖^2 := pow_le_pow_left₀ (norm_nonneg _) hu 2
    constructor
    · have a : energy u (3*u) (-2*u) = 39*u^2 := by unfold energy; ring
      intro j
      apply r _ _ _ _ (a.trans j)
      rw [a,m,norm_mul,norm_pow]
      norm_num
      linarith only [k,sq_nonneg ‖v‖]
    have a : energy (2*u) (3*u) (-u) = 30*u^2 := by unfold energy; ring
    intro j
    apply r _ _ _ _ (a.trans j)
    rw [a,m,norm_mul,norm_pow]
    norm_num
    linarith only [k,sq_nonneg ‖v‖]
  linarith only [norm_le_norm_sub_add (g t x y) (central g v),l,h.disk v z]

theorem Residue.radial (h : Residue g)
    (same : ∀ a b c w, energy a b c = 46*w^2 → g a b c = central g w)
    (t x y : ℂ) : g t x y = 0 := by
  apply norm_le_zero_iff.mp
  simpa only [mul_zero] using h.bound t x y (D:=0)
    (fun a b c w e _ => by rw [same a b c w e,sub_self,norm_zero])

theorem Residue.oscillation (h : Residue g) (t x y : ℂ) (ne : g t x y ≠ 0)
    (k : ℝ) (hk : k < 2/9) :
    ∃ a b c w, energy a b c = 46*w^2 ∧ ‖energy a b c‖ ≤ ‖energy t x y‖ ∧
      k * ‖g t x y‖ < ‖g a b c - central g w‖ := by
  by_contra! small
  have u := h.bound t x y small
  nlinarith only [u, mul_lt_mul_of_pos_right hk (norm_pos_iff.mpr ne)]

/-- The obstruction applies directly to a row of the Brown matrix. -/
theorem double_oscillation (h : C₄ n (doubleRow v) = 0) (a b x y : ℂ)
    (ne : area distance v 0 a b 0 x y ≠ 0) :
    ∃ g : Tri, Residue g ∧ ∃ t r s, g t r s ≠ 0 ∧
      ∀ k : ℝ, k < 2/9 → ∃ i j l w, energy i j l = 46*w^2 ∧
        ‖energy i j l‖ ≤ ‖energy t r s‖ ∧ k * ‖g t r s‖ < ‖g i j l - central g w‖ := by
  obtain ⟨f,hf,t,r,s,z⟩ := leader_failure h a b x y ne
  obtain ⟨g,p,rfl⟩ := (leader_quotient f).mp hf
  have nz : g t r s ≠ 0 := by intro e; exact z (by rw [dress,e,mul_zero])
  exact ⟨g,p,t,r,s,nz,p.oscillation _ _ _ nz⟩

#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Residue.bound
#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Residue.radial
#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Residue.oscillation
#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.double_oscillation

end
end TasakaFour.EvenRows.Graph.EdgeOrder
