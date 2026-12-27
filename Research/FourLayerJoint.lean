import FourLayerLocal

/-! A nonzero solution has two arbitrarily close readings that cannot
coincide, at the same T and U, even in the exponentially small region. -/
namespace TasakaFour.EvenRows.Graph.EdgeOrder
noncomputable section
open Finset BrownThree Polynomial
variable {f g : Tri}

namespace Probe
namespace Elimination
open Drift
variable {q r m j : ℕ}

namespace Layer
variable {k n a b i : ℕ}

variable {M B : ℝ}

def Variation (k : ℕ) (g : Tri) (M : ℝ) : Prop :=
  ∀ L : ℝ, M < L → ∀ ε : ℝ, 0 < ε →
    ∃ t ∈ Set.Ioo (2:ℝ) (2+ε), ∃ y ∈ Set.Ioo (0:ℝ) (min 1 ε),
      ‖g 1 (1/t:ℝ) (y/t:ℝ)‖ < L / t^(2*k) ∧
      ‖g 1 (radius y/t:ℝ) 0‖ < L / t^(2*k) ∧
      g 1 (1/t:ℝ) (y/t:ℝ) ≠ g 1 (radius y/t:ℝ) 0

theorem separated (p : Grade k g) (h : Residue g) (d : 9 ≤ k) (ne : g ≠ 0)
    {δ : ℝ} (a : 0 < δ) :
    ∃ t ∈ Set.Ioo (2:ℝ) (2+δ), ∃ y ∈ Set.Ioo (0:ℝ) δ, g t 1 y ≠ g t (radius y) 0 := by
  by_contra! w
  exact ne (mixed_detect p h d (level_test p (show (2:ℝ)<2+δ by linarith) a w))

theorem variation (p : Grade k g) (h : Residue g) (d : 9 ≤ k) (ne : g ≠ 0)
    (z : Maximum g M) : Variation k g M := by
  intro L l ε e
  obtain ⟨δ,a,b⟩ := nearby p h z l
  obtain ⟨t,ht,y,hy,u⟩ := separated p h d ne (show 0 < min δ (min 1 ε) by positivity)
  obtain ⟨i,j⟩ := lt_min_iff.mp hy.2
  have q := ht.2.trans_le (add_le_add_right (min_le_left δ (min 1 ε)) 2)
  have r := ht.2.trans_le (add_le_add_right
    ((min_le_right δ (min 1 ε)).trans (min_le_right 1 ε)) 2)
  obtain ⟨s,w⟩ := b t ⟨ht.1,q⟩ y ⟨hy.1,i⟩
  have c : 0 < t := by linarith [ht.1]
  refine ⟨t,⟨ht.1,r⟩,y,⟨hy.1,j⟩,?_,?_,?_⟩
  · have v := Network.divide_height p t t 1 y c
    rw [div_self c.ne',Complex.ofReal_one] at v
    rw [v]
    exact div_lt_div_of_pos_right s (by positivity)
  · have v := Network.divide_height p t t (radius y) 0 c
    rw [div_self c.ne',zero_div,Complex.ofReal_one,Complex.ofReal_zero] at v
    rw [v]
    exact div_lt_div_of_pos_right w (by positivity)
  intro eq
  have v (x : ℝ) : (t:ℂ)*((x/t:ℝ):ℂ) = x := by
    rw [← Complex.ofReal_mul,mul_div_cancel₀ _ c.ne']
  have f := p.scale (t:ℂ) 1 (1/t:ℝ) (y/t:ℝ)
  have a := p.scale (t:ℂ) 1 (radius y/t:ℝ) 0
  rw [mul_one,v,v,Complex.ofReal_one,eq] at f
  rw [mul_one,v,mul_zero] at a
  exact u (f.trans a.symm)

theorem joint_variation (p : Grade k g) (h : Residue g) (d : 9 ≤ k) (ne : g ≠ 0)
    (z : Restrictions k g M B) : Restrictions k g M B ∧ Variation k g M :=
  ⟨z,variation p h d ne z.quotient⟩

#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.Elimination.Layer.separated
#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.Elimination.Layer.variation
#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.Elimination.Layer.joint_variation
end Layer
end Elimination
end Probe

end
end TasakaFour.EvenRows.Graph.EdgeOrder
