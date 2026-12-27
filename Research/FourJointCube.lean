import FourJointStep

/-! A common norm for an entire family of estimates. The maximum is
taken on the real cube for the original polynomial, including its
thirteen forced linear factors. -/
namespace TasakaFour.EvenRows.Graph.EdgeOrder
noncomputable section
open Finset BrownThree
variable {f g : Tri}

namespace Probe

namespace Drift
variable {B H M : ℝ} {k : ℕ}

def Scale (m : ℕ) (f : Tri) : Prop :=
  ∀ u t x y : ℂ, f (u*t) (u*x) (u*y) = u^m * f t x y

theorem dressed_scale (p : Grade k g) : Scale (2*k+13) (dress g) := by
  intro u t x y
  rw [dress,dress,shell_scale,p.scale,pow_add]
  ring

variable {m : ℕ}

theorem shrink (a : Scale m f) (z : BoxBound f 1 M) (u : 0 < H) :
    BoxBound f H (H^m*M) := by
  intro t x y i j l
  have v (r : ℝ) (h : |r| ≤ H) : |r/H| ≤ 1 := by
    rw [abs_div,abs_of_pos u,div_le_iff₀ u,one_mul]
    exact h
  have s (r : ℝ) : (H:ℂ) * ((r/H:ℝ):ℂ) = r := by
    rw [← Complex.ofReal_mul,mul_div_cancel₀ _ u.ne']
  have e := congrArg norm (a (H:ℂ) (t/H:ℝ) (x/H:ℝ) (y/H:ℝ))
  rw [s,s,s,norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_pos u] at e
  rw [e]
  exact mul_le_mul_of_nonneg_left (z _ _ _ (v _ i) (v _ j) (v _ l)) (by positivity)

theorem poly_cont {q : Four} (p : Poly q) : Continuous q := by
  induction p with
  | cn _ => exact continuous_const
  | add _ _ a b => exact a.add b
  | mulVar _ i h => exact h.mul (continuous_apply i)

def Maximum (f : Tri) (M : ℝ) : Prop :=
  0 < M ∧ BoxBound f 1 M ∧ ∃ t x y : ℝ, |t| ≤ 1 ∧ |x| ≤ 1 ∧ |y| ≤ 1 ∧ ‖f t x y‖ = M

theorem cube_max (a : Scale m f) (p : Poly3 f) (ne : f ≠ 0) : ∃ M, Maximum f M := by
  let lo : Fin 3 → ℝ := fun _ => -1
  let hi : Fin 3 → ℝ := fun _ => 1
  let E (v : Fin 3 → ℝ) := ‖f (v 0) (v 1) (v 2)‖
  have c : Continuous E := by
    have ht := poly_cont (p _ _ _ (.var 0) (.var 1) (.var 2))
    let A (v : Fin 3 → ℝ) : Fin 4 → ℂ := ![v 0,v 1,v 2,0]
    have ca : Continuous A := by
      apply continuous_pi
      intro i
      fin_cases i <;> simp only [A] <;> fun_prop
    exact (ht.comp ca).norm
  have l : lo ≤ hi := by intro i; change (-1:ℝ) ≤ 1; norm_num
  obtain ⟨v,hv,mx⟩ := (isCompact_Icc (a:=lo) (b:=hi)).exists_isMaxOn
    (Set.nonempty_Icc.mpr l) c.continuousOn
  let M := E v
  have u : BoxBound f 1 M := by
    intro t x y i j n
    apply mx (a:=![t,x,y])
    have w (r : Fin 3) : |(![t,x,y] : Fin 3 → ℝ) r| ≤ 1 := by
      fin_cases r
      · exact i
      · exact j
      exact n
    exact ⟨fun r => (abs_le.mp (w r)).1,fun r => (abs_le.mp (w r)).2⟩
  have b (i : Fin 3) : |v i| ≤ 1 := abs_le.mpr ⟨hv.1 i,hv.2 i⟩
  refine ⟨M,?_,u,v 0,v 1,v 2,b 0,b 1,b 2,rfl⟩
  by_contra! e
  have zero (t x y : ℝ) : f t x y = 0 := by
    let R := 1 + |t| + |x| + |y|
    have r : 0 < R := by unfold R; positivity
    apply norm_le_zero_iff.mp
    apply (shrink a u r t x y ?_ ?_ ?_).trans
    · exact mul_nonpos_of_nonneg_of_nonpos (by positivity) e
    all_goals unfold R; linarith [abs_nonneg t,abs_nonneg x,abs_nonneg y]
  apply ne
  funext t x y
  apply (on_line p var1 (cn1 x) (cn1 y)).naturals _ t
  intro i
  apply (on_line p (cn1 i) var1 (cn1 y)).naturals _ x
  intro j
  apply (on_line p (cn1 i) (cn1 j) var1).naturals _ y
  intro r
  simpa using zero i j r

#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.Drift.shrink
#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.Drift.cube_max
end Drift
end Probe

end
end TasakaFour.EvenRows.Graph.EdgeOrder
