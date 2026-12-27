import FourWallJump

/-! A common height for the two sides of the wall. For 0 ≤ r ≤ 1 the
angular term at (r,-1) is max (3+3r) (5-3r), changing branch at 1/3. -/
namespace TasakaFour.EvenRows.Graph.EdgeOrder
noncomputable section
open Finset BrownThree
variable {f g : Tri}

namespace Probe

namespace Wall
open Drift
variable {B H M : ℝ} {m : ℕ}

def height (t x y : ℝ) :=
  18*|t| + max (3*(|x|+|y|)) (max (5*|x|-3*|y|) (5*|y|-3*|x|))

theorem fits {t x y : ℝ} : height t x y ≤ H ↔
    18*|t|+3*(|x|+|y|) ≤ H ∧ 18*|t|+(5*|x|-3*|y|) ≤ H ∧
    18*|t|+(5*|y|-3*|x|) ≤ H := by
  simp only [height,add_max,max_le_iff]

theorem height_div (t x y : ℝ) (p : 0 < H) :
    height (t/H) (x/H) (y/H) = height t x y / H := by
  simp only [height,abs_div,abs_of_pos p,← mul_div_assoc,← sub_div,← add_div,
    max_div_div_right p.le]

def Envelope (f : Tri) (H B : ℝ) : Prop :=
  ∀ t x y : ℝ, height t x y ≤ H → ‖f t x y‖ ≤ B

structure Peak (f : Tri) (M : ℝ) : Prop where
  positive : 0 < M
  bound : Envelope f 1 M
  attained : ∃ t x y : ℝ, height t x y ≤ 1 ∧ ‖f t x y‖ = M

theorem dilate (a : Scale m f) (z : Envelope f 1 M) (u : 0 < H) :
    Envelope f H (H^m*M) := by
  intro t x y i
  have s (r : ℝ) : (H:ℂ) * ((r/H:ℝ):ℂ) = r := by
    rw [← Complex.ofReal_mul,mul_div_cancel₀ _ u.ne']
  have e := congrArg norm (a (H:ℂ) (t/H:ℝ) (x/H:ℝ) (y/H:ℝ))
  rw [s,s,s,norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_pos u] at e
  rw [e]
  apply mul_le_mul_of_nonneg_left (z _ _ _ ?_) (by positivity)
  rwa [height_div _ _ _ u,div_le_iff₀ u,one_mul]

theorem exists_peak (a : Scale m f) (p : Poly3 f) (ne : f ≠ 0) : ∃ M, Peak f M := by
  let lo : Fin 3 → ℝ := fun _ => -1
  let hi : Fin 3 → ℝ := fun _ => 1
  let S := {v : Fin 3 → ℝ | height (v 0) (v 1) (v 2) ≤ 1}
  have compact : IsCompact S := by
    have c : Continuous (fun v : Fin 3 → ℝ => height (v 0) (v 1) (v 2)) := by
      unfold height
      fun_prop
    apply (isCompact_Icc (a:=lo) (b:=hi)).of_isClosed_subset (isClosed_le c continuous_const)
    intro v h
    obtain ⟨i,j,_⟩ := fits.mp (show height (v 0) (v 1) (v 2) ≤ 1 from h)
    have w (r : Fin 3) : |v r| ≤ 1 := by
      have a := abs_nonneg (v 0)
      have b := abs_nonneg (v 1)
      have d := abs_nonneg (v 2)
      fin_cases r
      · change |v 0| ≤ 1
        linarith only [a,b,d,i]
      · change |v 1| ≤ 1
        linarith only [a,b,d,i]
      change |v 2| ≤ 1
      linarith only [a,b,d,i]
    exact ⟨fun r => (abs_le.mp (w r)).1,fun r => (abs_le.mp (w r)).2⟩
  let E (v : Fin 3 → ℝ) := ‖f (v 0) (v 1) (v 2)‖
  have c : Continuous E := by
    have ht := poly_cont (p _ _ _ (.var 0) (.var 1) (.var 2))
    let A (v : Fin 3 → ℝ) : Fin 4 → ℂ := ![v 0,v 1,v 2,0]
    have ca : Continuous A := by
      apply continuous_pi
      intro i
      fin_cases i <;> simp only [A] <;> fun_prop
    exact (ht.comp ca).norm
  obtain ⟨v,hv,mx⟩ := compact.exists_isMaxOn
    (show S.Nonempty from ⟨0,by simp [S,height]⟩) c.continuousOn
  let M := E v
  have u : Envelope f 1 M := fun t x y h => mx (a:=![t,x,y]) h
  refine ⟨M,?_,u,v 0,v 1,v 2,hv,rfl⟩
  obtain ⟨N,i,_,t,x,y,_,_,_,b⟩ := cube_max a p ne
  let R := 1 + height t x y
  have h : 0 ≤ height t x y := by unfold height; positivity
  have j := dilate a u (show 0 < R by unfold R; linarith) t x y (by unfold R; linarith)
  rw [b] at j
  exact pos_of_mul_pos_right (i.trans_le j) (pow_nonneg (by unfold R; linarith) _)

#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.Wall.dilate
#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.Wall.exists_peak
end Wall
end Probe

end
end TasakaFour.EvenRows.Graph.EdgeOrder
