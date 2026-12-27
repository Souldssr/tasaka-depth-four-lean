import FourMomentRow

/-! # Classification of a completely symmetric normalized moment -/
namespace TasakaFour.Column.Curvature
noncomputable section
open Finset LinearMap
variable {n : ℕ} {q : Rows n} {f : Tensor}
open BrownThree Module
variable {s t : ℕ}
open FaceConditions Recovery
variable {P W : Triple.Form} {l : ℕ}

namespace SymMom
variable (p : SymMom P W)
include p

theorem zero (h : ∀ i, W 0 0 i = 0) : ∀ i j k, P i j k = 0 := by
  intro l
  induction l using Nat.strong_induction_on with
  | h l ih =>
    have z : ∀ i j k, i < l → P i j k = 0 := fun i j k lt => ih i lt j k
    have a (k : ℕ) : W l 0 k = 0 := by
      cases l with
      | zero => exact h k
      | succ l =>
        rw [p.first,← p.floor (l:=0) (fun _ _ _ lt => (Nat.not_lt_zero _ lt).elim),
          z _ _ _ (by omega)]
    have e (i : ℕ) : ∀ j, W l i j = 0 := by
      induction i using Nat.strong_induction_on with
      | h i prev =>
        intro j
        by_cases hi : i=0
        · exact hi ▸ a j
        cases j with
        | zero => rw [p.last,a]
        | succ j => exact p.step z i (by omega) prev j
    intro j k
    cases j with
    | zero => exact p.floor_zero z k
    | succ j => rw [p.floor z,e]

omit p in
theorem sub {Q V : Triple.Form} (p : SymMom P W) (q : SymMom Q V) :
    SymMom (P-Q) (W-V) := by
  constructor
  · intro i j k
    simp only [Pi.sub_apply]
    linear_combination p.skew i j k - q.skew i j k
  · intro i j k
    simp only [Pi.sub_apply]
    linear_combination p.jac i j k - q.jac i j k
  · intro i j k
    simp only [Pi.sub_apply,p.first i j k,q.first i j k]
  · intro i j k
    simp only [Pi.sub_apply,p.last i j k,q.last i j k]
  intro i j k
  have h := p.read i j k
  have u := q.read i j k
  simp only [lowerSum,level,Pi.sub_apply,mul_sub,sum_sub_distrib] at *
  linear_combination h - u

def elementary (w : ℕ → ℚ) : Triple.Form :=
  fun i j k => (if i=0 then w (i+j+k-1) else 0) - (if j=0 then w (i+j+k-1) else 0)

def equalSum (w : ℕ → ℚ) : Triple.Form := fun i j k => w (i+j+k)

omit p in
theorem unit (w : ℕ → ℚ) : SymMom (elementary w) (equalSum w) := by
  constructor
  · intro i j k
    rw [elementary,elementary,add_comm i j]
    ring
  · intro i j k
    unfold elementary
    rw [show j+k+i=i+j+k by omega,show k+i+j=i+j+k by omega]
    ring
  · intro i j k
    rw [equalSum,equalSum,add_comm i j]
  · intro i j k
    rw [equalSum,equalSum,show i+j+k=i+k+j by omega]
  intro i j k
  rw [lowerSum,sum_eq_single_of_mem 0 (mem_range.mpr (by omega))]
  · have b : bin (i+1) 0 = bin (i+1) i := by
      simpa using (bin_rev (i+1) 0 (by omega)).symm
    simp only [level,elementary,equalSum,b,tsub_zero,ite_true,show i+1+j≠0 by omega,
      ite_false,show 0+(i+1+j)+k-1=i+j+k by omega]
  intro r hr n
  have := mem_range.mp hr
  simp [level,elementary,n,show i+1+j-r≠0 by omega]

theorem classify (i j k : ℕ) : W i j k = W 0 0 (i+j+k) := by
  have e := (p.sub (unit (W 0 0))).zero (fun t => by simp [equalSum])
  have a : P=elementary (W 0 0) := by
    funext x y z
    exact sub_eq_zero.mp (e x y z)
  have b := p.read i j k
  rw [a,(unit (W 0 0)).read] at b
  exact mul_left_cancel₀ (adjacent_ne _) b.symm

end SymMom
#print axioms TasakaFour.Column.Curvature.SymMom.classify
end
end TasakaFour.Column.Curvature
