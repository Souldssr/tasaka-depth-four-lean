import FourJetTranslated

/-! # The initial equation, with its integer multiplier isolated -/
namespace TasakaFour.Column.Jet
noncomputable section
open Finset Curvature FaceConditions
variable {s n m r : ℕ} {f g : Slice} {a b c d : ℚ}
variable {u v : ℕ → ℚ}

def adjusted (s : ℕ) (u : ℕ → ℚ) (c : ℚ) (i : ℕ) :=
  2*u i - c*4^i + 2*c*4^(s+1-i)

def offset (c : ℚ) (k i j : ℕ) : ℚ := c*9^(k+1)*(4^i-4^j)

def adjustedDiff (v : ℕ → ℚ) (c : ℚ) (k : ℕ) : Slice :=
  fun i j => v i - v j + offset c k i j

theorem Reflection.adjust (p : Reflection s u c) (i j k : ℕ) (e : i+j+k=s) :
    adjustedDiff (adjusted s u c) c k i j = 2 * translated u k i j := by
  rw [p.formula _ _ _ e,adjustedDiff,adjusted,adjusted,offset,
    show s+1-i=j+(k+1) by omega,show s+1-j=i+(k+1) by omega,pow_add,pow_add]
  linear_combination -c*(4^i-4^j)*extra_eq k

theorem Reflection.center (p : Reflection s u c) (i j : ℕ)
    (hi : 0 < i) (hj : 0 < j) (h : i+j=s+1) :
    adjusted s u c i - adjusted s u c j = c*(4^j-4^i) := by
  rw [adjusted,adjusted,show s+1-i=j by omega,show s+1-j=i by omega]
  linear_combination 2 * p i j hi hj h

def mult (i : ℕ) := i*(2*i+3)

theorem first_bin (i : ℕ) : bin i 0 - 1 = (mult i : ℚ) := by
  unfold bin mult
  rw [show 2*(0+1)=2 by omega,Nat.choose_two_right,show 2*(i+1)-1=2*i+1 by omega,
    mul_assoc,Nat.mul_div_cancel_left _ (by omega)]
  push_cast
  ring

def Initial (s : ℕ) (v : ℕ → ℚ) (c : ℚ) : Prop :=
  ∀ m k, m+1+k=s → (mult (m+1) : ℚ) * (v (m+1)-v 0) =
    (mult (m+1) : ℚ) * offset c k 0 (m+1) +
    ∑ t ∈ range m, bin (m+1) (t+1) * adjustedDiff v c k (t+1) (m-t)

theorem Compatible.initial (p : Compatible s u) (r : Reflection s u c) :
    Initial s (adjusted s u c) c := by
  intro m k mk
  let g := adjustedDiff (adjusted s u c) c k
  have w : wedge g 0 (m+1) = 0 := by
    rw [wedge_agree (g:=translated u k) _ _ 2 (fun i j ij =>
      r.adjust _ _ _ (by omega)),p _ _ _ (by omega),mul_zero]
  have z (v : Slice) : lowerSum v 0 (m+1) = 0 := by simp [lowerSum]
  rw [wedge,z,sub_zero,lowerSum,sum_range_succ'] at w
  simp only [Nat.add_zero,Nat.sub_zero,Nat.add_sub_add_right] at w
  rw [← first_bin]
  unfold g at w
  unfold adjustedDiff at w ⊢
  linear_combination -w

#print axioms TasakaFour.Column.Jet.Reflection.center
#print axioms TasakaFour.Column.Jet.Compatible.initial
end
end TasakaFour.Column.Jet
