import FourJetSequence

/-! # Solving the recurrence starting at the middle of the interval -/
namespace TasakaFour.Column.Jet
noncomputable section
open Finset Curvature FaceConditions
variable {s n m r : ℕ} {f g : Slice} {a b c d : ℚ}
variable {u : ℕ → ℚ}

def Reflection (s : ℕ) (u : ℕ → ℚ) (c : ℚ) : Prop :=
  ∀ i j, 0 < i → 0 < j → i+j=s+1 → u i-u j = c*(4^i-4^j)

theorem Compatible.reflect (p : Compatible s u) (hs : 2 ≤ s) : ∃ c, Reflection s u c := by
  let a := s/2
  let b := s+1-a
  have hab : a < b := by unfold b a; omega
  have z : (4:ℚ)^a - 4^b ≠ 0 :=
    (sub_neg.mpr (pow_lt_pow_right₀ (by norm_num : (1:ℚ) < 4) hab)).ne
  let c := (u a-u b) / (4^a-4^b)
  have t : u a-u b=c*((4:ℚ)^a-4^b) := (div_mul_cancel₀ _ z).symm
  have eq (d : ℕ) (i j : ℕ) (hi : 0 < i) (hj : 0 < j) (h : i+j=s+1)
      (li : i≤d) (lj : j≤d) : u i-u j=c*((4:ℚ)^i-4^j) := by
    induction d generalizing i j with
    | zero => omega
    | succ d ih =>
      have aux (i j : ℕ) (hi : 0 < i) (h : i+j=s+1) (ij : i < j) (lj : j ≤ d+1) :
          u i-u j=c*((4:ℚ)^i-4^j) := by
        by_cases near : j ≤ i+2
        · have e : i=a ∧ j=b := by unfold b a; omega
          rw [e.1,e.2,t]
        have w := p.recurrence (i-1) (j-3) (by omega)
        rw [show i-1+1=i by omega,show j-3+3=j by omega,show i-1+2=i+1 by omega,
          show j-3+2=j-1 by omega,show i-1+3=i+2 by omega,show j-3+1=j-2 by omega,
          ih (i+1) (j-1) (by omega) (by omega) (by omega) (by omega) (by omega),
          ih (i+2) (j-2) (by omega) (by omega) (by omega) (by omega) (by omega)] at w
        have e : (4:ℚ)^j=4^(j-2)*4^2 := by rw [← pow_add,show j-2+2=j by omega]
        have l : (4:ℚ)^(j-1)=4^(j-2)*4 := by rw [← pow_succ,show j-2+1=j-1 by omega]
        rw [l,pow_add,pow_add] at w
        rw [e]
        linear_combination w/4
      rcases lt_trichotomy i j with l|rfl|l
      · exact aux i j hi h l lj
      · ring
      linear_combination -aux j i hj (by omega) l li
  exact ⟨c,fun i j hi hj h => eq (s+1) i j hi hj h (by omega) (by omega)⟩

#print axioms TasakaFour.Column.Jet.Compatible.reflect
end
end TasakaFour.Column.Jet
