import BrownTriple

/- Zero-based index i corresponds to the odd index 2(i+1)+1. -/
namespace BrownThree
noncomputable section
open Finset

def beta (i p q : ℕ) : ℚ :=
  (Nat.choose (2*(i+1)) (2*(q+1)) : ℚ) - Nat.choose (2*(i+1)) (2*(p+1))

def evenShift (i : ℕ) (x y : ℂ) : ℂ := (powE i (x+y) + powE i (x-y))/2

def correction (i j : ℕ) (x y : ℂ) : ℂ :=
  powE j x * (evenShift i x y - powE i x) - powE j y * (evenShift i x y - powE i y)

private theorem sum_pairs (a : ℕ → ℂ) (m : ℕ) :
    ∑ k ∈ range (2*m+1), a k =
      ∑ j ∈ range (m+1), a (2*j) + ∑ j ∈ range m, a (2*j+1) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [show 2*(m+1)+1 = 2*m+1+1+1 by omega,sum_range_succ,sum_range_succ,ih,
      sum_range_succ (fun j => a (2*j)) (m+1),sum_range_succ (fun j => a (2*j+1)) m]
    rw [show 2*(m+1) = 2*m+1+1 by omega]
    ring_nf

private theorem shift_expansion (i : ℕ) (x y : ℂ) :
    evenShift i x y =
      ∑ j ∈ range (i+1+1),
        x^(2*j) * y^(2*(i+1)-2*j) * (Nat.choose (2*(i+1)) (2*j) : ℂ) := by
  have e (x : ℂ) : powE i (x+y) =
      ∑ j ∈ range (i+1+1),
        x^(2*j) * y^(2*(i+1)-2*j) * (Nat.choose (2*(i+1)) (2*j) : ℂ)
      + ∑ j ∈ range (i+1),
        x^(2*j+1) * y^(2*(i+1)-(2*j+1)) * (Nat.choose (2*(i+1)) (2*j+1) : ℂ) := by
    rw [powE,add_pow,sum_pairs]
  unfold evenShift
  rw [show x-y = -(-x+y) by ring,powE_neg,e x,e (-x)]
  simp only [pow_succ (-x) (2*_),pow_mul (-x) 2,neg_sq,mul_neg,neg_mul,
    Finset.sum_neg_distrib]
  ring_nf

private theorem half_correction (i j : ℕ) (x y : ℂ) :
    powE j y * (evenShift i x y - powE i y) =
      ∑ p ∈ range (i+j+1),
        (Nat.choose (2*(i+1)) (2*(p+1)) : ℂ) * (powE p x * powE (i+j-p) y) := by
  rw [shift_expansion, sum_range_succ']
  have tz : x^(2*0) * y^(2*(i+1)-2*0) * (Nat.choose (2*(i+1)) (2*0) : ℂ) =
      powE i y := by simp [powE]
  rw [tz,add_sub_cancel_right,Finset.mul_sum]
  let F (p : ℕ) : ℂ :=
    (Nat.choose (2*(i+1)) (2*(p+1)) : ℂ) * (powE p x * powE (i+j-p) y)
  trans ∑ p ∈ range (i+1), F p
  · apply sum_congr rfl
    intro p hp
    rw [mem_range] at hp
    unfold F powE
    rw [show 2*(i+j-p+1) = 2*(j+1) + (2*(i+1)-2*(p+1)) by omega, pow_add]
    ring_nf
  · apply sum_subset (range_mono (by omega))
    intro p _ hp
    rw [mem_range] at hp
    unfold F
    rw [Nat.choose_eq_zero_of_lt (by omega),Nat.cast_zero,zero_mul]

theorem correction_sum (i j : ℕ) (x y : ℂ) :
    correction i j x y = ∑ p ∈ range (i+j+1),
      (beta i p (i+j-p) : ℂ) * (powE p x * powE (i+j-p) y) := by
  have symm : evenShift i y x = evenShift i x y := by
    unfold evenShift
    rw [add_comm y x,powE_swap i x y]
  unfold correction
  rw [half_correction i j x y,← symm,half_correction i j y x]
  rw [← sum_range_reflect _ (i+j+1), ← sum_sub_distrib]
  apply sum_congr rfl
  intro p hp
  rw [mem_range] at hp
  rw [show i+j+1-1-p = i+j-p by omega,show i+j-(i+j-p) = p by omega]
  unfold beta
  push_cast
  ring_nf

theorem pos2_two (i j : ℕ) (x y : ℂ) :
    pos2 (two i j) x y = powE i x * powE j y + correction i j x y := by
  unfold pos2 two correction evenShift
  rw [show -x-y = -(x+y) by ring]
  simp only [powE_neg,powE_zero,zero_sub,sub_zero]
  ring_nf

end
end BrownThree
