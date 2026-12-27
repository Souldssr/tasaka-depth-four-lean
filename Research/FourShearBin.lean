import FourPairDual
import FourTripleComm
import FourShear
import FourLift

/-!
# Expansion of the average in the polynomial model of columns

The two binomial terms move to the other side by factorial
duality. The even shift expansion follows BrownBinomial.
-/
namespace TasakaFour.Mixed
noncomputable section
open Finset BrownThree Column Moments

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


theorem row_pair (i j : ℕ) (x y : ℂ) :
    ∑ a ∈ range (i+j+1), ((bin i (i+j-a) - bin j (i+j-a) : ℚ) : ℂ) *
        (powE a x * powE (i+j-a) y) =
      powE j x * evenShift i y x - powE i x * evenShift j y x := by
  have l := half_correction i j y x
  have r := half_correction j i y x
  rw [Nat.add_comm j i] at r
  rw [← sum_range_reflect _ (i+j+1)]
  trans powE j x * (evenShift i y x - powE i x) -
    powE i x * (evenShift j y x - powE j x)
  · rw [l,r,← sum_sub_distrib]
    apply sum_congr rfl
    intro a ha
    have := mem_range.mp ha
    rw [show i+j+1-1-a=i+j-a by omega,show i+j-(i+j-a)=a by omega]
    unfold bin
    push_cast
    ring
  · ring

variable {n : ℕ}
def wt (a b c : ℕ) : ℚ := scale a * scale b * scale c
def weight (f : Column.Triple.Form) (n : ℕ) : Coeff n :=
  fun u => f u.a u.b u.c / wt u.a u.b u.c

theorem wt_ne (a b c : ℕ) : wt a b c ≠ 0 :=
  mul_ne_zero (mul_ne_zero (scale_ne _) (scale_ne _)) (scale_ne _)

def tilt (f : Column.Triple.Form) : Column.Triple.Form :=
  fun a b c => Column.pair a (a+b) (fun i j => f i j c)

def diag (f : Column.Triple.Form) : Column.Triple.Form :=
  fun i j k => f j i k - f i j k

theorem extract (f : Column.Triple.Form) (v : Idx n) :
    (weight (tilt f) n v : ℂ) =
      ∑ u : Idx n, if u.c = v.c then (weight f n u : ℂ) *
       ((bin u.a v.b - bin u.b v.b : ℚ) : ℂ) else 0 := by
  unfold weight tilt Column.pair
  rw [sum_last _ _ _ v.total (fun i j c =>
    ((f i j c / wt i j c : ℚ) : ℂ) * ((bin i v.b - bin j v.b : ℚ) : ℂ))]
  rw [Finset.sum_div,Rat.cast_sum]
  apply sum_congr rfl
  intro i hi
  have := mem_range.mp hi
  rw [← Rat.cast_mul]
  congr 1
  unfold wt
  rw [← div_div, mul_comm (beta _ _ _),mul_div_assoc,
    beta_transpose v.a v.b i (v.a+v.b-i) (by omega)]
  ring

#print axioms TasakaFour.Mixed.row_pair
#print axioms TasakaFour.Mixed.extract
end
end TasakaFour.Mixed
