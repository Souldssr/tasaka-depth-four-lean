import FourSeriesPeriods

/-!
# Inverting the convolution in the two indices

These operators on infinite tables are locally finite. Their
diagonal is the nonzero constant 1/2. No completion is needed.
-/
namespace TasakaFour.Column.Series
noncomputable section
open Finset BrownThree Moments
open TasakaFour.SliceForm (Binary Hom Parity ZeroTrace slide)
variable {s n r k : ℕ} {p : Binary}
open FaceConditions Recovery

def smooth (w : Slice) : Slice := fun i j =>
  ∑ b ∈ range (i+1), w (i-b) j / scale b

def transpose (w : Slice) : Slice := fun i j => w j i

def second (w : Slice) : Slice := transpose (smooth (transpose w))

def twice (w : Slice) : Slice := smooth (second w)

def invert (g : Slice) : Slice
  | 0,j => 2*g 0 j
  | i+1,j => 2*(g (i+1) j - ∑ b ∈ range (i+1), invert g (i+1-(b+1)) j / scale (b+1))
termination_by i _ => i
decreasing_by omega

variable {g w : Slice}

theorem smooth_step (w : Slice) (i j : ℕ) :
    smooth w i j = w i j/2 + ∑ b ∈ range i, w (i-(b+1)) j / scale (b+1) := by
  rw [smooth,sum_range_succ',Nat.sub_zero,show scale 0=2 by norm_num [scale,Nat.factorial]]
  ring

theorem smooth_invert (g : Slice) : smooth (invert g) = g := by
  funext i j
  rw [smooth_step]
  cases i with
  | zero => simp [invert]
  | succ i =>
    conv_lhs => lhs; lhs; rw [invert]
    ring

theorem smooth_inj (e : smooth w = smooth g) : w = g := by
  funext i j
  induction i using Nat.strong_induction_on with
  | h i ih =>
    have a := congrFun (congrFun e i) j
    rw [smooth_step,smooth_step] at a
    have b : (∑ t ∈ range i, w (i-(t+1)) j / scale (t+1)) =
        ∑ t ∈ range i, g (i-(t+1)) j / scale (t+1) := by
      apply sum_congr rfl
      intro t ht
      have := mem_range.mp ht
      rw [ih _ (by omega)]
    rw [b] at a
    linarith

theorem second_eq (w : Slice) (i j : ℕ) :
    second w i j = ∑ b ∈ range (j+1), w i (j-b) / scale b := rfl

theorem twice_transpose (w : Slice) : twice (transpose w) = transpose (twice w) := by
  funext i j
  change (∑ b ∈ range (i+1), (∑ c ∈ range (j+1), w (j-c) (i-b) / scale c) / scale b) =
    ∑ c ∈ range (j+1), (∑ b ∈ range (i+1), w (j-c) (i-b) / scale b) / scale c
  simp only [sum_div]
  rw [sum_comm]
  apply sum_congr rfl
  intro c _
  apply sum_congr rfl
  intro b _
  ring

theorem twice_inj (e : twice w = twice g) : w = g := by
  have a : smooth (transpose w) = smooth (transpose g) :=
    congrArg transpose (smooth_inj e)
  exact congrArg transpose (smooth_inj a)

def source (g : Slice) := transpose (invert (transpose (invert g)))

theorem twice_source (g : Slice) : twice (source g) = g := by
  change smooth (transpose (smooth (invert (transpose (invert g))))) = g
  rw [smooth_invert]
  exact smooth_invert g

theorem source_skew (t : ∀ i j, g i j = -g j i) (i j : ℕ) :
    source g i j = -source g j i := by
  suffices source g = fun a b => -transpose (source g) a b from congrFun (congrFun this i) j
  apply twice_inj
  rw [twice_source]
  have h : ∀ f : Slice, twice (fun a b => -f a b) = fun a b => -twice f a b := by
    intro f
    funext a b
    simp only [twice,smooth,second_eq,neg_div,sum_neg_distrib]
  rw [h,twice_transpose,twice_source]
  exact funext fun a => funext fun b => t a b

#print axioms TasakaFour.Column.Series.twice_source
#print axioms TasakaFour.Column.Series.source_skew
end
end TasakaFour.Column.Series
