import FourSplitTable

/-! # A symmetric matrix test independent of the original four-letter column -/
namespace TasakaFour.Column.Curvature
noncomputable section
open Finset
variable {n : ℕ} {q : Rows n} {f : Tensor}
open BrownThree Module
variable {s t : ℕ}
open FaceConditions Recovery
variable {P W : Triple.Form} {l : ℕ}
variable {F G : Tensor}
namespace SplitTable
variable {a b m k : ℕ} {g v : ℕ → ℚ} {Z : Slice}

structure Balanced (n : ℕ) (Z : Slice) : Prop where
  sym : ∀ i j, i+j ≤ n → Z i j = Z j i
  sum : ∀ i j b, i+j+b=n → pas (Z i) b + pas (Z j) b = 0

def Rigid (n : ℕ) : Prop :=
  ∀ Z : Slice, Balanced n Z → (∀ i ≤ n, Z i 0 = 0) →
    ∀ i j, i+j ≤ n → Z i j = 0

theorem balanced (n : ℕ) (p : Split P) : Balanced n (matrix n P) :=
  ⟨symmetric p,balance p⟩

theorem determined (p : Split P) (r : Rigid n) (z : ∀ i j, P i j 1 = 0)
    (i j k : ℕ) (h : i+j+k=n+1) : P i j k = 0 := by
  have y (i : ℕ) (_hi : i ≤ n) : matrix n P i 0 = 0 := by
    have e := row n P i 0
    rw [pas,sum_range_one,z] at e
    exact (mul_eq_zero.mp e).resolve_left (adjacent_ne 0)
  have u := r _ (balanced n p) y
  cases k with
  | zero => exact p.at_zero _ _
  | succ k =>
    rw [← show n-i-k=j by omega,← row n P i k,pas]
    apply sum_eq_zero
    intro d hd
    have := mem_range.mp hd
    rw [u _ _ (by omega),mul_zero]

theorem extension (p : Split P) (r : Rigid n) (i j k : ℕ) (h : i+j+k=n+1) :
    P i j k = extend (seed P) i j k :=
  sub_eq_zero.mp (determined p.rest_split r (rest_one P) i j k h)

def fromMatrix (n : ℕ) (Z : Slice) : Triple.Form
  | _,_,0 => 0
  | i,j,k+1 => if i+j+k=n then pas (Z i) k else 0

theorem fromMatrix_row (n : ℕ) (Z : Slice) (i k : ℕ) (t : i+k ≤ n) :
    matrix n (fromMatrix n Z) i k = Z i k := by
  refine pas_inj (m:=k) ?_ _ le_rfl
  intro j hj
  rw [row,fromMatrix,ite_eq_left (by omega)]

theorem Balanced.from_split (e : Balanced n Z) : Split (fromMatrix n Z) := by
  constructor
  · intro i j k
    cases k with
    | zero => simp [fromMatrix]
    | succ k =>
      rw [fromMatrix,fromMatrix]
      split_ifs with u v
      · exact eq_neg_of_add_eq_zero_left (e.sum _ _ _ u)
      all_goals first | omega | simp
  intro a x b
  cases a with
  | zero => simp [lowerSum,fromMatrix]
  | succ a =>
    cases b with
    | zero => simp [lowerSum,fromMatrix]
    | succ b =>
      by_cases h : a+x+b+1=n
      · have u (a b : ℕ) (v : a+x+b+1=n) :
            lowerSum (fun i j => fromMatrix n Z i j (b+1)) (a+1) x = twoRows Z a b := by
          unfold lowerSum twoRows
          rw [pas]
          apply sum_congr rfl
          intro i hi
          have := mem_range.mp hi
          dsimp only
          rw [fromMatrix,ite_eq_left (by omega)]
        rw [u a b h,u b a (by omega),twoRows_flip Z b a]
        simp only [twoRows,pas]
        apply sum_congr rfl
        intro i hi
        congr 1
        apply sum_congr rfl
        intro j hj
        have := mem_range.mp hi
        have := mem_range.mp hj
        rw [e.sym i j (by omega)]
      rw [lower_off,lower_off]
      all_goals first | rfl | (intro i j u; rw [fromMatrix,ite_eq_right (by omega)])

end SplitTable
#print axioms TasakaFour.Column.Curvature.SplitTable.extension
#print axioms TasakaFour.Column.Curvature.SplitTable.Balanced.from_split
end
end TasakaFour.Column.Curvature
