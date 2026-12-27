import FourShiftPascal

/-! # A symmetric array for a split three-letter form -/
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

def matrix (n : ℕ) (P : Triple.Form) : Slice :=
  fun i => undoPas (fun b => P i (n-i-b) (b+1))

theorem row (n : ℕ) (P : Triple.Form) (i b : ℕ) :
    pas (matrix n P i) b = P i (n-i-b) (b+1) := pas_undo _ b

theorem row_sym (p : Split P) (a b : ℕ) (hab : a+b ≤ n) :
    twoRows (matrix n P) a b = twoRows (matrix n P) b a := by
  have eq (a b x : ℕ) (v : n=a+b+x+1) :
      twoRows (matrix n P) a b = lowerSum (fun i j => P i j (b+1)) (a+1) x := by
    unfold twoRows pas lowerSum
    apply sum_congr rfl
    intro i hi
    have := mem_range.mp hi
    rw [show a+1+x-i = n-i-b by omega]
    exact congrArg (fun u => bin (a+1) i * u) (row n P i b)
  rcases hab.eq_or_lt with u|u
  · have z (a b : ℕ) (v : a+b=n) : twoRows (matrix n P) a b = 0 := by
      have h (i : ℕ) (hi : i ≤ a) : pas (matrix n P i) b = P i (a-i) (b+1) := by
        rw [row,show n-i-b=a-i by omega]
      apply neg_eq_self.mp
      conv_rhs => unfold twoRows pas; rw [← sum_range_reflect _ (a+1)]
      unfold twoRows pas
      rw [← sum_neg_distrib]
      apply sum_congr rfl
      intro i hi
      have := mem_range.mp hi
      rw [show a+1-1-i=a-i by omega,← bin_rev (a+1) i (by omega)]
      rw [show a+1-1-i=a-i by omega]
      have t := h i (by omega)
      have r := h (a-i) (by omega)
      unfold pas at t r
      dsimp only
      rw [t,r,show a-(a-i)=i by omega,p.skew]
      ring
    rw [z _ _ u,z _ _ (by omega)]
  rw [eq _ _ (n-a-b-1) (by omega),eq b a (n-a-b-1) (by omega),p.commute]

theorem symmetric (p : Split P) (i j : ℕ) (h : i+j ≤ n) :
    matrix n P i j = matrix n P j i :=
  twoRows_sym (row_sym p) i j h

theorem balance (p : Split P) (i j b : ℕ) (h : i+j+b=n) :
    pas (matrix n P i) b + pas (matrix n P j) b = 0 := by
  rw [row,row,show n-i-b=j by omega,show n-j-b=i by omega,p.skew,neg_add_cancel]

end SplitTable
#print axioms TasakaFour.Column.Curvature.SplitTable.symmetric
#print axioms TasakaFour.Column.Curvature.SplitTable.balance
end
end TasakaFour.Column.Curvature
