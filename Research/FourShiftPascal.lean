import FourStageWeight

/-! # The strict lower Pascal operator with its row shifted by one -/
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

def pas (g : ℕ → ℚ) (a : ℕ) :=
  ∑ i ∈ range (a+1), bin (a+1) i * g i

def undoPas (g : ℕ → ℚ) : ℕ → ℚ
  | 0 => g 0 / bin 1 0
  | a+1 => (g (a+1) - ∑ i ∈ range (a+1),
      bin (a+2) (a-i) * undoPas g (a-i)) / bin (a+2) (a+1)
termination_by a => a
decreasing_by omega

theorem pas_undo (g : ℕ → ℚ) (a : ℕ) : pas (undoPas g) a = g a := by
  cases a with
  | zero =>
    rw [pas,sum_range_one,undoPas,mul_div_cancel₀ _ (adjacent_ne 0)]
  | succ a =>
    rw [pas,sum_range_succ]
    conv_lhs => rhs; rhs; rw [undoPas]
    rw [← sum_range_reflect (fun i => bin (a+2) i * undoPas g i) (a+1)]
    rw [mul_div_cancel₀ _ (adjacent_ne (a+1)),Nat.add_sub_cancel]
    ring

theorem pas_inj (e : ∀ a ≤ m, pas g a = pas v a) (i : ℕ) (hi : i ≤ m) : g i = v i := by
  induction i using Nat.strong_induction_on with
  | h i ih =>
    have y := e i hi
    rw [pas,pas,sum_range_succ,sum_range_succ] at y
    have w : (∑ j ∈ range i, bin (i+1) j * g j) =
        ∑ j ∈ range i, bin (i+1) j * v j := by
      apply sum_congr rfl
      intro j hj
      rw [ih j (mem_range.mp hj) (le_trans (mem_range.mp hj).le hi)]
    rw [w,add_right_inj] at y
    exact mul_left_cancel₀ (adjacent_ne i) y

theorem pas_zero (e : ∀ a ≤ m, pas g a = 0) (i : ℕ) (hi : i ≤ m) : g i = 0 :=
  pas_inj (v:=fun _ => 0) (fun a ha => by rw [e a ha]; simp [pas]) i hi

def twoRows (Z : Slice) (a b : ℕ) := pas (fun i => pas (Z i) b) a

theorem twoRows_flip (Z : Slice) (a b : ℕ) :
    twoRows Z a b = twoRows (fun i j => Z j i) b a := by
  simp only [twoRows,pas,mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  ring

theorem twoRows_sym (e : ∀ a b, a+b ≤ n → twoRows Z a b = twoRows Z b a)
    (i j : ℕ) (h : i+j ≤ n) : Z i j = Z j i := by
  apply pas_inj (m:=n-i) (v:=fun k => Z k i) _ _ (by omega)
  intro b hb
  apply pas_inj (m:=n-b) (g:=fun r => pas (Z r) b)
    (v:=fun r => pas (fun k => Z k r) b) _ _ (by omega)
  intro a ha
  exact (e a b (by omega)).trans (twoRows_flip Z b a)

end SplitTable
#print axioms TasakaFour.Column.Curvature.SplitTable.pas_undo
#print axioms TasakaFour.Column.Curvature.SplitTable.twoRows_sym
end
end TasakaFour.Column.Curvature
