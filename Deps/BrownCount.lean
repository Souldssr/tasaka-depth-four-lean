import BrownDimension

/- Elementary counts. A(n) counts a ≤ b, B(n) counts a ≤ b ≤ c
   among triples summing to n. L(n) counts the evaluations used in depth two. -/
namespace BrownThree
noncomputable section
open Finset

def countFront (n : ℕ) := ∑ i ∈ range (n+1), (i/2+1)
def countSym (n : ℕ) := ∑ i ∈ range (n/3+1), ((n-3*i)/2+1)
def countTests (n : ℕ) := ∑ i ∈ range (n+1), ((i+2)/3)

theorem countOS_shift (n : ℕ) : countOS (n+3) = countSym n := by
  unfold countOS countSym
  rw [sum_comm]
  let g (c : ℕ) := ∑ b ∈ range (n+3+1), if 2*b+3*c+3 ≤ n+3 then 1 else 0
  change (∑ c ∈ range (n+3+1), g c) = _
  calc
    _ = ∑ c ∈ range (n/3+1), g c := by
      symm
      apply sum_subset (range_mono (by omega))
      intro c _ hc
      rw [mem_range] at hc
      apply sum_eq_zero
      intro b _
      exact ite_eq_right (by omega)
    _ = _ := by
      apply sum_congr rfl
      intro c hc
      rw [mem_range] at hc
      unfold g
      rw [← sum_filter]
      have s : (range (n+3+1)).filter (fun b => 2*b+3*c+3 ≤ n+3) = range ((n-3*c)/2+1) := by
        ext b
        simp only [mem_filter,mem_range]
        omega
      rw [s]
      simp

theorem countSym_shift (n : ℕ) : countSym (n+3) = countSym n + ((n+3)/2+1) := by
  unfold countSym
  rw [show (n+3)/3+1=n/3+1+1 by omega,sum_range_succ']
  simp only [mul_zero,tsub_zero,show ∀ i : ℕ, n+3-3*(i+1) = n-3*i by intro i; omega]

theorem countSym_OS (n : ℕ) : countSym n = countOS n + (n/2+1) := by
  match n with
  | 0 | 1 | 2 => decide
  | n+3 => rw [countOS_shift,countSym_shift]

theorem countFront_shift (n : ℕ) :
    countFront (n+3) = countFront n + (n/2+1) + 2*((n+3)/2+1) := by
  unfold countFront
  rw [sum_range_succ,sum_range_succ _ (n+2),sum_range_succ _ (n+1)]
  omega

theorem countTests_shift (n : ℕ) : countTests (n+3) = countTests n + (n+3) := by
  unfold countTests
  rw [sum_range_succ,sum_range_succ _ (n+2),sum_range_succ _ (n+1)]
  omega

theorem count_relation (n : ℕ) :
    (n+2).choose 2 = countFront n + countTests n + countOS n := by
  match n with
  | 0 | 1 | 2 => decide
  | n+3 =>
    have a (i : ℕ) : (i+1).choose 2 = i + i.choose 2 := by
      rw [Nat.choose_succ_succ,Nat.choose_one_right]
    rw [countFront_shift,countTests_shift,countOS_shift,countSym_OS,
      a (n+4),a (n+3),a (n+2),count_relation n]
    omega

theorem count_depth_three (n : ℕ) :
    countFront n + 2*countSym (n+3) = countFront (n+3) + countOS n + countSym n := by
  rw [countFront_shift,countSym_shift,countSym_OS]
  omega

end
end BrownThree
