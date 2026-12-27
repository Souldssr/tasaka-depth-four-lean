import FourFischerTilt
import FourFischerBound

/-!
# Norm bounds obtained by summation

All energies use the ordinary factorial pairing, except for the
separately marked tilted norm. The two weak inequalities below suffice
for strict positivity after projection.
-/
namespace TasakaFour.SliceForm
noncomputable section
open Finset

variable {n m k : ℕ} {a : Seq}

theorem norm_ax (a : Seq) (n : ℕ) :
    inner (n+5) (up n 4 a) (up n 4 a) =
      ∑ k ∈ range (n+1), ax k (n-k:ℕ) * energy n a k := by
  rw [inner,up_sum 4 1 (m:=5) rfl a (fun k v => wt (n+5) k*v*v) (by simp)]
  apply sum_congr rfl
  intro k hk
  have := mem_range.mp hk
  unfold energy ax wt
  rw [show n+5-(k+4)=n-k+1 by omega]
  simp only [Nat.factorial_succ,Nat.cast_mul,Nat.cast_add,Nat.cast_ofNat,Nat.cast_one]
  ring

theorem norm_ay (a : Seq) (n : ℕ) :
    inner (n+5) (up n 2 a) (up n 2 a) =
      ∑ k ∈ range (n+1), ay k (n-k:ℕ) * energy n a k := by
  rw [inner,up_sum 2 3 (m:=5) rfl a (fun k v => wt (n+5) k*v*v) (by simp)]
  apply sum_congr rfl
  intro k hk
  have := mem_range.mp hk
  unfold energy ay wt
  rw [show n+5-(k+2)=n-k+3 by omega]
  simp only [Nat.factorial_succ,Nat.cast_mul,Nat.cast_add,Nat.cast_ofNat,Nat.cast_one]
  ring

theorem norm_az (a : Seq) (n : ℕ) :
    inner (n+5) (up n 0 a) (up n 0 a) =
      ∑ k ∈ range (n+1), az (n-k:ℕ) * energy n a k := by
  rw [inner,up_sum 0 5 (m:=5) rfl a (fun k v => wt (n+5) k*v*v) (by simp)]
  apply sum_congr rfl
  intro k hk
  have := mem_range.mp hk
  unfold energy az wt
  simp only [Nat.add_zero,show n+5-k=n-k+5 by omega,Nat.factorial_succ,
    Nat.cast_mul,Nat.cast_add,Nat.cast_ofNat,Nat.cast_one]
  ring

theorem tilt_ax (a : Seq) (n : ℕ) :
    norm (n+5) (up n 4 a) =
      3 * ∑ k ∈ range (n+1), 3^(n-k) * ax k (n-k:ℕ) * energy n a k := by
  unfold norm inner tilt
  rw [up_sum 4 1 (m:=5) rfl a (fun k v => wt (n+5) k*v*(3^(n+5-k)*v)) (by simp),mul_sum]
  apply sum_congr rfl
  intro k hk
  have := mem_range.mp hk
  unfold energy ax wt
  rw [show n+5-(k+4)=n-k+1 by omega,pow_succ]
  simp only [Nat.factorial_succ,Nat.cast_mul,Nat.cast_add,Nat.cast_ofNat,Nat.cast_one]
  ring

theorem Centered.tilt_bound (hc : Centered n a) (hm : 1 ≤ m) (hn : n=2*m+1) :
    2*norm (n+5) (up n 4 a) ≤ 3^(m+3) * inner (n+5) (up n 4 a) (up n 4 a) := by
  rw [tilt_ax,norm_ax]
  unfold Centered at hc
  let c := ax m (m+1)
  have eq := congrArg (fun z => 6*c*z) hc
  rw [mul_zero,mul_sum] at eq
  rw [← add_zero (2*_ : ℚ),← eq,mul_sum,mul_sum,← sum_add_distrib,mul_sum]
  apply sum_le_sum
  intro k hk
  have := mem_range.mp hk
  have ineq := mul_le_mul_of_nonneg_right
    (scalar (k:=k) (l:=n-k) hm (by omega)).1 (energy_nonneg n a k)
  unfold c
  rw [show m+3=m+1+2 by omega,pow_add]
  linear_combination 3 * ineq

theorem Centered.multiple_bound (hc : Centered n a) (hm : 1 ≤ m) (hn : n=2*m+1) :
    6*inner (n+5) (up n 2 a) (up n 2 a) + inner (n+5) (up n 0 a) (up n 0 a) ≤
      20*inner (n+5) (up n 4 a) (up n 4 a) := by
  rw [norm_ax,norm_ay,norm_az]
  unfold Centered at hc
  let c := ax m (m+1)
  have eq := congrArg (fun z => 13*c*z) hc
  rw [mul_zero,mul_sum] at eq
  apply le_of_mul_le_mul_left _ (show (0:ℚ)<3^(m+1) by positivity)
  rw [← add_zero ((3:ℚ)^(m+1)*_),← eq,mul_sum,← sum_add_distrib,mul_sum,← sum_add_distrib,
    mul_sum,mul_sum]
  apply sum_le_sum
  intro k hk
  have := mem_range.mp hk
  have ineq := mul_le_mul_of_nonneg_right
    (scalar (k:=k) (l:=n-k) hm (by omega)).2 (energy_nonneg n a k)
  unfold c
  linear_combination ineq

#print axioms TasakaFour.SliceForm.Centered.tilt_bound
#print axioms TasakaFour.SliceForm.Centered.multiple_bound

end
end TasakaFour.SliceForm
