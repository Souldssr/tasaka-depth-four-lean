import FourJetAxes

/-! # The positive powers in an even difference -/
namespace TasakaFour.Column.Jet
noncomputable section
open Finset Curvature FaceConditions
variable {s n m r : ℕ} {f g : Slice} {a b c d : ℚ}

theorem ray_axis (f : Slice) (n i j : ℕ) : ray 1 0 f n i j = f (i+n) j := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih =>
    rw [ray,dir,ih,one_mul,zero_mul,add_zero,show i+1+n=i+(n+1) by omega]

theorem diff_zero (f : Slice) : evenDiff f 0 = 0 := by
  funext i j
  simp [evenDiff,wave,ray]

theorem diff_succ (f : Slice) (k i j : ℕ) :
    evenDiff f (k+1) i j = 2 * ∑ r ∈ range (k+1), ((2*(k+1)).choose (2*r) : ℚ) *
      f (i+2*r) (j+(2*(k+1)-2*r)) := by
  let u (r : ℕ) := ((2*(k+1)).choose r : ℚ) * f (i+r) (j+(2*(k+1)-r))
  have eq (a : ℚ) : ray 1 a f (2*(k+1)) i j =
      ∑ r ∈ range (2*(k+1)+1), a^(2*(k+1)-r)*u r := by
    rw [ray_formula]
    apply sum_congr rfl
    intro r _
    rw [one_pow]
    unfold u
    ring
  have d : ray 1 1 f (2*(k+1)) i j + ray 1 (-1) f (2*(k+1)) i j =
      2 * ∑ r ∈ range (k+1+1), u (2*r) := by
    rw [eq,eq,← sum_add_distrib,sum_pairs]
    have z : (∑ t ∈ range (k+1),
        ((1:ℚ)^(2*(k+1)-(2*t+1))*u (2*t+1)+(-1)^(2*(k+1)-(2*t+1))*u (2*t+1))) = 0 := by
      apply sum_eq_zero
      intro r hr
      have := mem_range.mp hr
      rw [one_pow,show 2*(k+1)-(2*r+1)=2*(k-r)+1 by omega,pow_succ,pow_mul,neg_sq]
      simp
    rw [z,add_zero,mul_sum]
    apply sum_congr rfl
    intro r _
    rw [one_pow,show 2*(k+1)-2*r=2*(k+1-r) by omega,pow_mul,neg_sq,one_pow,one_pow]
    ring
  have last : u (2*(k+1)) = f (i+2*(k+1)) j := by simp [u]
  simp only [evenDiff,wave,Pi.sub_apply,Pi.add_apply,ray_axis]
  rw [d,sum_range_succ,last]
  change _ = 2 * ∑ r ∈ range (k+1), u (2*r)
  ring

theorem diff_even (e : Even f) (n : ℕ) : Even (evenDiff f n) := by
  intro i j h
  cases n with
  | zero => rw [diff_zero]; rfl
  | succ n =>
    rw [diff_succ]
    refine mul_eq_zero_of_right _ ?_
    apply sum_eq_zero
    intro r hr
    have := mem_range.mp hr
    rw [e _ _ (by omega),mul_zero]

#print axioms TasakaFour.Column.Jet.diff_succ
#print axioms TasakaFour.Column.Jet.diff_even
end
end TasakaFour.Column.Jet
