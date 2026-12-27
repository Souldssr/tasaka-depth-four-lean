import FourTopPolys

/-!
# Endpoint test for the top system

A nonzero skew panel has a nonzero coefficient at the extreme index.
The argument through the inner product starts in degree eight. The
remaining degrees use the two triangular rows at the ends.
-/
namespace TasakaFour.Column.FaceConditions
noncomputable section
open Finset Moments
open TasakaFour.SliceForm (Hom Parity ZeroTrace slide BinaryLaw)
variable {s r i j : ℕ} {w f : Slice}


theorem form_axis (e : ∀ i j, f i j = -f j i) (hz : f 0 r = 0) :
    Period.form r (halves f) 0 1 = 0 := by
  apply sum_eq_zero
  intro i hi
  have := mem_range.mp hi
  by_cases t : i=r
  · subst i
    rw [reflectPair,Nat.sub_self,halves_eq e,hz,zero_div,zero_mul]
  · rw [zero_pow (by omega : 2*(r-i) ≠ 0),zero_mul,mul_zero]

open Polynomial in
theorem form_coeff_zero (e : ∀ i j, f i j = -f j i)
    (h : ∀ x y, Period.form r (halves f) x y = 0) (ij : i+j=r) : f i j = 0 := by
  have p : (∑ k ∈ range (r+1), C (reflectPair (halves f) (r-k) k) * Polynomial.X^(2*k) : ℚ[X]) = 0 := by
    apply Polynomial.funext
    intro y
    simpa only [eval_finsetSum,eval_mul,eval_C,eval_pow,eval_X,eval_zero,Period.form,one_pow,
      one_mul] using h 1 y
  have c := congrArg (fun q : ℚ[X] => q.coeff (2*j)) p
  have eq (a b : ℕ) : 2*a=2*b ↔ a=b := by omega
  simp only [finsetSum_coeff,coeff_C_mul_X_pow,eq,sum_ite_eq,mem_range,
    ite_eq_left (show j<r+1 by omega),coeff_zero,show r-j=i by omega,reflectPair,halves_eq e] at c
  exact (div_eq_zero_iff.mp c).resolve_right (mul_ne_zero (scale_ne _) (scale_ne _))

namespace TopSystem
variable (p : TopSystem (r+1) w f)
include p

theorem small_zero (hr : r ≤ 3) (z : f 0 r=0) (ij : i+j=r) : f i j=0 := by
  have z' (a b : ℕ) (t : a=1 ∧ b=2 ∨ a=2 ∧ b=1) (hr : r=3) : f a b=0 := by
    subst r
    have u := p.sym 0 2
    norm_num [lowerSum,sum_range_succ,bin,Nat.choose,z] at u
    rcases t with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> linarith only [u,p.skew 1 2]
  by_cases t : i=0
  · rwa [t,show j=r by omega]
  by_cases u : j=0
  · rw [p.skew,u,show i=r by omega,z,neg_zero]
  by_cases v : i=j
  · subst j; linarith [p.skew i i]
  exact z' i j (by omega) (by omega)

theorem endpoint (ne : ∃ i j, f i j ≠ 0) : f 0 r ≠ 0 := by
  obtain ⟨i,j,ne⟩ := ne
  intro z
  have ij := Nat.succ.inj (p.fs i j ne)
  apply ne
  by_cases hr : 4 ≤ r
  · exact form_coeff_zero p.skew (p.vanish_form hr (form_axis p.skew z)) ij
  · exact p.small_zero (by omega) z ij

#print axioms TasakaFour.Column.FaceConditions.TopSystem.endpoint

end TopSystem

end
end TasakaFour.Column.FaceConditions
