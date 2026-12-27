import FourFaceLow

/-! # A binary equation on the first active slice, independent of the peak -/
namespace TasakaFour.Column.FaceConditions
noncomputable section
open Finset
variable {n A l : ℕ} {q : Tensor}

/-- The adjacent-binomial coefficient at a positive index. -/
def factor : ℕ → ℚ
  | 0 => 1
  | i+1 => bin (i+1) i

theorem factor_ne (i : ℕ) : factor i ≠ 0 := by
  cases i
  · exact one_ne_zero
  · exact adjacent_ne _

def combine (w u : Slice) : Slice := fun i j =>
  w i (j+1) + u i (j+1) - u i (j+1) / factor i + u (i+1) j / factor (i+1)

/-- U is symmetric and supported on two positive indices. W is a
binary null vector. Their combination has prescribed binomial moments. -/
structure System (s : ℕ) (w u : Slice) : Prop where
  supp : ∀ i j, w i j ≠ 0 ∨ u i j ≠ 0 → i+j=s
  sym : ∀ i j, u i j = u j i
  low : ∀ j, u 0 j = 0
  two_zero : ∀ i j, two w i j = 0
  moments : ∀ i j, jump i j (combine w u) = -u i (j+1) / factor (j+1)

variable (p : FaceConditions n A q)
include p

theorem part_shift (a b c : ℕ) : part q A a (b+1) c =
    bin (b+1) b * (part q A b (a+1) c / bin (a+1) a) := by
  rw [← mul_div_assoc,← p.scale_swap,mul_div_cancel_left₀ _ (adjacent_ne _)]

theorem first_skew (h : Low q A l) (j k : ℕ) :
    q l j k (A+1) - q j l k (A+1) = part q A l j k / factor j := by
  cases j with
  | zero =>
    rw [p.part_zero h l 0 k (by omega),zero_div,sub_eq_zero]
    cases l with
    | zero => rfl
    | succ l => exact (p.low_first h 0 (l+1) k (by omega)).symm
  | succ j =>
    have e := p.part_shift j l k
    rw [part,p.back,jump,sum_range_succ] at e
    have z : ∑ i ∈ range l, bin (l+1) i *
        (q (l+1+j-i) i k (A+1) - q i (l+1+j-i) k (A+1)) = 0 := by
      apply sum_eq_zero
      intro i hi
      rw [p.low_first h i _ _ (mem_range.mp hi),sub_self,mul_zero]
    rw [z,zero_add,show l+1+j-l=j+1 by omega] at e
    rw [factor]
    apply mul_left_cancel₀ (adjacent_ne l)
    linear_combination e

theorem rest_entry (h : Low q A l) (j k : ℕ) :
    rest q A j l k = rest q A l j k + part q A l j k - part q A l j k / factor j := by
  rw [rest,rest,p.part_zero h j l k le_rfl]
  linear_combination -(p.first_skew h j k)

theorem next_panel (h : Low q A l) (j k : ℕ) :
    q j k (l+1) (A+1) = bin (l+1) l * combine (rest q A l) (part q A l) j k := by
  have lo (a b : ℕ) (lt : a < l) : rest q A j a b = 0 := by
    rw [p.low_rest h a j b lt,p.vanish_rest h a j b lt]
  have e := two_lead (p.rest_kernel j) lo k
  rw [p.rest_entry h j _,rest,p.part_sym j k,p.part_shift j l k] at e
  rw [combine,factor]
  linear_combination e

theorem binary_moments (h : Low q A l) (i j : ℕ) :
    jump i j (combine (rest q A l) (part q A l)) =
    -part q A l i (j+1) / factor (j+1) := by
  have e : part q A j (l+1) i = -jump i j (fun x y => q x y (l+1) (A+1)) := by
    rw [p.part_sym,part,p.back]
  rw [p.part_shift,p.part_sym l (j+1)] at e
  have eq : jump i j (fun x y => q x y (l+1) (A+1)) =
      bin (l+1) l * jump i j (combine (rest q A l) (part q A l)) := by
    simp only [jump,p.next_panel h,mul_sum]
    apply sum_congr rfl
    intro _ _
    ring
  rw [eq] at e
  rw [factor,neg_div]
  apply mul_left_cancel₀ (adjacent_ne l)
  linear_combination e

theorem of_low (h : Low q A l) (s : ℕ) (hs : A+1+l+s=n) :
    System s (rest q A l) (part q A l) := by
  refine ⟨?_,p.part_sym l,fun j => p.part_zero h l 0 j (by omega),
    p.rest_kernel l,p.binary_moments h⟩
  intro i j ne
  by_contra t
  have u : q l (A+1) i j = 0 := by
    by_contra nu
    have := (p.box _ _ _ _ nu).1
    omega
  have v : q l i j (A+1) = 0 := by
    by_contra nv
    have := (p.box _ _ _ _ nv).1
    omega
  simp [rest,part,u,v] at ne

end
#print axioms TasakaFour.Column.FaceConditions.first_skew
#print axioms TasakaFour.Column.FaceConditions.next_panel
#print axioms TasakaFour.Column.FaceConditions.of_low
end TasakaFour.Column.FaceConditions
