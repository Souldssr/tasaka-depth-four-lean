import FourSeriesRow

/-!
# A two-index system of restricted periods

Each diagonal is a restricted even period polynomial. On each
row, a triangular average is invariant under reflection in the
remaining degree. If this system is zero, every triangular Jacobi
solution is determined by its initial row.
-/
namespace TasakaFour.Column.Series
noncomputable section
open Finset BrownThree Moments
open TasakaFour.SliceForm (Binary Hom Parity ZeroTrace slide)
variable {s n r k : ℕ} {p : Binary}
open FaceConditions Recovery Curvature
variable {F : Triple.Form} {w : Slice}

structure Table (n : ℕ) (w : Slice) : Prop where
  skew : ∀ i j, w i j = -w j i
  axis : ∀ i, i ≤ n → w 0 i = 0
  period : ∀ r ≤ n, ZeroTrace (diagonal w r)
  reflect : ∀ i j k, i+j+k=n → row w i j = row w i k

def array (s : ℕ) (F : Triple.Form) := source (sample F s)

theorem array_eq (h : TriJac s F) (r : ℕ) (hr : r ≤ s+1) :
    diagonal (array s F) r = periods (extra F s) r := by
  apply weight_unique (extra F s) (diagonal (array s F)) _ r hr
  intro l _ x y
  rw [← diag_sample h,← diag_twice,array,twice_source]

theorem array_period (h : TriJac s F) (r : ℕ) (hr : r ≤ s+1) :
    ZeroTrace (diagonal (array s F) r) := by
  rw [array_eq h _ hr]
  exact ((extra_chain h).extract r hr).2.2.1

theorem array_axis (z : ∀ i j, F 0 i j = 0) (r : ℕ) (hr : r ≤ s+1) :
    array s F 0 r = 0 := by
  have u (j : ℕ) : second (array s F) 0 j = 0 := by
    have e := congrFun (congrFun (twice_source (sample F s)) 0) j
    change smooth (second (array s F)) 0 j = sample F s 0 j at e
    simp [smooth_step,sample,z] at e
    exact e
  induction r using Nat.strong_induction_on with
  | h r ih =>
    have e := u r
    change smooth (transpose (array s F)) r 0 = 0 at e
    rw [smooth_step] at e
    have t : (∑ b ∈ range r, transpose (array s F) (r-(b+1)) 0 / scale (b+1)) = 0 := by
      apply sum_eq_zero
      intro b hb
      have := mem_range.mp hb
      rw [transpose,ih _ (by omega) (by omega),zero_div]
    rw [t,add_zero,transpose] at e
    linarith

theorem interior_table (h : TriJac s F) : Table (s+1) (array s (interior F)) := by
  have u := interior_tri h
  exact ⟨source_skew (sample_skew u),array_axis (fun i j => (interior_axes h i j).1),
    array_period u,row_symm u⟩

def TableTest (n : ℕ) : Prop :=
  ∀ w : Slice, Table n w → ∀ i j, i+j ≤ n → w i j = 0

theorem array_zero (h : TriJac s F) (z : ∀ i j, i+j≤s → array s F i j = 0)
    (i j k : ℕ) : F i j k = 0 := by
  by_cases a : i+j+k=s
  · have e : twice (array s F) i j = 0 := by
      rw [twice,smooth]
      apply sum_eq_zero
      intro b hb
      have := mem_range.mp hb
      rw [second_eq]
      have t : (∑ c ∈ range (j+1), array s F (i-b) (j-c) / scale c) = 0 := by
        apply sum_eq_zero
        intro c _
        rw [z _ _ (by omega),zero_div]
      rw [t,zero_div]
    rw [array,twice_source,sample,ite_eq_left (by omega : i+j≤s),show s-(i+j)=k by omega] at e
    exact (div_eq_zero_iff.mp e).resolve_right (mul_ne_zero (scale_ne _) (scale_ne _))
  exact not_not.mp fun v => a (h.wt _ _ _ v)

theorem gradient_of_table (h : TriJac s F) (v : TableTest (s+1)) (i j k : ℕ) :
    F i j k = F 0 j (i+k) - F 0 i (j+k) := by
  apply sub_eq_zero.mp
  exact array_zero (interior_tri h) (fun a b l => v _ (interior_table h) a b (by omega)) i j k

#print axioms TasakaFour.Column.Series.interior_table
#print axioms TasakaFour.Column.Series.gradient_of_table
end
end TasakaFour.Column.Series
