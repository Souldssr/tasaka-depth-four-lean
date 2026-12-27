import FourWindow

/-! # Dimension of the remaining space of columns -/
namespace TasakaFour.Column
noncomputable section
open LinearMap Module
variable {n : ℕ}

theorem last_le (n : ℕ) : lastSize n ≤ n := by unfold lastSize; omega

def restricted (n : ℕ) :=
  (tests (prefix_le n) (last_le n)).domRestrict (ker (Z n).mulVecLin)

def cost (n : ℕ) := 2*countOOS (prefixSize n) + (lastSize n+3).choose 3

def available (n : ℕ) := countOOS n - cost n

theorem record_rank (n : ℕ) :
    finrank ℚ (range (restricted n)) ≤ cost n := by
  exact (Submodule.finrank_le (range (restricted n))).trans_eq
    (dim_target (prefixSize n) (lastSize n))

/-- Exact accounting, even if some recorded tests are dependent. -/
theorem residual_iff (n : ℕ) :
    TasakaSpec.IsomorphismAt (2*n+12) ↔
    finrank ℚ (range (restricted n)) + finrank ℚ (ker (restricted n)) = countOOS n := by
  have t := finrank_range_add_finrank_ker (Z n).mulVecLin
  rw [finrank_pi,card_Quad] at t
  rw [isomorphism_iff_rank,Matrix.rank,← t,Nat.add_right_inj,finrank_range_add_finrank_ker]
  exact eq_comm

theorem residual_budget (n : ℕ) :
    countOOS n ≤ finrank ℚ (range (restricted n)) + finrank ℚ (ker (restricted n)) := by
  have top := upper_bound n
  rw [Matrix.rank] at top
  have t := finrank_range_add_finrank_ker (Z n).mulVecLin
  rw [finrank_pi,card_Quad] at t
  rw [finrank_range_add_finrank_ker]
  exact Nat.le_of_add_le_add_left (top.trans_eq t.symm)

theorem residual_lower (n : ℕ) :
    available n ≤ finrank ℚ (ker (restricted n)) := by
  have a := residual_budget n
  have b := record_rank n
  unfold available
  omega

theorem residual_sufficient (hn : 24 ≤ n)
    (h : finrank ℚ (ker (restricted n)) ≤ available n) :
    TasakaSpec.IsomorphismAt (2*n+12) := by
  have b := record_rank n
  have c : cost n ≤ countOOS n := fits hn
  apply (residual_iff n).mpr
  apply le_antisymm _ (residual_budget n)
  exact (Nat.add_le_add b h).trans_eq (Nat.add_sub_of_le c)

/-- A last-maximum test may use all the remaining coordinates.
In particular it need not annihilate the entire expected right kernel. -/
theorem window_sufficient (hn : 24 ≤ n) {ι : Type} [Fintype ι]
    (f : Rows n →ₗ[ℚ] (ι → ℚ)) (hf : Fintype.card ι ≤ available n)
    (h : ∀ (q : Rows n) (A B C D : ℕ), Window q A B C D → f q = 0 →
      ∀ v : Quad n, v.d = D → q v = 0) : TasakaSpec.IsomorphismAt (2*n+12) := by
  let t := (f.comp (ker (Z n).mulVecLin).subtype).domRestrict (ker (restricted n))
  have inj : Function.Injective t := by
    intro x y hxy
    apply sub_eq_zero.mp
    let q := x-y
    have hq : t q = 0 := by
      change f x.val.val = f y.val.val at hxy
      change f (x.val.val-y.val.val) = 0
      exact (map_sub f _ _).trans (sub_eq_zero.mpr hxy)
    apply Subtype.ext
    apply Subtype.ext
    change q.val.val = 0
    by_contra ne
    obtain ⟨A,B,C,D,p⟩ := window_of_tests hn ne
      (vanishes_iff.mpr (mem_ker.mp q.val.property)) (mem_ker.mp q.property)
    obtain ⟨v,hv,e⟩ := p.last
    exact hv (h _ _ _ _ _ p hq v e)
  apply residual_sufficient hn
  have b := finrank_le_finrank_of_injective inj
  rw [finrank_pi] at b
  exact b.trans hf

#print axioms TasakaFour.Column.residual_iff
#print axioms TasakaFour.Column.residual_lower
#print axioms TasakaFour.Column.window_sufficient
end
end TasakaFour.Column
