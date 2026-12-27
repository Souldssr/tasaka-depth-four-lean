import FourColumn

/-! # A sufficient column test with two support bounds -/
namespace TasakaFour.Column
noncomputable section
open Finset LinearMap Module
variable {n : ℕ} {q : Rows n}

private theorem block_zero (hx : q ∈ range (X n).vecMulLinear) (u : Quad n)
    (h : ∀ t, t.b = u.b → ∑ v, X n t v * q v = 0) : q u = 0 := by
  obtain ⟨p,hp⟩ := hx
  let s := univ.filter fun v : Quad n => v.b = u.b
  have e : ∑ v ∈ s, q v * q v = 0 := by
    calc
      _ = ∑ v ∈ s, (∑ t, p t * X n t v) * q v := by
        apply sum_congr rfl
        intro v _
        exact congrArg (· * q v) (congrFun hp.symm v)
      _ = ∑ t, p t * ∑ v ∈ s, X n t v * q v := by
        simp only [sum_mul,mul_sum,mul_assoc]
        rw [sum_comm]
      _ = 0 := by
        apply sum_eq_zero
        intro t _
        by_cases ht : t.b = u.b
        · have es : ∑ v ∈ s, X n t v * q v = 0 := by
            refine Eq.trans (sum_subset (subset_univ s) ?_) (h t ht)
            intro v _ hv
            have hb : v.b ≠ t.b := fun he => hv (mem_filter.mpr ⟨mem_univ _,he.trans ht⟩)
            have ne : t ≠ v := fun he => hb (congrArg Quad.b he.symm)
            simp [X,hb,ne]
          simp [es]
        · have es : ∑ v ∈ s, X n t v * q v = 0 := by
            apply sum_eq_zero
            intro v hv
            have hb : v.b ≠ t.b := fun he => ht (he.symm.trans (mem_filter.mp hv).2)
            have ne : t ≠ v := fun he => hb (congrArg Quad.b he.symm)
            simp [X,hb,ne]
          simp [es]
  have z := (sum_eq_zero_iff_of_nonneg (fun v (_ : v ∈ s) => mul_self_nonneg (q v))).mp e u
    (mem_filter.mpr ⟨mem_univ _,rfl⟩)
  exact (mul_eq_zero.mp z).elim id id

/-- In the row space of X, a bound on the final index of a right null vector
is also a bound on the second index. -/
theorem bound_b (hz : Vanishes (Z n) q) (hx : q ∈ range (X n).vecMulLinear)
    (m : ℕ) (hd : ∀ v, q v ≠ 0 → v.d ≤ m) : ∀ v, q v ≠ 0 → v.b ≤ m := by
  classical
  intro v hv
  let s := univ.filter fun w => q w ≠ 0
  have vh : v ∈ s := mem_filter.mpr ⟨mem_univ _,hv⟩
  obtain ⟨u,hu,hm⟩ := exists_max_image s Quad.b ⟨v,vh⟩
  by_contra! h
  apply (mem_filter.mp hu).2
  apply block_zero hx u
  intro t ht
  apply at_second hz t
  intro w hw
  rw [ht]
  exact ⟨hm w (mem_filter.mpr ⟨mem_univ _,hw⟩),lt_of_le_of_lt (bound_c hz m hd w hw)
    (lt_of_lt_of_le h (hm v vh))⟩

theorem sufficient (h : ∀ q : Rows n, Vanishes (Z n) q → q ∈ range (X n).vecMulLinear → q = 0) :
    TasakaSpec.IsomorphismAt (2*n+12) := by
  let A := range (X n).vecMulLinear
  let f := (Z n).mulVecLin.comp A.subtype
  have inj : Function.Injective f := by
    apply ker_eq_bot.mp
    rw [Submodule.eq_bot_iff]
    intro q hq
    exact Subtype.ext (h q.val (vanishes_iff.mpr (mem_ker.mp hq)) q.property)
  have hr : finrank ℚ A ≤ (Z n).rank := by
    rw [← finrank_range_of_inj inj,Matrix.rank]
    exact Submodule.finrank_mono (range_comp_le_range _ _)
  have hd : finrank ℚ A + countOOS n = (n+3).choose 3 := by
    rw [← dim_W₄,(halfEquiv n).finrank_eq]
    unfold A
    rw [finrank_range_add_finrank_ker,finrank_pi,card_Quad]
  apply (isomorphism_iff_rank n).mpr
  exact le_antisymm (upper_bound n) (hd ▸ Nat.add_le_add_right hr _)

def LastTest (n : ℕ) : Prop :=
  ∀ (q : Rows n), Vanishes (Z n) q → q ∈ range (X n).vecMulLinear →
  ∀ (u : Quad n), (∀ v, q v ≠ 0 → v.b ≤ u.d ∧ v.c ≤ u.d ∧ v.d ≤ u.d) → q u = 0

theorem last_sufficient (h : LastTest n) : TasakaSpec.IsomorphismAt (2*n+12) := by
  classical
  apply sufficient
  intro q hz hx
  funext v
  by_contra hv
  let s := univ.filter fun w => q w ≠ 0
  have vh : v ∈ s := mem_filter.mpr ⟨mem_univ _,hv⟩
  obtain ⟨u,hu,hm⟩ := exists_max_image s Quad.d ⟨v,vh⟩
  have hd (w) (hw : q w ≠ 0) := hm w (mem_filter.mpr ⟨mem_univ _,hw⟩)
  exact (mem_filter.mp hu).2 (h q hz hx u fun w hw =>
    ⟨bound_b hz hx _ hd w hw,bound_c hz _ hd w hw,hd w hw⟩)

#print axioms TasakaFour.Column.bound_b
#print axioms TasakaFour.Column.last_sufficient
end
end TasakaFour.Column
