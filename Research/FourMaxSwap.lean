import FourEndLayer

/-! # The last maximum after testing the two endpoints -/
namespace TasakaFour.Column
noncomputable section
open LinearMap Module
variable {n A B C D : ℕ} {q : Rows n}

def Differs (q : Rows n) (a b c d : ℕ) : Prop :=
  values q a b c d ≠ values q a b d c

/-- The second and first faces are only needed in the tied case. -/
def MaxSwap (q : Rows n) (A B C D : ℕ) : Prop :=
    (∃ i j k, Differs q i j k D) ∨
    (C=D ∧ B=D ∧ A+1=D ∧ ((∃ i j k, Differs q A i j k) ∨ (∃ i j k, Differs q i D j k)))

theorem LastLayer.max_swap (p : LastLayer q A B C D)
    (h : ¬ ThreeFaces (values q) A D) : MaxSwap q A B C D := by
  unfold MaxSwap Differs
  by_cases d : ∀ i j k, values q i j k D = values q i j D k
  · obtain ⟨a,b,c⟩ := p.side d
    refine Or.inr ⟨a,b,c,?_⟩
    by_contra! t
    exact h ⟨t.1,t.2,d⟩
  push Not at d
  exact Or.inl d

theorem end_failure (hn : 48 ≤ n) (fail : ¬ TasakaSpec.IsomorphismAt (2*n+12)) :
    ∃ (q : Rows n) (A B C D : ℕ), LastLayer q A B C D ∧
      endRead n (high n q) = 0 ∧ MaxSwap q A B C D := by
  have lt : endNeed n < endNullity n := lt_of_not_ge (fail ∘ (end_iff hn).mpr)
  have : Nontrivial (ker (endLayer n)) := Module.finrank_pos_iff.mp
    (show 0 < finrank ℚ (ker (endLayer n)) from (Nat.zero_le _).trans_lt lt)
  obtain ⟨v,hv⟩ := exists_ne (0 : ker (endLayer n))
  obtain ⟨w,a,b,c,d,p,_,z,h⟩ := end_lift hn v hv
  exact ⟨w,a,b,c,d,p,z,p.max_swap h⟩

/-- The remaining test has to detect a last-pair transposition
on one of the indicated faces. Its dimension is the exact balance
after subtracting the rank of the added coordinate test. -/
theorem max_swap_test (hn : 48 ≤ n) {ι : Type} [Fintype ι]
    (f : Rows (prefixPart n) →ₗ[ℚ] (ι → ℚ)) (hf : Fintype.card ι ≤ endNeed n)
    (h : ∀ (q : Rows n) (A B C D : ℕ), LastLayer q A B C D →
      endRead n (high n q) = 0 → MaxSwap q A B C D → f (high n q) ≠ 0) :
    TasakaSpec.IsomorphismAt (2*n+12) := by
  let t := (f.domRestrict (range (layer n))).domRestrict (ker (endLayer n))
  have inj : Function.Injective t := by
    intro x y hxy
    apply sub_eq_zero.mp
    by_contra ne
    obtain ⟨q,a,b,c,d,p,e,z,m⟩ := end_lift hn (x-y) ne
    apply h _ _ _ _ _ p z (p.max_swap m)
    rw [e]
    exact (map_sub t x y).trans (sub_eq_zero.mpr hxy)
  apply (end_iff hn).mpr
  have b := finrank_le_finrank_of_injective inj
  rw [finrank_pi] at b
  exact b.trans hf

#print axioms TasakaFour.Column.end_failure
#print axioms TasakaFour.Column.max_swap_test
end
end TasakaFour.Column
