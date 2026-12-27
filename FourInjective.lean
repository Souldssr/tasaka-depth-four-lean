import FourOdd
import FourVanish
import FourCells

/-! # The kernel statement and injectivity, with no certificate hypothesis -/
namespace TasakaFour
noncomputable section
variable {n N : ℕ}

/-- Stronger form of the vanishing step. No matrix preimage is required. -/
theorem middle_joint_zero {r : Rows n} (h : Middle r) (g : Joint (form r)) : r = 0 := by
  have t := Finite.vanish Finite.all_checked (edge_equations h g)
  exact form_zero fun x y z w => t y z x w

theorem front_kernel {p : Rows n} (hp : Front p)
    (hk : (Z n - 1).vecMulLinear p = 0) : p = 0 :=
  Finite.injective_of_certificate Finite.all_checked n hp hk

/-- The zero-kernel assertion in the original odd indexing, for every weight. -/
theorem tasaka_four_kernel {p : V N} (hp : OddPeriod p)
    (hk : (E₄ N - 1).vecMulLinear p = 0) : p = 0 := by
  by_cases hN : ∃ n, N = 2*n+12
  · obtain ⟨k,rfl⟩ := hN
    apply compress_zero
    apply front_kernel ((odd_period p).mp hp)
    rw [← odd_sub_action,hk]
    rfl
  · have : IsEmpty (OddQuad N) := ⟨fun u => hN u.weight⟩
    exact Subsingleton.elim _ _

/-- Conjecture 3.3 at depth four, in row convention. -/
theorem tasaka_four_injOn (N : ℕ) :
    Set.InjOn (E₄ N - 1).vecMulLinear {p : V N | OddPeriod p} := by
  intro p hp q hq e
  apply sub_eq_zero.mp
  exact tasaka_four_kernel ((W₄ N).sub_mem hp hq) (by rw [map_sub, e, sub_self])

/-- The two-polynomial formulation with the period identity unbundled. -/
theorem tasaka_all_weights (N : ℕ) (p q : OddQuad N → ℚ)
    (hp : ∀ x y z w, oddForm p x y z w = oddForm p (y-x) y z w - oddForm p (y-x) x z w)
    (hq : ∀ x y z w, oddForm q x y z w = oddForm q (y-x) y z w - oddForm q (y-x) x z w)
    (he : (E₄ N - 1).vecMulLinear p = (E₄ N - 1).vecMulLinear q) : p = q :=
  tasaka_four_injOn N hp hq he

#print axioms TasakaFour.middle_joint_zero
#print axioms TasakaFour.tasaka_four_kernel
#print axioms TasakaFour.tasaka_four_injOn
#print axioms TasakaFour.tasaka_all_weights

end
end TasakaFour
