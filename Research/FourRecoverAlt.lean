import FourRecoverComm
import FourOrderedTest

/-! # The alternating component in the final three letters -/
namespace TasakaFour.Column.Recovery
noncomputable section
open Finset LinearMap
variable {n : ℕ} {p q : Rows n}

def alt (n : ℕ) : Module.End ℚ (Rows n) := (cycle n).comp (back n)

theorem alt_rot (q : Rows n) (a b c d : ℕ) :
    values (alt n q) a b c d = values (alt n q) a c d b := by
  simp only [alt,comp_apply,cycle_at]
  ring

theorem alt_flip (q : Rows n) (a b c d : ℕ) :
    values (alt n q) a b c d = -values (alt n q) a b d c := by
  simp only [alt,comp_apply,cycle_at,back_at]
  ring

theorem alt_zero (h : ∀ u : Quad n, u.b < u.c → u.c < u.d → alt n q u = 0) :
    alt n q = 0 := by
  have small (a b c d : ℕ) (hc : b ≤ c) (hd : b ≤ d) :
      values (alt n q) a b c d = 0 := by
    have sorted (i j : ℕ) (hi : b ≤ i) (hj : i ≤ j) : values (alt n q) a b i j = 0 := by
      rcases hi.eq_or_lt with rfl|hi
      · have e := alt_flip q a b b j
        rw [alt_rot q a b b j] at e
        rw [alt_rot q a b b j]
        linarith
      rcases hj.eq_or_lt with rfl|hj
      · exact neg_eq_self.mp (alt_flip q a b i i).symm
      by_cases ht : a+b+i+j=n
      · exact (values_at _ ⟨a,b,i,j,ht⟩).trans (h _ hi hj)
      exact off_weight _ _ _ _ _ ht
    rcases le_total c d with h'|h'
    · exact sorted _ _ hc h'
    rw [alt_flip,sorted _ _ hd h',neg_zero]
  funext u
  rw [← values_at (alt n q) u,Pi.zero_apply]
  rcases (show (u.b ≤ u.c ∧ u.b ≤ u.d) ∨ (u.c ≤ u.d ∧ u.c ≤ u.b) ∨
      (u.d ≤ u.b ∧ u.d ≤ u.c) by omega) with h'|h'|h'
  · exact small _ _ _ _ h'.1 h'.2
  · rw [alt_rot]
    exact small _ _ _ _ h'.1 h'.2
  rw [alt_rot,alt_rot]
  exact small _ _ _ _ h'.1 h'.2

theorem alt_sufficient (h : ∀ r : Rows n, check n r = 0 → cycle n r = 0 → r = 0) :
    TasakaSpec.IsomorphismAt (2*n+12) := by
  apply order_sufficient (alt n)
  intro w hw he
  have b := h (back n w) ((check_iff _).mpr ⟨w,hw,rfl⟩) (alt_zero he)
  exact (rebuild_back hw).symm.trans (by rw [b,map_zero])

theorem alt_failure (h : ¬TasakaSpec.IsomorphismAt (2*n+12)) :
    ∃ r : Rows n, r ≠ 0 ∧ check n r = 0 ∧ cycle n r = 0 ∧ cycle n (getComm n r) = 0 := by
  by_contra! bad
  exact h (alt_sufficient fun r hr hc => not_not.mp fun ne => bad r ne hr hc (comm_test hr))

#print axioms TasakaFour.Column.Recovery.alt_sufficient
#print axioms TasakaFour.Column.Recovery.alt_failure

end
end TasakaFour.Column.Recovery
