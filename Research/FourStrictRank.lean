import FourStrictRead

/-! # The exact residual dimension after eliminating the strict final maximum -/
namespace TasakaFour.Column.Recovery
noncomputable section
open Finset LinearMap
variable {n : ℕ} {p q : Rows n}
open Module

def strictTest (n : ℕ) := (strictRead n).domRestrict (ker (Z n).mulVecLin)
def strictRank (n : ℕ) := finrank ℚ (range (strictTest n))
def strictNullity (n : ℕ) := finrank ℚ (ker (strictTest n))
def strictNeed (n : ℕ) := countOOS n - strictRank n

theorem strict_iff (hn : 48 ≤ n) :
    TasakaSpec.IsomorphismAt (2*n+12) ↔ strictNullity n ≤ strictNeed n := by
  have b : strictRank n ≤ countOOS n := by
    refine le_trans (Submodule.finrank_le (range (strictTest n))) ?_
    rw [report_dim]
    exact three_prices hn
  have a : strictRank n + strictNullity n = finrank ℚ (ker (Z n).mulVecLin) :=
    finrank_range_add_finrank_ker (strictTest n)
  have d := finrank_range_add_finrank_ker (Z n).mulVecLin
  rw [finrank_pi,card_Quad] at d
  have h := upper_bound n
  rw [isomorphism_iff_rank]
  unfold Matrix.rank at *
  unfold strictNeed
  omega

def Tied (q : Rows n) (A B C D : ℕ) : Prop :=
  A > D ∨ (A ≤ D ∧ C = D ∧ (D ≤ B ∨ ∀ i j k, frontComm (values q) i j k D = 0))

theorem strict_witness (v : ker (strictTest n)) (ne : v ≠ 0) :
    ∃ A B C D, Peaks v.val.val A B C D ∧ Vanishes (Z n) v.val.val ∧
      strictRead n v.val.val = 0 ∧ Tied v.val.val A B C D := by
  obtain ⟨a,b,c,d,p⟩ := has_peaks (q:=v.val.val) (fun h => ne (Subtype.ext (Subtype.ext h)))
  have hz := vanishes_iff.mpr (mem_ker.mp v.val.property)
  have z : strictRead n v.val.val = 0 := mem_ker.mp v.property
  refine ⟨a,b,c,d,p,hz,z,?_⟩
  rcases lt_or_ge d a with h|h
  · exact Or.inl h
  refine Or.inr ⟨h,no_strict hz z p h,?_⟩
  exact or_iff_not_imp_left.mpr fun hb => read_comm hz z p h (lt_of_not_ge hb)

theorem strict_failure (hn : 48 ≤ n) (fail : ¬ TasakaSpec.IsomorphismAt (2*n+12)) :
    ∃ (q : Rows n) (A B C D : ℕ), Peaks q A B C D ∧ Vanishes (Z n) q ∧
      strictRead n q = 0 ∧ Tied q A B C D := by
  have lt : strictNeed n < strictNullity n := lt_of_not_ge (fail ∘ (strict_iff hn).mpr)
  have : Nontrivial (ker (strictTest n)) := Module.finrank_pos_iff.mp
    (show 0 < finrank ℚ (ker (strictTest n)) from (Nat.zero_le _).trans_lt lt)
  obtain ⟨v,hv⟩ := exists_ne (0 : ker (strictTest n))
  exact ⟨v.val.val,strict_witness v hv⟩

#print axioms TasakaFour.Column.Recovery.strict_iff
#print axioms TasakaFour.Column.Recovery.strict_witness
#print axioms TasakaFour.Column.Recovery.strict_failure

end
end TasakaFour.Column.Recovery
