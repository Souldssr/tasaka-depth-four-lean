import FourGapClose

/-!
# An all-weight reduction to large first positions

Inside the nullspace of the test, restriction to the first positions
a with 3*(a+3)>n is injective. The rank of that restricted map is the
exact remaining quantity.
-/
namespace TasakaFour.Column.Recovery
noncomputable section
open Finset LinearMap
variable {n : ℕ} {p q : Rows n}
open Module

def gapTest (n : ℕ) := (gapRead n).domRestrict (ker (Z n).mulVecLin)
def gapRank (n : ℕ) := finrank ℚ (range (gapTest n))
def gapNeed (n : ℕ) := countOOS n - gapRank n

def firstView (n : ℕ) : Rows n →ₗ[ℚ] Rows n where
  toFun q u := if n < 3*(u.a+3) then q u else 0
  map_add' p q := by funext u; simp only [Pi.add_apply]; split <;> simp
  map_smul' c q := by funext u; simp only [Pi.smul_apply,RingHom.id_apply]; split <;> simp

def gapView (n : ℕ) : ker (gapTest n) →ₗ[ℚ] Rows n :=
  ((firstView n).domRestrict (ker (Z n).mulVecLin)).domRestrict (ker (gapTest n))

def viewRank (n : ℕ) := finrank ℚ (range (gapView n))

theorem gap_locate (v : ker (gapTest n)) (ne : v ≠ 0) :
    ∃ A B C D, Peaks v.val.val A B C D ∧ Vanishes (Z n) v.val.val ∧
      gapRead n v.val.val = 0 ∧ B ≤ A+1 ∧ C ≤ D ∧ D ≤ A+3 ∧ n < 3*(A+3) := by
  obtain ⟨a,b,c,d,p⟩ := has_peaks (q:=v.val.val) (fun h => ne (Subtype.ext (Subtype.ext h)))
  have hz := vanishes_iff.mpr (mem_ker.mp v.val.property)
  have z : gapRead n v.val.val = 0 := mem_ker.mp v.property
  have e := gap_le hz z p
  obtain ⟨ba,cd⟩ := p.caps hz
  refine ⟨a,b,c,d,p,hz,z,ba,cd,e,?_⟩
  by_contra! h
  apply ne
  apply Subtype.ext
  apply Subtype.ext
  apply bounded_zero (m:=a+3) hz _ h
  intro u hu
  have := p.top u hu
  omega

theorem view_injective (n : ℕ) : Function.Injective (gapView n) := by
  intro x y e
  apply sub_eq_zero.mp
  by_contra ne
  obtain ⟨a,b,c,d,p,_,_,_,_,_,hi⟩ := gap_locate (x-y) ne
  obtain ⟨u,hu,t⟩ := p.first
  have w : gapView n (x-y) = 0 := (map_sub _ _ _).trans (sub_eq_zero.mpr e)
  have h : (if n < 3*(u.a+3) then (x-y).val.val u else 0) = 0 := congrFun w u
  exact hu (by rwa [ite_eq_left (show n < 3*(u.a+3) by omega)] at h)

theorem gap_identity (n : ℕ) :
    gapRank n + viewRank n = finrank ℚ (ker (Z n).mulVecLin) := by
  have a := (LinearEquiv.ofInjective (gapView n) (view_injective n)).finrank_eq
  rw [viewRank,← a]
  exact finrank_range_add_finrank_ker (gapTest n)

theorem gap_iff (hn : 48 ≤ n) :
    TasakaSpec.IsomorphismAt (2*n+12) ↔ viewRank n ≤ gapNeed n := by
  have b : gapRank n ≤ countOOS n := by
    refine le_trans (Submodule.finrank_le (range (gapTest n))) ?_
    rw [finrank_pi]
    exact gap_count hn
  have a := gap_identity n
  have d := finrank_range_add_finrank_ker (Z n).mulVecLin
  rw [finrank_pi,card_Quad] at d
  have h := upper_bound n
  rw [isomorphism_iff_rank]
  unfold Matrix.rank at *
  unfold gapNeed
  omega

theorem gap_failure (hn : 48 ≤ n) (fail : ¬ TasakaSpec.IsomorphismAt (2*n+12)) :
    ∃ (q : Rows n) (A B C D : ℕ), Peaks q A B C D ∧ Vanishes (Z n) q ∧
      gapRead n q = 0 ∧ B ≤ A+1 ∧ C ≤ D ∧ D ≤ A+3 ∧ n < 3*(A+3) := by
  have lt : gapNeed n < viewRank n := lt_of_not_ge (fail ∘ (gap_iff hn).mpr)
  have f := (LinearEquiv.ofInjective (gapView n) (view_injective n)).finrank_eq
  have : Nontrivial (ker (gapTest n)) := Module.finrank_pos_iff.mp
    (show 0 < finrank ℚ (ker (gapTest n)) from by rw [f]; exact (Nat.zero_le _).trans_lt lt)
  obtain ⟨v,hv⟩ := exists_ne (0 : ker (gapTest n))
  exact ⟨v.val.val,gap_locate v hv⟩

#print axioms TasakaFour.Column.Recovery.gap_identity
#print axioms TasakaFour.Column.Recovery.gap_iff
#print axioms TasakaFour.Column.Recovery.gap_failure

end
end TasakaFour.Column.Recovery
