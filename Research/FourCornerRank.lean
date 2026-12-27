import FourCornerPeaks

/-! # Only the first difference with a high index among the first three is needed -/
namespace TasakaFour.Column.Recovery
noncomputable section
open Finset LinearMap
variable {n : ℕ} {q : Rows n}
open FaceConditions
variable {s m : ℕ} {F : Triple.Form}
variable {A B C D : ℕ}
open BrownThree Module

def highSkew (i j k d n : ℕ) : Prop :=
  i < j ∧ 0 < d ∧ ((n < 3*j ∧ k < j ∧ d < j) ∨ (n < 3*k ∧ j ≤ k ∧ d ≤ k))

instance (i j k d n : ℕ) : Decidable (highSkew i j k d n) := by
  unfold highSkew
  infer_instance

def skewView (n : ℕ) : Rows n →ₗ[ℚ] Rows n where
  toFun q u := if highSkew u.a u.b u.c u.d n then leftFace q u.d u.a u.b u.c else 0
  map_add' p q := by
    funext u
    simp only [Pi.add_apply,leftFace,values_add]
    split <;> ring
  map_smul' c q := by
    funext u
    simp only [Pi.smul_apply,RingHom.id_apply,smul_eq_mul,leftFace,values_smul]
    split <;> ring

theorem skew_zero (hz : Vanishes (Z n) q) (h : skewView n q = 0)
    (i j k d : ℕ) (hi : i ≤ j)
    (hs : (n < 3*j ∧ k < j ∧ d < j) ∨ (n < 3*k ∧ j ≤ k ∧ d ≤ k)) :
    values q i j k d = values q j i k d := by
  rcases hi.eq_or_lt with e|e
  · rw [e]
  by_cases hd : d=0
  · rw [hd,end_zero hz,end_zero hz]
  by_cases ht : i+j+k+d=n
  · have v := congrFun h ⟨i,j,k,d,ht⟩
    change (if highSkew i j k d n then leftFace q d i j k else 0) = 0 at v
    rw [ite_eq_left (show highSkew i j k d n from ⟨e,by omega,hs⟩),leftFace] at v
    exact sub_eq_zero.mp v
  rw [off_weight _ _ _ _ _ ht,off_weight _ j i k d (by omega)]

theorem CornerLimits.detect (p : CornerLimits q A B C D) : skewView n q ≠ 0 := by
  intro z
  have high := p.high
  have tail := (p.caps p.hz).2
  rcases p.split with ⟨gt,ne⟩|⟨a,b,c,ne⟩
  · apply ne
    intro i j k
    by_cases u : i ≤ max A B ∧ j < max A B ∧ k < max A B
    case neg =>
        have v : values q (max A B) i j k = 0 := by
          by_contra t
          have := p.val _ _ _ _ t
          omega
        have w : values q i (max A B) j k = 0 := by
          by_contra t
          have := p.val _ _ _ _ t
          omega
        rw [v,w]
    exact (skew_zero p.hz z i (max A B) j k u.1 (Or.inl ⟨by omega,u.2⟩)).symm
  apply ne
  intro i j k
  have e (x y : ℕ) (le : x ≤ y) : values q x y D k = values q y x D k := by
    by_cases h : y ≤ D ∧ k ≤ D
    · exact skew_zero p.hz z x y D k le (Or.inr ⟨by omega,h⟩)
    have v : values q x y D k = 0 := by
      by_contra t
      have := p.val _ _ _ _ t
      omega
    have w : values q y x D k = 0 := by
      by_contra t
      have := p.val _ _ _ _ t
      omega
    rw [v,w]
  rcases le_total i j with l|l
  · exact e i j l
  exact (e j i l).symm

def combinedTest (n : ℕ) := (combinedRead n).domRestrict (ker (Z n).mulVecLin)
def combinedRank (n : ℕ) := finrank ℚ (range (combinedTest n))
def combinedNeed (n : ℕ) := countOOS n - combinedRank n

def skewTest (n : ℕ) : ker (combinedTest n) →ₗ[ℚ] Rows n :=
  ((skewView n).domRestrict (ker (Z n).mulVecLin)).domRestrict (ker (combinedTest n))

def skewRank (n : ℕ) := finrank ℚ (range (skewTest n))

theorem combined_le (hn : 48≤n) : combinedRank n ≤ countOOS n := by
  have h := Submodule.finrank_le (range (combinedTest n))
  rw [finrank_prod,finrank_pi,rim_dim,corner_card] at h
  exact h.trans (corner_fits hn)

theorem corner_locate (hn : 48≤n) (v : ker (combinedTest n)) (ne : v ≠ 0) :
    ∃ A B C D, CornerLimits v.val.val A B C D := by
  obtain ⟨a,b,c,d,p⟩ := has_peaks (q:=v.val.val) (fun h => ne (Subtype.ext (Subtype.ext h)))
  exact ⟨a,b,c,d,corner_limits hn (vanishes_iff.mpr (mem_ker.mp v.val.property)) p
    (mem_ker.mp v.property)⟩

theorem skew_injective (hn : 48≤n) : Function.Injective (skewTest n) := by
  intro x y e
  apply sub_eq_zero.mp
  by_contra ne
  obtain ⟨a,b,c,d,p⟩ := corner_locate hn (x-y) ne
  exact p.detect ((map_sub (skewTest n) x y).trans (sub_eq_zero.mpr e))

theorem corner_identity (hn : 48≤n) :
    combinedRank n + skewRank n = finrank ℚ (ker (Z n).mulVecLin) := by
  have a := (LinearEquiv.ofInjective (skewTest n) (skew_injective hn)).finrank_eq
  rw [skewRank,← a]
  exact finrank_range_add_finrank_ker (combinedTest n)

theorem corner_iff (hn : 48 ≤ n) :
    TasakaSpec.IsomorphismAt (2*n+12) ↔ skewRank n ≤ combinedNeed n := by
  have b := combined_le hn
  have a := corner_identity hn
  have d := finrank_range_add_finrank_ker (Z n).mulVecLin
  rw [finrank_pi,card_Quad] at d
  have h := upper_bound n
  rw [isomorphism_iff_rank]
  unfold Matrix.rank at *
  unfold combinedNeed
  omega

theorem corner_failure (hn : 48≤n) (fail : ¬TasakaSpec.IsomorphismAt (2*n+12)) :
    ∃ (q : Rows n) (A B C D : ℕ), CornerLimits q A B C D := by
  have t : combinedNeed n < skewRank n := lt_of_not_ge (fail ∘ (corner_iff hn).mpr)
  have f := (LinearEquiv.ofInjective (skewTest n) (skew_injective hn)).finrank_eq
  have : Nontrivial (ker (combinedTest n)) := Module.finrank_pos_iff.mp
    (show 0 < finrank ℚ (ker (combinedTest n)) from by rw [f]; exact (Nat.zero_le _).trans_lt t)
  obtain ⟨v,hv⟩ := exists_ne (0 : ker (combinedTest n))
  exact ⟨v.val.val,corner_locate hn v hv⟩

#print axioms TasakaFour.Column.Recovery.corner_identity
#print axioms TasakaFour.Column.Recovery.skew_injective
#print axioms TasakaFour.Column.Recovery.corner_failure
#print axioms TasakaFour.Column.Recovery.corner_iff


end
end TasakaFour.Column.Recovery
