import FourRecordPeak

/-! # The dimension still to be accounted for on the tied faces -/
namespace TasakaFour.Column.Recovery
noncomputable section
open Finset LinearMap
variable {n : ℕ} {q : Rows n}
open FaceConditions
variable {s m : ℕ} {F : Triple.Form}
variable {A B C D : ℕ}
open Module

def recordTest (n : ℕ) := (record n).domRestrict (ker (Z n).mulVecLin)
def recordRank (n : ℕ) := finrank ℚ (range (recordTest n))
def recordNullity (n : ℕ) := finrank ℚ (ker (recordTest n))
def recordNeed (n : ℕ) := countOOS n - recordRank n

theorem record_iff (hn : 48 ≤ n) :
    TasakaSpec.IsomorphismAt (2*n+12) ↔ recordNullity n ≤ recordNeed n := by
  have b : recordRank n ≤ countOOS n := by
    refine le_trans (Submodule.finrank_le (range (recordTest n))) ?_
    exact record_dim hn
  have a : recordRank n + recordNullity n = finrank ℚ (ker (Z n).mulVecLin) :=
    finrank_range_add_finrank_ker (recordTest n)
  have d := finrank_range_add_finrank_ker (Z n).mulVecLin
  rw [finrank_pi,card_Quad] at d
  have h := upper_bound n
  rw [isomorphism_iff_rank]
  unfold Matrix.rank at *
  unfold recordNeed
  omega


structure RecordLimits (q : Rows n) (A B C D : ℕ) : Prop extends Peaks q A B C D where
  hz : Vanishes (Z n) q
  measured : record n q = 0
  tie : C=D
  gap : D ≤ A+2
  far : D=A+2 → B=A+1
  high : n < 3*(A+2)

theorem record_limits (hz : Vanishes (Z n) q) (p : Peaks q A B C D)
    (z : record n q = 0) : RecordLimits q A B C D := by
  obtain ⟨e,g,b⟩ := record_position hz p z
  refine ⟨p,hz,z,e,g,b,?_⟩
  by_contra! h
  have t : q=0 := by
    apply bounded_zero (m:=A+2) hz _ h
    intro u hu
    have := p.top u hu
    have := (p.caps hz).1
    omega
  obtain ⟨u,hu,_⟩ := p.first
  exact hu (by rw [t]; rfl)

theorem RecordLimits.last_cases (p : RecordLimits q A B C D) (h : A<D) :
    (A+1=D ∧ B≤D) ∨ (A+2=D ∧ B=A+1 ∧ ∃ m i k,
      k<m ∧ i≤m ∧ m≤A ∧ i+m+1+k+D=n ∧
      leftFace q D i (m+1) k ≠ 0 ∧ third q D m k (i+1) ≠ 0) := by
  have := (p.caps p.hz).1
  rcases (show A+1=D ∨ A+2=D by have := p.gap; omega) with a|a
  · exact Or.inl ⟨a,by omega⟩
  have b := p.far a.symm
  obtain ⟨m,i,k,_,km,im,_,ma,t,y,u⟩ := record_witness p.hz p.toPeaks p.measured (by omega)
  exact Or.inr ⟨a,b,m,i,k,km,im,ma,t,y,u⟩

theorem record_failure (hn : 48≤n) (fail : ¬TasakaSpec.IsomorphismAt (2*n+12)) :
    ∃ (q : Rows n) (A B C D : ℕ), RecordLimits q A B C D := by
  have t : recordNeed n < recordNullity n := lt_of_not_ge (fail ∘ (record_iff hn).mpr)
  have : Nontrivial (ker (recordTest n)) := Module.finrank_pos_iff.mp
    (show 0 < finrank ℚ (ker (recordTest n)) from (Nat.zero_le _).trans_lt t)
  obtain ⟨v,hv⟩ := exists_ne (0 : ker (recordTest n))
  obtain ⟨a,b,c,d,p⟩ := has_peaks (q:=v.val.val) (fun h => hv (Subtype.ext (Subtype.ext h)))
  exact ⟨_,a,b,c,d,record_limits (vanishes_iff.mpr (mem_ker.mp v.val.property)) p
    (mem_ker.mp v.property)⟩

#print axioms TasakaFour.Column.Recovery.record_iff
#print axioms TasakaFour.Column.Recovery.RecordLimits.last_cases
#print axioms TasakaFour.Column.Recovery.record_failure


end
end TasakaFour.Column.Recovery
