import FourRimCost
import FourTerminalPeel

/-!
# All remaining vectors have a first entry strictly above n/3

If the largest index is at the end, the second and third maxima
must tie it. No joint rank of two different tests is assumed.
-/
namespace TasakaFour.Column.Recovery
noncomputable section
open Finset LinearMap
variable {n : ℕ} {q : Rows n}
open FaceConditions
variable {s m : ℕ} {F : Triple.Form}
variable {A B C D : ℕ}
open BrownThree

open Module

structure RimLimits (q : Rows n) (A B C D : ℕ) : Prop extends Peaks q A B C D where
  hz : Vanishes (Z n) q
  measured : rimRead n q = 0
  height : D ≤ A+1
  tied : A ≤ D → B ≤ D → B=D ∧ C=D
  high : n < 3*A

theorem rim_limits (hn : 48 ≤ n) (hz : Vanishes (Z n) q) (p : Peaks q A B C D)
    (z : rimRead n q = 0) : RimLimits q A B C D := by
  obtain ⟨b,c⟩ := p.caps hz
  have h : D≤A+1 := by
    rcases lt_or_ge A D with a|a
    · exact (rim_last hn hz p z a).2.le
    omega
  obtain ⟨u,hu,_⟩ := p.last
  have := p.top u hu
  have := u.total
  refine ⟨p,hz,z,h,?_,?_⟩
  · intro ha hb
    by_contra e
    exact Isolated.detect (A:=A) (B:=B) (C:=C) (D:=D)
      ⟨p,hz,ha,hb,by omega,by omega⟩ z
  by_contra! h'
  have w : q=0 := by
    apply three_below_last (m:=A+1) hz _ (by omega) (by omega)
    intro v hv
    have := p.top v hv
    omega
  exact hu (by rw [w]; rfl)

theorem RimLimits.last_max (p : RimLimits q A B C D) (h : A<D) :
    A+1=D ∧ B=D ∧ C=D := by
  have := p.height
  have := (p.caps p.hz).1
  exact ⟨by omega,p.tied h.le (by omega)⟩

def rimTest (n : ℕ) := (rimRead n).domRestrict (ker (Z n).mulVecLin)
def rimRank (n : ℕ) := finrank ℚ (range (rimTest n))
def rimNeed (n : ℕ) := countOOS n - rimRank n

def highView (n : ℕ) : Rows n →ₗ[ℚ] Rows n where
  toFun q u := if n < 3*u.a then q u else 0
  map_add' p q := by funext u; simp only [Pi.add_apply]; split <;> simp
  map_smul' c q := by funext u; simp only [Pi.smul_apply,RingHom.id_apply]; split <;> simp

def rimView (n : ℕ) : ker (rimTest n) →ₗ[ℚ] Rows n :=
  ((highView n).domRestrict (ker (Z n).mulVecLin)).domRestrict (ker (rimTest n))

def highRank (n : ℕ) := finrank ℚ (range (rimView n))

theorem rim_locate (hn : 48≤n) (v : ker (rimTest n)) (ne : v ≠ 0) :
    ∃ A B C D, RimLimits v.val.val A B C D := by
  obtain ⟨a,b,c,d,p⟩ := has_peaks (q:=v.val.val) (fun h => ne (Subtype.ext (Subtype.ext h)))
  exact ⟨a,b,c,d,rim_limits hn (vanishes_iff.mpr (mem_ker.mp v.val.property)) p
    (mem_ker.mp v.property)⟩

theorem rim_injective (hn : 48≤n) : Function.Injective (rimView n) := by
  intro x y e
  apply sub_eq_zero.mp
  by_contra ne
  obtain ⟨a,b,c,d,p⟩ := rim_locate hn (x-y) ne
  obtain ⟨u,hu,t⟩ := p.first
  have w : rimView n (x-y) = 0 := (map_sub _ _ _).trans (sub_eq_zero.mpr e)
  have h : (if n < 3*u.a then (x-y).val.val u else 0) = 0 := congrFun w u
  exact hu (by rwa [ite_eq_left (show n < 3*u.a by have := p.high; omega)] at h)

theorem rim_identity (hn : 48≤n) :
    rimRank n + highRank n = finrank ℚ (ker (Z n).mulVecLin) := by
  have a := (LinearEquiv.ofInjective (rimView n) (rim_injective hn)).finrank_eq
  rw [highRank,← a]
  exact finrank_range_add_finrank_ker (rimTest n)

theorem rim_iff (hn : 48 ≤ n) :
    TasakaSpec.IsomorphismAt (2*n+12) ↔ highRank n ≤ rimNeed n := by
  have b : rimRank n ≤ countOOS n :=
    le_trans (Submodule.finrank_le (range (rimTest n))) (rim_report_le hn)
  have a := rim_identity hn
  have d := finrank_range_add_finrank_ker (Z n).mulVecLin
  rw [finrank_pi,card_Quad] at d
  have h := upper_bound n
  rw [isomorphism_iff_rank]
  unfold Matrix.rank at *
  unfold rimNeed
  omega

theorem rim_failure (hn : 48≤n) (fail : ¬TasakaSpec.IsomorphismAt (2*n+12)) :
    ∃ (q : Rows n) (A B C D : ℕ), RimLimits q A B C D := by
  have t : rimNeed n < highRank n := lt_of_not_ge (fail ∘ (rim_iff hn).mpr)
  have f := (LinearEquiv.ofInjective (rimView n) (rim_injective hn)).finrank_eq
  have : Nontrivial (ker (rimTest n)) := Module.finrank_pos_iff.mp
    (show 0 < finrank ℚ (ker (rimTest n)) from by rw [f]; exact (Nat.zero_le _).trans_lt t)
  obtain ⟨v,hv⟩ := exists_ne (0 : ker (rimTest n))
  exact ⟨v.val.val,rim_locate hn v hv⟩

#print axioms TasakaFour.Column.Recovery.rim_identity
#print axioms TasakaFour.Column.Recovery.RimLimits.last_max
#print axioms TasakaFour.Column.Recovery.rim_failure
#print axioms TasakaFour.Column.Recovery.rim_iff


end
end TasakaFour.Column.Recovery
