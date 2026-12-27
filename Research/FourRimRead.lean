import FourFaceProbe

/-! # A single map testing the faces with an isolated last maximum or a partial tie -/
namespace TasakaFour.Column.Recovery
noncomputable section
open Finset LinearMap
variable {n : ℕ} {q : Rows n}
open FaceConditions
variable {s m : ℕ} {F : Triple.Form}
variable {A B C D : ℕ}
open BrownThree

open Module

def rimSpan (n : ℕ) := n-n/3
def rimL (n s : ℕ) := cutIndex n (n-s)
def rimLine (n s : ℕ) := faceCost s (n-s) (rimL n s)
def rimCost (n : ℕ) := ∑ s ∈ Finset.range (rimSpan n), rimLine n s

abbrev RimReport (n : ℕ) :=
  (s : Fin (rimSpan n)) → FaceReport s.val (n-s.val) (rimL n s.val)

def rimRead (n : ℕ) : Rows n →ₗ[ℚ] RimReport n :=
  LinearMap.pi fun s => faceProbe n s.val (n-s.val) (rimL n s.val)

theorem rim_dim (n : ℕ) : finrank ℚ (RimReport n) = rimCost n := by
  rw [Module.finrank_pi_fintype]
  simp only [face_dim]
  exact Fin.sum_univ_eq_sum_range (rimLine n) (rimSpan n)

theorem Isolated.detect (p : Isolated q A B C D) : rimRead n q ≠ 0 := by
  intro z
  have t := p.limits
  have w : n-D < rimSpan n := by unfold rimSpan; omega
  have h := congrFun z ⟨n-D,w⟩
  change faceProbe n (n-D) (n-(n-D)) (rimL n (n-D)) q = 0 at h
  rw [rimL,show n-(n-D)=D by omega] at h
  obtain ⟨a,b,c⟩ := face_zero (by omega) h
  exact p.excluded a c b

theorem rim_last (hn : 48 ≤ n) (hz : Vanishes (Z n) q) (p : Peaks q A B C D)
    (z : rimRead n q = 0) (h : A < D) : B=D ∧ D=A+1 := by
  have u := p.caps hz
  have l : 3 ≤ D := by
    obtain ⟨v,hv,e⟩ := p.last
    have := p.top v hv
    have := v.total
    omega
  have b : D ≤ B := le_of_not_gt fun lt =>
    Isolated.detect (A:=A) (B:=B) (C:=C) (D:=D) ⟨p,hz,h.le,lt.le,Or.inl lt,l⟩ z
  omega

#print axioms TasakaFour.Column.Recovery.rim_dim
#print axioms TasakaFour.Column.Recovery.rim_last


end
end TasakaFour.Column.Recovery
