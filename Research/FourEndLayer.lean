import FourEndCost
import FourBracketRank

/-!
# A coordinate test eliminating the three symmetric faces

The rectangular test is defined on the projection to the large last
entries. Its kernel in the image of this projection is the only
remaining space in the refined dimension criterion.
-/
namespace TasakaFour.Column
noncomputable section
open LinearMap Module FaceConditions
variable {n A B C D m l : ℕ} {q : Rows n}

def endRead (n : ℕ) : Rows (prefixPart n) →ₗ[ℚ] (EndIndex n → ℚ) where
  toFun r u := values r 0 u.1.val (n-(startD n+u.2.val+u.1.val))
    (startD n+u.2.val-(n-prefixPart n))
  map_add' r s := by funext u; exact values_add r s _ _ _ _
  map_smul' c r := by funext u; exact values_smul c r _ _ _ _

theorem endRead_at (hn : 48 ≤ n) (p : LastLayer q A B C D)
    (h : Ends n A m l (values q)) (hs : D=A+1) :
    ∃ u : EndIndex n, endRead n (high n q) u = values q 0 l (m+2) D := by
  have := p.above
  have := p.below
  have := h.gap
  have := h.cap
  have := h.sum
  have hl : l < spanL n := by unfold spanL; omega
  have hd : startD n ≤ D := by unfold startD; omega
  have hv : D-startD n < spanD n := by unfold spanD; omega
  have cut := (parameters (n:=n) (by omega)).2.2.1
  let v : Quad (prefixPart n) := ⟨0,l,m+2,D-(n-prefixPart n),by omega⟩
  refine ⟨(⟨l,hl⟩,⟨D-startD n,hv⟩),?_⟩
  change values (high n q) 0 l (n-(startD n+(D-startD n)+l))
    (startD n+(D-startD n)-(n-prefixPart n)) = _
  rw [Nat.add_sub_of_le hd,show n-(D+l)=m+2 by omega]
  rw [show values (high n q) 0 l (m+2) (D-(n-prefixPart n)) = high n q v from
    values_at _ v]
  change q (lastIn (first_ok n) v) = _
  rw [← values_at q (lastIn (first_ok n) v)]
  dsimp [lastIn,v]
  rw [Nat.add_sub_of_le (by omega : n-prefixPart n ≤ D)]

theorem LastLayer.end_detect (p : LastLayer q A B C D) (hn : 48 ≤ n)
    (h : ThreeFaces (values q) A D) : endRead n (high n q) ≠ 0 := by
  obtain ⟨_,hs,m,l,e,_,r,_⟩ := p.ends hn h
  obtain ⟨u,t⟩ := endRead_at hn p e hs
  have a := p.conditions h
  have z := a.high_third e.high 0 l (m+2) (by omega)
  intro b
  rw [rest,z,sub_zero,← hs,← t,b] at r
  exact r rfl

def endLayer (n : ℕ) := (endRead n).domRestrict (range (layer n))
def endRank (n : ℕ) := finrank ℚ (range (endLayer n))
def endNullity (n : ℕ) := finrank ℚ (ker (endLayer n))
def endNeed (n : ℕ) := need n - endRank n

theorem end_iff (hn : 48 ≤ n) :
    TasakaSpec.IsomorphismAt (2*n+12) ↔ endNullity n ≤ endNeed n := by
  have b : endRank n ≤ need n := by
    refine le_trans (Submodule.finrank_le (range (endLayer n))) ?_
    rw [finrank_pi]
    exact end_fits hn
  have d : endRank n + endNullity n = layerRank n := finrank_range_add_finrank_ker (endLayer n)
  rw [layer_iff (by omega : 35 ≤ n)]
  unfold endNeed
  omega

theorem end_lift (hn : 48 ≤ n) (v : ker (endLayer n)) (ne : v ≠ 0) :
    ∃ (q : Rows n) (A B C D : ℕ), LastLayer q A B C D ∧ high n q = v.val.val ∧
      endRead n (high n q) = 0 ∧ ¬ThreeFaces (values q) A D := by
  obtain ⟨q,A,B,C,D,p,t⟩ := lift_layer (by omega : 35 ≤ n) v.val
    (fun e => ne (Subtype.ext e))
  have r : endRead n (high n q) = 0 := by
    rw [t]
    exact mem_ker.mp v.property
  exact ⟨q,A,B,C,D,p,t,r,fun h => p.end_detect hn h r⟩

#print axioms TasakaFour.Column.LastLayer.end_detect
#print axioms TasakaFour.Column.end_iff
#print axioms TasakaFour.Column.end_lift
end
end TasakaFour.Column
