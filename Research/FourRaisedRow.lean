import FourSecondData

/-! # Moving the endpoint of the row of length one up by one position -/
namespace TasakaFour.Column.Curvature
noncomputable section
open Finset LinearMap
variable {n : ℕ} {q : Rows n} {f : Tensor}
open BrownThree Module
variable {s t : ℕ}
open FaceConditions Recovery
variable {P W : Triple.Form} {l : ℕ}
variable {F G : Tensor}
variable {A B C D m d r k : ℕ}

def endpointAt (n k d r : ℕ) : Rows n →ₗ[ℚ] ℚ :=
  if r=1 then
    { toFun := fun q => values q 0 0 (k+1) d
      map_add' := fun _ _ => values_add _ _ _ _ _ _
      map_smul' := fun _ _ => values_smul _ _ _ _ _ _ }
  else probeUpper n k r

def raised (n d : ℕ) : Rows n →ₗ[ℚ] OnFace 9 n d :=
  LinearMap.pi fun u =>
    let r := startR n d + u.val + 1
    let k := n-d-r
    (endpointAt n k d r).prod ((LinearMap.snd _ _ _).comp ((stamp r).comp (probeBefore n k r)))

def terminal (n : ℕ) : Rows n →ₗ[ℚ] ℚ where
  toFun q := values q 0 0 0 n
  map_add' _ _ := values_add _ _ _ _ _ _
  map_smul' _ _ := values_smul _ _ _ _ _ _

theorem above_raised (p : Peaks q A B C D) (h : max C D < m) :
    raised n (m+1) q = 0 := by
  have z (a b i j : ℕ) (t : m ≤ i ∨ m ≤ j) : values q a b i j = 0 := by
    by_contra u
    have := p.val _ _ _ _ u
    omega
  funext i
  let r := startR n (m+1) + i.val + 1
  let k := n-(m+1)-r
  have u := i.isLt
  unfold startR stopR at u
  have a : n-k-r=m+1 := by unfold k r startR; omega
  have y : before q (n-k-r-1) (k+1) = 0 := by
    funext i j
    simp [before,leftFace,a,z _ _ m _ (Or.inl le_rfl)]
  have x : endpointAt n k (m+1) r q = 0 := by
    unfold endpointAt
    split
    · exact z 0 0 (k+1) (m+1) (Or.inr (by omega))
    exact z 0 (r-1) k (n-k-r+1) (Or.inr (by omega))
  change (endpointAt n k (m+1) r q,(stamp r (before q (n-k-r-1) (k+1))).2) = (0,0)
  rw [y,map_zero,x]
  rfl

theorem raised_zero (u : raised n d q = 0)
    (t : k+d+r=n) (pos : 1≤r) (kd : k+3≤d) (hr : 9*r≤4*k+9) :
    endpointAt n k d r q = 0 ∧ (stamp r (before q (d-1) (k+1))).2 = 0 := by
  have l : r-startR n d-1 < stopR 9 n d - startR n d := by
    unfold stopR startR; omega
  have w := congrFun u ⟨_,l⟩
  let i := startR n d + (r-startR n d-1) + 1
  let a := n-d-i
  change (endpointAt n a d i q,(stamp i (before q (n-a-i-1) (a+1))).2) = (0,0) at w
  have hi : i = r := by unfold i startR; omega
  rw [show a=k by unfold a; omega,hi,show n-k-r=d by omega] at w
  exact ⟨congrArg Prod.fst w,congrArg Prod.snd w⟩

theorem raised_axis (u : raised n d q = 0) (z : terminal n q = 0)
    (t : k+d=n) (kd : k+2 ≤ d) : values q 0 0 k d = 0 := by
  cases k with
  | zero => rw [show d=n by omega]; exact z
  | succ k =>
    have a := (raised_zero (k:=k) (r:=1) u (by omega) le_rfl (by omega) (by omega)).1
    simpa [endpointAt] using a

theorem raised_local (u : raised n d q = 0) (v : raised n (d+1) q = 0)
    (z : terminal n q = 0) : LocalUpper q d := by
  intro k r t pos kd hr
  obtain ⟨a,b⟩ := raised_zero u t pos kd hr
  refine ⟨?_,b⟩
  rcases pos.eq_or_lt with w|w
  · subst r
    exact raised_axis v z (by omega) (by omega)
  rw [endpointAt,ite_eq_right (by omega)] at a
  change values q 0 (r-1) k (n-k-r+1) = 0 at a
  rwa [show n-k-r=d by omega] at a

#print axioms TasakaFour.Column.Curvature.raised_axis
#print axioms TasakaFour.Column.Curvature.raised_local
end
end TasakaFour.Column.Curvature
