import FourGapDecomposition
import FourEdgeRecord

/-! # Extra observations near either end of the possible last maximum -/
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

def topRows (n t : ℕ) : Rows n →ₗ[ℚ] Rows t where
  toFun q v := values q v.a v.b v.c (n-t+v.d)
  map_add' _ _ := funext fun _ => values_add _ _ _ _ _ _
  map_smul' _ _ := funext fun _ => values_smul _ _ _ _ _ _

theorem topRows_zero (u : t ≤ n) (z : topRows n t q = 0) (x y w d : ℕ)
    (h : n ≤ d+t) : values q x y w d = 0 := by
  by_contra bad
  have wt := (unbounded_box q _ _ _ _ bad).1
  let v : Quad t := ⟨x,y,w,d+t-n,by omega⟩
  have a := congrFun z v
  change values q x y w (n-t+(d+t-n)) = 0 at a
  exact bad (by rwa [show n-t+(d+t-n)=d by omega] at a)

theorem bounded_price (h : 9*r ≤ n) :
    finrank ℚ (boundedSpace n ((n+r)/3)) ≤ 3*(r+3).choose 3 := by
  let m := (n+r)/3
  change finrank ℚ (boundedSpace n m) ≤ _
  rcases le_or_gt (3*m) n with lo|lo
  · have z : boundedSpace n m = ⊥ := by
      apply eq_bot_iff.mpr
      intro x hx
      exact bounded_zero hx.1 hx.2 lo
    rw [z,finrank_bot]
    exact Nat.zero_le _
  let p := 3*m-n
  have a : p≤r := by unfold p m; omega
  refine (bounded_dim (n:=n) (m:=m) (p:=p) (by unfold p; omega) (by omega)).trans ?_
  have w := Nat.mul_le_mul (Nat.mul_le_mul (Nat.add_le_add_right a 1)
    (Nat.add_le_add_right a 2)) (Nat.add_le_add_right a 3)
  have := quad_count p
  have := quad_count r
  omega

def lowProject (n r : ℕ) : Rows n →ₗ[ℚ] boundedSpace n ((n+r)/3) :=
  (boundedSpace n ((n+r)/3)).subtype.leftInverse

theorem lowProject_zero (p : Peaks q A B C D) (w : SeparateRead q)
    (z : lowProject n r q = 0) : n+r < 3*D := by
  by_contra! bad
  have b : q ∈ boundedSpace n ((n+r)/3) := by
    refine ⟨w.eqn,?_⟩
    intro v hv
    have := p.top v hv
    have := p.caps w.eqn
    have := w.last p
    omega
  have x : (⟨q,b⟩ : boundedSpace n ((n+r)/3))=0 :=
    (leftInverse_apply_of_inj (boundedSpace n ((n+r)/3)).ker_subtype ⟨q,b⟩).symm.trans z
  obtain ⟨v,hv,_⟩ := p.last
  exact hv (congrFun (congrArg Subtype.val x) v)

#print axioms TasakaFour.Column.Curvature.topRows_zero
#print axioms TasakaFour.Column.Curvature.bounded_price
#print axioms TasakaFour.Column.Curvature.lowProject_zero
end
end TasakaFour.Column.Curvature
