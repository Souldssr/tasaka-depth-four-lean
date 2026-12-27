import FourEndBands

/-! # A simultaneous restriction on the last maximum of the same witness -/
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

def BothFit (n r t : ℕ) : Prop :=
  9*r ≤ n ∧ t ≤ n ∧
  jointPrice n + 1 + 3*(r+3).choose 3 + (t+3).choose 3 ≤ Fintype.card (Grid n)

theorem end_bands_failure (fit : BothFit n r t) (bad : ¬ TasakaSpec.IsomorphismAt (2*n+12)) :
    ∃ (q : Rows n) (A B C D : ℕ), SeparateWitness q ∧ Peaks q A B C D ∧
      n+r < 3*D ∧ D+t < n := by
  let S := boundedSpace n ((n+r)/3)
  obtain ⟨hr,ht,cost⟩ := fit
  by_contra! h
  apply bad
  obtain ⟨l,hl⟩ : ∃ l : (JointData n × ℚ × S × Rows t) →ₗ[ℚ] (Grid n → ℚ),
      Function.Injective l := by
    apply finrank_le_iff_exists_linearMap.mp
    rw [finrank_prod,joint_dim,finrank_prod,finrank_self,finrank_prod,finrank_pi,
      card_Quad,finrank_pi]
    have e : finrank ℚ S ≤ 3*(r+3).choose 3 := bounded_price hr
    omega
  let x := (separate n).prod ((edgePoint n).prod ((lowProject n r).prod (topRows n t)))
  apply grid_sufficient (l.comp x)
  intro q hz sym p z
  have pair : (separate n q,edgePoint n q,lowProject n r q,topRows n t q) = (0,0,0,0) :=
    hl (z.trans (map_zero l).symm)
  have j : separate n q = 0 := congrArg Prod.fst pair
  have s (m : ℕ) (u : m ≤ n) := (two_share n m).choose_spec q
    (congrFun j ⟨m,by omega⟩)
  have u : edgePoint n q = 0 := congrArg (fun a => a.2.1) pair
  have v : lowProject n r q = 0 := congrArg (fun a => a.2.2.1) pair
  have y : topRows n t q = 0 := congrArg (fun a => a.2.2.2) pair
  have w : SeparateRead q := ⟨hz,sym,s,edge_zero u,topRows_zero ht y 0 0 0 n (by omega)⟩
  by_contra live
  obtain ⟨a,b,c,d,e⟩ := has_peaks (q:=q) (fun g => live (by
    intro i j k l
    simp [g,bracket,frontComm,backComm,values]))
  have upper : d+t<n := by
    obtain ⟨i,ne,hi⟩ := e.last
    by_contra! no
    exact ne ((values_at q i).symm.trans (topRows_zero ht y _ _ _ _ (by omega)))
  have := h q a b c d ⟨w,p,live⟩ e (lowProject_zero e w v)
  omega

#print axioms TasakaFour.Column.Curvature.end_bands_failure
end
end TasakaFour.Column.Curvature
