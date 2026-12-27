import FourJetInterpolate

/-! A prescribed pattern on five rays passes the four simultaneous contraction bounds and the entire paired arc but violates a signed identity from the six-term equation. -/
namespace TasakaFour.EvenRows.Graph.EdgeOrder
noncomputable section
open Finset BrownThree Polynomial
variable {f g : Tri}

namespace Probe
namespace Elimination
open Drift
variable {q r m j : ℕ}

namespace Layer
variable {k n a b i : ℕ}

namespace Jet

open Network

def rays : List Spot := [(2,4,-1),(4,3,-2),(2,5,-1),(3,4,-2),(1,4,-2)]

theorem rays_sep : Separate rays := by
  norm_num [rays,Separate,atPt,barrier,line]

def values (p : Spot) : ℂ := if p.1=1 then 1 else 0

structure Pattern (g : Tri) : Prop where
  ridge : ∀ x y, g (x+y) x y = 0
  ray : ∀ p ∈ rays, atPt g p = values p

theorem ridge_pair (v : Pattern g) (b c : ℂ) : g (b+c) b c = g (b-c) b (-c) := by
  rw [v.ridge,sub_eq_add_neg,v.ridge]

theorem ridge_origin (v : Pattern g) (p : Grade k g) : g 2 1 0 = 0 := by
  have u : g 2 1 0 = g (1+1) 1 1 := Network.equal p (by norm_num) (by norm_num) (by norm_num)
  rw [u,v.ridge]

theorem ray_values (v : Pattern g) :
    g 2 4 (-1) = 0 ∧ g 4 3 (-2) = 0 ∧ g 2 5 (-1) = 0 ∧
    g 3 4 (-2) = 0 ∧ g 1 4 (-2) = 1 := by
  have u := v.ray
  norm_num [rays,atPt,values] at u
  exact u

theorem ray_sign (v : Pattern g) : 3*g 3 4 (-1) + g 1 3 (-2) = 0 := by
  have a := v.ridge 4 (-1)
  have b := v.ridge 3 (-2)
  norm_num at a b
  rw [a,b,mul_zero,add_zero]

theorem fail_balance (v : Pattern g) (p : Grade k g) : ¬Residue g := by
  intro h
  obtain ⟨_,_,c,d,e⟩ := ray_values v
  have a := v.ridge 3 (-1)
  have b := v.ridge 3 (-2)
  norm_num at a b
  have u := fourth p h
  norm_num [a,b,c,d,e] at u

theorem ray_joint (v : Pattern g) (p : Grade k g) {M : ℝ} (h : 0 < M) :
    JointSmall g M ∧ ArcSmall g M := by
  obtain ⟨a,b,c,_⟩ := ray_values v
  have d := v.ridge 4 (-1)
  norm_num at d
  have scale0 (u t x y : ℂ) (r : g t x y = 0) : g (u*t) (u*x) (u*y) = 0 := by
    rw [p.scale,r,mul_zero]
  have e := scale0 (1/4) _ _ _ a
  have f := scale0 (1/4) _ _ _ d
  have q := scale0 (1/4) _ _ _ b
  have r := scale0 (1/5) _ _ _ c
  norm_num at e f q r
  constructor
  · norm_num [JointSmall,e,f,q,r]
    positivity
  intro s _ _
  have w : g 1 (1-2*s) (-s) = g ((1-s)+s) (1-s) s := by
    apply Network.equal p <;> ring
  rw [w,v.ridge,norm_zero]
  positivity

#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.Elimination.Layer.Jet.rays_sep
#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.Elimination.Layer.Jet.ridge_pair
#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.Elimination.Layer.Jet.ridge_origin
#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.Elimination.Layer.Jet.ray_sign
#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.Elimination.Layer.Jet.fail_balance
#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.Elimination.Layer.Jet.ray_joint
end Jet
end Layer
end Elimination
end Probe

end
end TasakaFour.EvenRows.Graph.EdgeOrder
