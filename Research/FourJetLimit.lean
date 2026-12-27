import FourJetRays
import FourJetModel

/-! Exact limitation of the sixteen readings together with pairing and selected contraction tests. The examples violate the full six-term equation. -/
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
variable {A B : Coeff}

theorem pass_congr (v : Pass n A)
    (e : ∀ i j, i+j < 8 → i+3*j ≤ n+9 → B i j = A i j) : Pass n B := by
  intro l b
  rw [← v l b]
  unfold reading
  apply sum_congr rfl
  intro i u
  apply sum_congr rfl
  intro j t
  simp only [mem_range] at u t
  rcases lt_or_ge (i+j) 8 with a|a
  · rw [e _ _ a (by omega)]
  rw [vanishing (by omega : i+3*j ≤ n+9) a,zero_mul,zero_mul]

theorem fit_pattern (d : 24 ≤ n+9) :
    ∃ B, Pass n B ∧ B 0 0 = 1 ∧ B 1 2 ≠ 0 ∧ Pattern (series (n+9) B) := by
  obtain ⟨A,v,u,b,_⟩ := free12 n
  obtain ⟨B,e,r,t⟩ := adjust (m:=8) (k:=n+9) rays_sep d
    (by rw [show rays.length = 5 by rfl]; omega) A values
  refine ⟨B,pass_congr v e,?_,?_,⟨r,t⟩⟩
  · rw [e 0 0 (by decide) (by omega),u]
  rw [e 1 2 (by decide) (by omega)]
  exact b

def Window (k : ℕ) (g : Tri) : Prop :=
  ∀ l < 16, extract (2*(k-9)+order l) (fun d => test (dress g) 1 (point l) d) = 0

theorem window_iff (n : ℕ) (A : Coeff) : Window (n+9) (series (n+9) A) ↔ Pass n A := by
  unfold Window Pass
  rw [Nat.add_sub_cancel]
  have a : (scale:ℂ) ≠ 0 := by norm_num [scale]
  simp only [reading_coeff,mul_eq_zero,or_iff_right a]

structure PartialTests (k : ℕ) (g : Tri) : Prop where
  grade : Grade k g
  window : Window k g
  pair : ∀ b c, g (b+c) b c = g (b-c) b (-c)
  sign : 3*g 3 4 (-1) + g 1 3 (-2) = 0
  wide : ¬Thin k g
  joint : ∃ M, Maximum g M ∧ JointSmall g M ∧ ArcSmall g M ∧ ArcTest k g M

theorem insufficient (d : 24 ≤ k) :
    ∃ g, PartialTests k g ∧ entry g 0 0 = 1 ∧ entry g 0 1 ≠ entry g 1 0 ∧ ¬Residue g := by
  obtain ⟨n,r⟩ := Nat.exists_eq_add_of_le (show 9 ≤ k by omega)
  rw [add_comm] at r
  subst k
  obtain ⟨A,v,u,b,t⟩ := fit_pattern d
  have p := series_grade (n+9) A
  have a : entry (series (n+9) A) 0 0 = 1 := (constant_read _ _).trans u
  have ne : series (n+9) A ≠ 0 := by
    intro z
    rw [z,entry_zero] at a
    exact zero_ne_one a
  have w := differs12 (by omega : 7 ≤ n+9) b
  obtain ⟨M,q⟩ := cube_max (show Scale (2*(n+9)) (series (n+9) A) from p.scale) p.poly ne
  obtain ⟨j,l⟩ := ray_joint t p q.1
  exact ⟨_,⟨p,(window_iff _ _).mpr v,ridge_pair t,ray_sign t,w,
    ⟨M,q,j,l,local_model p w (ridge_origin t p) q⟩⟩,a,pass_unequal v u,fail_balance t p⟩

theorem solution_tests (p : Grade k g) (h : Residue g) (d : 24 ≤ k) (ne : g ≠ 0) :
    PartialTests k g := by
  obtain ⟨M,q,j,l⟩ := Network.joint p h (by omega) ne
  refine ⟨p,?_,h.ridge,Network.reverse p h,fun t => ne (no_thin p h t),
    ⟨M,q,j,l,local_bend p h ne q⟩⟩
  intro a _
  have v : (fun y => test (dress g) 1 (point a) y) = 0 := by
    funext y
    rw [test_eq,h.sum,mul_zero]
    rfl
  rw [v,map_zero]

theorem no_partial_implication (d : 24 ≤ k) :
    ¬∀ g, PartialTests k g → entry g 0 1 = entry g 1 0 := by
  obtain ⟨g,u,_,v,_⟩ := insufficient d
  exact fun e => v (e g u)

#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.Elimination.Layer.Jet.pass_congr
#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.Elimination.Layer.Jet.fit_pattern
#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.Elimination.Layer.Jet.window_iff
#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.Elimination.Layer.Jet.insufficient
#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.Elimination.Layer.Jet.solution_tests
#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.Elimination.Layer.Jet.no_partial_implication
end Jet
end Layer
end Elimination
end Probe

end
end TasakaFour.EvenRows.Graph.EdgeOrder
