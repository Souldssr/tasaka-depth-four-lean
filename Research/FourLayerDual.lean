import FourLayerOrder
import FourLayerSwap

/-! Apply interpolation to a single leading layer in either orientation.
Higher layers need not have either of the two divisibilities. -/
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

variable {v : ℕ → ℂ}

theorem fan_bound (z : ∀ t x, equation (crest m v) t x = 0)
    (u : ∀ i ≤ m, 4*i ≤ 3*m+7 → v i = 0) (i : ℕ) (l : i ≤ m) : v i = 0 := by
  by_cases w : 4*m ≤ 3*m+7
  · exact u i l (by omega)
  let a := (3*m+7)/4+1
  have e : ∀ i < a, v i = 0 := fun j b => u j (by unfold a at b; omega)
    (by unfold a at b; omega)
  have p : Biform (fan m v) :=
    form_sum (fun j t x => t^(2*j)*x^(2*(m-j))*v j)
      (fun _ {_ _} t x => ((t.pow _).mul (x.pow _)).mul (.cn _)) _
  have b := binary_gap (strip_lines e) (strip_eq e) z (crest_odd m v) (by unfold a; omega)
  have f : fan m v 2 = 0 := by
    funext x
    have c : Biform (fun y _ => y*rim 2 y) :=
      fun {_ _} t _ => t.mul ((((Poly.cn (-2)).mul t).mul (.cn 2)).mul
        ((Poly.cn ((2:ℂ)^2)).sub (t.pow 2)))
    refine Poly.cancel (c (.var 0) (.cn 0)) (p (.cn 2) (.var 0)) ![1,0,0,0] ?_ ?_ ![x,0,0,0]
    · change 1*rim 2 1 ≠ 0
      norm_num [rim]
    intro r
    change r 0 * rim 2 (r 0) * fan m v 2 (r 0) = 0
    rw [mul_assoc]
    exact b (r 0)
  have j := fan_read v l
  rw [f,map_zero] at j
  exact (mul_eq_zero.mp j.symm).resolve_left (pow_ne_zero _ (by norm_num))

theorem t_bound (p : Grade k g) (h : Residue g) (l : m ≤ k) (u : Before k m g)
    (w : ∀ i ≤ m, 4*i ≤ 3*m+7 → entry g i (m-i) = 0) :
    ∀ i ≤ m, entry g i (m-i) = 0 :=
  fan_bound (v:=fun i => entry g i (m-i)) (laws p h l u).2 w

theorem reverse_crest (g : Tri) (m : ℕ) :
    crest m (fun i => -entry g (m-i) i) = (fun t x => leadBand m g x t) := by
  funext t x
  have b : fan m (fun i => -entry g (m-i) i) t x = -band m g x t := by
    rw [fan,band,← sum_neg_distrib]
    conv_rhs => rw [← sum_range_reflect _ (m+1)]
    apply sum_congr rfl
    intro i h
    rw [mem_range] at h
    simp only [Nat.add_sub_cancel,show m-(m-i)=i by omega]
    ring
  rw [crest,leadBand,b,rim,rim]
  ring

theorem x_bound (p : Grade k g) (h : Residue g) (u : Before k m g)
    (w : ∀ j ≤ m, 4*j ≤ 3*m+7 → entry g (m-j) j = 0) (j : ℕ) (d : j ≤ m) :
    entry g (m-j) j = 0 := by
  have z : ∀ t x, equation (crest m (fun i => -entry g (m-i) i)) t x = 0 := by
    rw [reverse_crest]
    have v := filtered p u
    have y : Leader (dress g) := (leader_quotient _).mpr ⟨g,h,rfl⟩
    by_cases a : leadBand m g = 0
    · simp [a,equation,mix]
    have o : Top (dress g) (2*(k-m)+8+1) := by
      constructor
      · by_contra! b
        apply a
        rw [← identify v]
        exact funext fun t => funext fun x => b t x
      intro t x i d
      exact (dressed_head v t x).1.zeroAbove d
    have e : Even (2*(k-m)+8) := ⟨k-m+4,by omega⟩
    have b := transpose_eq y e o
    rwa [show 2*(k-m)+8+1 = 2*(k-m)+9 by omega,identify v] at b
  have e := fan_bound z (fun i a b => by rw [w _ a b,neg_zero]) j d
  exact neg_eq_zero.mp e

#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.Elimination.Layer.fan_bound
#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.Elimination.Layer.t_bound
#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.Elimination.Layer.x_bound
end Layer
end Elimination
end Probe

end
end TasakaFour.EvenRows.Graph.EdgeOrder
