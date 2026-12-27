import FourCrownObstruction

/-! Transfer to real points of the compact ellipsoid of energy 46. The
homogeneous part has a contraction decreasing exponentially with k. -/
namespace TasakaFour.EvenRows.Graph.EdgeOrder
noncomputable section
open Finset BrownThree
variable {f g : Tri}

namespace Probe

variable {k : ℕ}

def radius (t x y : ℝ) := t^2 + x^2 + y^2 + (x-y)^2

def rate (k : ℕ) : ℝ := (16*(39/46)^k + 5*(30/46)^k) / 27

theorem rate_small (l : 6 ≤ k) : rate k < 2344/10000 := by
  have a := pow_le_pow_of_le_one (by norm_num : (0:ℝ) ≤ 39/46) (by norm_num) l
  have b := pow_le_pow_of_le_one (by norm_num : (0:ℝ) ≤ 30/46) (by norm_num) l
  unfold rate
  linarith only [a,b]

theorem normalize (h : Grade k g) (t x y : ℝ) (w : 0 < radius t x y) :
    ∃ a b c : ℝ, radius a b c = 46 ∧
      ‖g t x y‖ = (radius t x y/46)^k * ‖g a b c‖ := by
  let u := Real.sqrt (radius t x y/46)
  have p : 0 < u := Real.sqrt_pos.2 (by linarith)
  have u2 : u^2 = radius t x y/46 := Real.sq_sqrt (by linarith)
  refine ⟨t/u,x/u,y/u,?_,?_⟩
  · have j : radius (t/u) (x/u) (y/u) = radius t x y/u^2 := by
      unfold radius
      rw [← sub_div]
      simp only [div_pow,← add_div]
    rw [j,u2]
    field_simp
  have a (s : ℝ) : (u:ℂ) * ((s/u:ℝ):ℂ) = s := by
    rw [← Complex.ofReal_mul,mul_div_cancel₀ _ p.ne']
  have q := congrArg norm (h.scale (u:ℂ) (t/u:ℝ) (x/u:ℝ) (y/u:ℝ))
  rw [a,a,a,norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_pos p,
    pow_mul,u2] at q
  exact q

theorem on_sphere (p : Grade k g) (h : Residue g) (z : g ≠ 0) :
    ∃ a b c : ℝ, radius a b c = 46 ∧ 0 < ‖g a b c‖ := by
  have v : ∃ i j l : ℕ, g i j l ≠ 0 := by
    by_contra! e
    apply z
    funext t x y
    apply (on_line p.poly var1 (cn1 x) (cn1 y)).naturals _ t
    intro i
    apply (on_line p.poly (cn1 i) var1 (cn1 y)).naturals _ x
    intro j
    exact (on_line p.poly (cn1 i) (cn1 j) var1).naturals (e i j) y
  obtain ⟨i,j,l,q⟩ := v
  have r : g (i:ℝ) (j:ℝ) (l:ℝ) ≠ 0 := by simpa using q
  have a : 0 < radius i j l := by
    unfold radius
    by_contra! u
    have eq : (i:ℝ) = 0 ∧ (j:ℝ) = 0 ∧ (l:ℝ) = 0 := by
      have b := sq_nonneg ((i:ℝ)-j)
      constructor
      · nlinarith [sq_nonneg (j:ℝ),sq_nonneg (l:ℝ)]
      constructor
      · nlinarith [sq_nonneg (i:ℝ),sq_nonneg (l:ℝ)]
      nlinarith [sq_nonneg (i:ℝ),sq_nonneg (j:ℝ)]
    apply r
    rw [eq.1,eq.2.1,eq.2.2,Complex.ofReal_zero,h.origin]
  obtain ⟨t,x,y,e,u⟩ := normalize p _ _ _ a
  refine ⟨t,x,y,e,?_⟩
  have b := norm_pos_iff.mpr r
  rw [u] at b
  exact pos_of_mul_pos_right b (by positivity)

theorem sphere_contraction (p : Grade k g) (h : Residue g) (z : g ≠ 0) :
    ∃ t x y : ℝ, radius t x y = 46 ∧ 0 < ‖g t x y‖ ∧
      ‖g 2 4 (-1)‖ ≤ rate k * ‖g t x y‖ := by
  obtain ⟨i,j,l,e,r⟩ := on_sphere p h z
  obtain ⟨a,b,c,u,f⟩ := normalize p 1 3 (-2) (by norm_num [radius])
  obtain ⟨d,s,v,w,q⟩ := normalize p 2 3 (-1) (by norm_num [radius])
  rw [show radius 1 3 (-2) = 39 by norm_num [radius]] at f
  rw [show radius 2 3 (-1) = 30 by norm_num [radius]] at q
  push_cast at f q
  have zero := (congrArg norm (eq_sub_of_add_eq h.sample_eq)).le.trans (norm_sub_le _ _)
  rw [norm_mul,norm_mul,norm_mul,f,q] at zero
  norm_num at zero
  let M := max ‖g i j l‖ (max ‖g a b c‖ ‖g d s v‖)
  have mp : 0 < M := lt_of_lt_of_le r (le_max_left _ _)
  have bd : ‖g 2 4 (-1)‖ ≤ rate k * M := by
    have ha : ‖g a b c‖ ≤ M := le_trans (le_max_left _ _) (le_max_right _ _)
    have hb : ‖g d s v‖ ≤ M := le_trans (le_max_right _ _) (le_max_right _ _)
    unfold rate
    linarith only [zero,mul_le_mul_of_nonneg_left ha (show 0 ≤ (39/46:ℝ)^k by positivity),
      mul_le_mul_of_nonneg_left hb (show 0 ≤ (30/46:ℝ)^k by positivity)]
  rcases max_choice ‖g i j l‖ (max ‖g a b c‖ ‖g d s v‖) with m|m
  · exact ⟨i,j,l,e,r,by rwa [show M = _ from m] at bd⟩
  rcases max_choice ‖g a b c‖ ‖g d s v‖ with b1|b2
  · rw [show M = _ from m.trans b1] at mp bd
    exact ⟨a,b,c,u,mp,bd⟩
  rw [show M = _ from m.trans b2] at mp bd
  exact ⟨d,s,v,w,mp,bd⟩

#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.rate_small
#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.sphere_contraction
end Probe

end
end TasakaFour.EvenRows.Graph.EdgeOrder
