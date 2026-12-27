import FourWallBounds

/-! A signed difference for the perimeter normalization. A single
application also works with any other envelope satisfying the six bounds. -/
namespace TasakaFour.EvenRows.Graph.EdgeOrder
noncomputable section
open Finset BrownThree
variable {f g : Tri}

namespace Probe

namespace Perimeter
open Drift
variable {B H M : ℝ} {m : ℕ}

variable {b c d : ℝ}

theorem combine (h : Leader f) (l : b ≤ c)
    (i : ‖eight f b 0 0 c d‖ ≤ 8*b*B) (j : ‖eight f c 0 0 b d‖ ≤ 8*c*B)
    (u : ‖eight f b 0 b c d‖ ≤ 8*b*B) (v : ‖eight f c 0 b c d‖ ≤ 8*c*B)
    (w : ‖rest f b c b d‖ ≤ (2*b+6*c)*B) (x : ‖rest f b c c d‖ ≤ (2*b+6*c)*B) :
    (c-b)*‖f (b+c) c (-d) - f (b+c) b (-d)‖ ≤ (10*b+14*c)*B := by
  have e := congrArg norm (pair h b c d)
  rw [norm_mul,norm_mul,show ‖(2:ℂ)‖ = 2 by norm_num,← Complex.ofReal_sub,
    Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr l)] at e
  have s := e.le.trans (six _ _ _ _ _ _)
  linarith only [i,j,u,v,w,x,s]

theorem jump (h : Leader f) (z : Envelope f H B) (a : 0 ≤ b) (l : b ≤ c)
    (u : 0 ≤ d) (i : 2*c+b ≤ H) (j : 2*c+d ≤ H) :
    (c-b)*‖f (b+c) c (-d) - f (b+c) b (-d)‖ ≤ (10*b+14*c)*B := by
  have q := a.trans l
  have t := le_refl c
  have r := le_refl b
  have p := le_refl (0:ℝ)
  refine combine h l ?_ ?_ (eight_le z a l u i j a l a r q t)
    (eight_le z a l u i j q t a r q t) (rest_le z a l u i j a l) (rest_le z a l u i j q t)
  · simpa only [Complex.ofReal_zero] using eight_le z a l u i j a l p a q t
  simpa only [Complex.ofReal_zero] using eight_le z a l u i j q t p a a l

theorem coarse (h : Leader f) (z : Envelope f H B) (a : 0 ≤ b) (l : b ≤ c)
    (u : 0 ≤ d) (i : 2*c+b ≤ H) (j : 2*c+d ≤ H) (v : 2*b+c+d ≤ H) :
    (c-b)*‖f (b+c) c (-d)‖ ≤ (9*b+15*c)*B := by
  have e := jump h z a l u i j
  have w := z (b+c) b (-d) (by
    apply fit <;> rw [abs_of_nonneg (add_nonneg a (a.trans l))] <;> linarith)
  push_cast at w
  have y := (norm_le_norm_sub_add (f (b+c) c (-d)) (f (b+c) b (-d))).trans
    (add_le_add le_rfl w)
  linarith only [e,mul_le_mul_of_nonneg_left y (sub_nonneg.mpr l)]

theorem contract (h : Leader f) (p : Scale m f) (z : Peak f M)
    (a : 0 ≤ b) (l : b ≤ c) (u : 0 ≤ d) (hp : 0 < H)
    (i : 2*c+b ≤ H) (j : 2*c+d ≤ H) (v : 2*b+c+d ≤ H) :
    (c-b)*‖f (b+c) c (-d)‖ ≤ (9*b+15*c)*H^m*M := by
  rw [mul_assoc (9*b+15*c)]
  exact coarse h (dilate p z.bound hp) a l u i j v

theorem eventually_small (a : 0 < b) (l : b < c) (u : 0 < d) :
    ∃ N : ℕ, ∀ m ≥ N, ∀ (f : Tri) (M : ℝ), Leader f → Scale m f → Peak f M →
      ‖f (b+c) c (-d)‖ < (b+2*c+d)^m*M := by
  let R := max (2*c+b) (max (2*c+d) (2*b+c+d))
  let L := b+2*c+d
  have i : 2*c+b ≤ R := le_max_left _ _
  have j : 2*c+d ≤ R := (le_max_left _ _).trans (le_max_right _ _)
  have v : 2*b+c+d ≤ R := (le_max_right _ _).trans (le_max_right _ _)
  have t : 0 < R := by linarith
  have y : R < L := by
    simp only [R,L,max_lt_iff]
    exact ⟨by linarith,by linarith,by linarith⟩
  have w := t.trans y
  have q : 0 < 9*b+15*c := by linarith
  have z := tendsto_pow_atTop_nhds_zero_of_lt_one (div_nonneg t.le w.le)
    (by rwa [div_lt_one w] : R/L < 1)
  obtain ⟨N,hN⟩ := Filter.eventually_atTop.1 (z.eventually
    (gt_mem_nhds (div_pos (sub_pos.mpr l) q)))
  refine ⟨N,?_⟩
  intro m hm f M h p e
  have x := hN m hm
  rw [div_pow,div_lt_div_iff₀ (by positivity) q] at x
  have g := contract h p e a.le l.le u.le t i j v
  apply lt_of_mul_lt_mul_left _ (sub_nonneg.mpr l.le)
  linarith only [g,mul_lt_mul_of_pos_right x e.positive]

#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.Perimeter.jump
#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.Perimeter.contract
#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.Perimeter.eventually_small
end Perimeter
end Probe

end
end TasakaFour.EvenRows.Graph.EdgeOrder
