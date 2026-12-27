import FourJointArc
import FourJointSector
import FourJointLadder
import FourJointSign

/-! Joint constraints on a homogeneous solution. The two maxima do
not refer to the same function. One is for the quotient, and one is
for that quotient multiplied by the forced factors. -/
namespace TasakaFour.EvenRows.Graph.EdgeOrder
noncomputable section
open Finset BrownThree
variable {f g : Tri}

namespace Probe

open Drift Network

structure Restrictions (k : ℕ) (g : Tri) (M B : ℝ) : Prop where
  quotient : Maximum g M
  original : Maximum (dress g) B
  small : JointSmall g M
  arc : ArcSmall g M
  sign : 3*g 3 4 (-1) + g 1 3 (-2) = 0
  face : ∀ b c : ℝ, 1/10 ≤ b → 1/10 ≤ c-b → b+c ≤ 9/10 →
    ‖dress g c (c-b) (-1)‖ < B
  steps : ∀ (r H : ℝ), 0 < r → 1-r ≤ H → 0 < H → H ≤ 1 →
    ∀ n : ℕ, 1 ≤ n → (2*(n:ℝ)-1)*r ≤ H →
      ‖dress g ((n:ℂ)*r) r (-1)‖ ≤ (11*(n:ℝ)+4) * H^(2*k+13) * B

theorem restrict_all {k : ℕ} (p : Grade k g) (h : Residue g) (ne : g ≠ 0) (l : 18 ≤ k) :
    ∃ M B, Restrictions k g M B := by
  obtain ⟨M,z,q,c⟩ := Network.joint p h l ne
  have a := dressed_scale p
  have b : Leader (dress g) := (leader_quotient _).mpr ⟨g,h,rfl⟩
  have nz : dress g ≠ 0 := by
    intro w
    apply ne
    funext t x y
    exact cancel_shell p.poly (fun u v s => by change dress g u v s = 0; rw [w]; rfl) t x y
  obtain ⟨B,u⟩ := cube_max a b.poly nz
  exact ⟨M,B,z,u,q,c,Network.reverse p h,
    fun _ _ x y w => sector b a u (by omega) x y w,
    fun _ _ pos first hp small n hn e => progress b a u pos first hp small n hn e⟩

theorem six_points {k : ℕ} (l : 18 ≤ k) {M B : ℝ} (w : Restrictions k g M B)
    (n : ℕ) (pos : 1 ≤ n) (bound : n ≤ 6) :
    ‖dress g (1/2) (1/(2*(n:ℂ))) (-1)‖ < B := by
  have b : 0 < (n:ℝ) := by positivity
  have a := w.steps (1/(2*(n:ℝ))) (1-1/(2*(n:ℝ))) (by positivity) le_rfl
    (by have : 1 ≤ (n:ℝ) := by exact_mod_cast pos
        rw [sub_pos,div_lt_iff₀ (by positivity : 0 < 2*(n:ℝ))]; linarith)
    (by exact sub_le_self _ (by positivity)) n pos (by
      rw [show (2*(n:ℝ)-1)*(1/(2*n)) = 1-1/(2*n) by field_simp])
  push_cast at a
  have nz : (n:ℂ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  rw [show (n:ℂ)*(1/(2*n)) = 1/2 by field_simp] at a
  have u : 1-1/(2*(n:ℝ)) ≤ 11/12 := by
    have j : (n:ℝ) ≤ 6 := by exact_mod_cast bound
    have v : 1/12 ≤ 1/(2*(n:ℝ)) := one_div_le_one_div_of_le (by positivity) (by linarith)
    linarith
  have y : 0 ≤ 1-1/(2*(n:ℝ)) := by
    have : 1 ≤ (n:ℝ) := by exact_mod_cast pos
    rw [sub_nonneg,div_le_iff₀ (by positivity : 0 < 2*(n:ℝ))]
    linarith
  have v : (1-1/(2*(n:ℝ)))^(2*k+13) ≤ (11/12:ℝ)^49 :=
    (pow_le_pow_left₀ y u _).trans (pow_le_pow_of_le_one (by norm_num)
      (by norm_num) (by omega))
  have j : (n:ℝ) ≤ 6 := by exact_mod_cast bound
  have i : (11*(n:ℝ)+4)*(1-1/(2*(n:ℝ)))^(2*k+13) < 1 :=
    lt_of_le_of_lt (mul_le_mul (by linarith : 11*(n:ℝ)+4 ≤ 70) v
      (pow_nonneg y _) (by norm_num)) (by norm_num)
  exact a.trans_lt (mul_lt_of_lt_one_left w.original.1 i)

#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.restrict_all
#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.six_points
end Probe

end
end TasakaFour.EvenRows.Graph.EdgeOrder
