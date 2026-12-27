import FourWallRecovery

/-! An open rectangle next to the coincident pair. Its response is
injective for vanishing and has an exponentially small upper bound
relative to the same wall maximum. -/
namespace TasakaFour.EvenRows.Graph.EdgeOrder
noncomputable section
open Finset BrownThree
variable {f g : Tri}

namespace Probe

namespace Wall
open Drift
variable {B H M : ℝ} {m : ℕ}
variable {b c r L : ℝ}

theorem patch_lower (z : Envelope f 40 B) {d u : ℝ}
    (j : u ≤ 1/16) (v : d ≤ 49/16) :
    Lower f (1-u) (1+u) d B := by
  intro t x y a b c
  apply z
  have q := abs_nonneg x
  have w := abs_nonneg y
  rw [fits]
  exact ⟨by linarith,by linarith,by linarith⟩

theorem response_from_lower {d u : ℝ} (e : Lower f (1-u) (1+u) d B)
    (i : 0 ≤ u) (j : u ≤ 1/16) (q : 0 ≤ d) :
    ‖response f d u‖ ≤ 48*B := by
  have a : 0 ≤ 1-u := by linarith
  have b : 1-u ≤ 1+u := by linarith
  have c := a.trans b
  have m := eight_lower e q a b le_rfl a c le_rfl
  have n := eight_lower e q c le_rfl le_rfl a a b
  have x := eight_lower e q a b a le_rfl c le_rfl
  have y := eight_lower e q c le_rfl a le_rfl c le_rfl
  have s : |(-2:ℝ)*u| ≤ 1+u := abs_le.mpr (by constructor <;> linarith)
  have g := four_lower e q s le_rfl a a b
  have k := four_lower e q s le_rfl a c le_rfl
  push_cast at m n x y g k
  unfold response
  refine (six _ _ _ _ _ _).trans ?_
  rw [norm_mul,norm_mul,show ‖(2:ℂ)‖ = 2 by norm_num]
  linarith only [m,n,x,y,g,k]

theorem small_response (z : Envelope f 40 B) {d u : ℝ}
    (i : 0 ≤ u) (j : u ≤ 1/16) (l : 3 ≤ d) (v : d ≤ 49/16) :
    ‖response f d u‖ ≤ 48*B :=
  response_from_lower (patch_lower z j v) i j (by linarith)

theorem center_bound (p : Scale m f) (z : Peak f M) (w : 63 ≤ m) {d u : ℝ}
    (i : 0 ≤ u) (j : u ≤ 1/16) (l : 3 ≤ d) (v : d ≤ 49/16) :
    ‖response f d u‖ < 48^m*M/2000 := by
  have y := small_response (dilate p z.bound (by norm_num : (0:ℝ) < 40)) i j l v
  have t : (40/48:ℝ)^m < 1/96000 :=
    (pow_le_pow_of_le_one (by norm_num) (by norm_num) w).trans_lt (by norm_num)
  rw [div_pow,div_lt_iff₀ (by positivity)] at t
  linarith only [y,mul_lt_mul_of_pos_right t z.positive]

theorem center_value (h : Leader f)
    (e : ∀ i, extract (2*i+2) (response f 3) = 0) : f 2 1 (-3) = 0 := by
  have a := trace_zero h.frame (symmetric h e) 1
  have b := h.frame.diff 3 1
  norm_num at b
  rw [trace,h.frame.anti 2 3 1,b,neg_zero,zero_add] at a
  exact a

theorem local_signal (h : Leader f) (p : Scale m f) (z : Peak f M) (w : 63 ≤ m)
    (ne : f ≠ 0) {ε : ℝ} (a : 0 < ε) (b : ε ≤ 1/16) :
    ∃ u ∈ Set.Ioo (0:ℝ) ε, ∃ d ∈ Set.Ioo (3:ℝ) (3+ε),
      0 < ‖response f d u‖ ∧ ‖response f d u‖ < 48^m*M/2000 := by
  by_contra! r
  apply ne
  apply recover_open h p a (show (3:ℝ) < 3+ε by linarith)
  intro u hu d hd
  by_contra v
  have t := r u hu d hd (norm_pos_iff.mpr v)
  exact (not_lt.mpr t) (center_bound p z w hu.1.le (hu.2.le.trans b)
    hd.1.le (by linarith only [hd.2,b]))

#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.Wall.small_response
#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.Wall.center_bound
#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.Wall.center_value
#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.Wall.local_signal
end Wall
end Probe

end
end TasakaFour.EvenRows.Graph.EdgeOrder
