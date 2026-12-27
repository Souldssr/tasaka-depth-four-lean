import FourReflectResponse

/-! A support inequality. The top coefficient of the last variable
has odd index. The preceding even coefficient detects it by reflection
in x/2, and the two translations rule it out above the stated line. -/
namespace TasakaFour.EvenRows.Graph.EdgeOrder
noncomputable section
open Finset BrownThree Polynomial
variable {f g : Tri}

namespace Probe
namespace Elimination
open Drift
variable {q r m j : ℕ}

theorem mid_zero (h : Leader f) (p : Poly3 g) (s : Scale r g) (v : j ≤ r)
    (e : ∀ t x y, f t x y = t^q*g t x y) (high : 3*(r-j)+3 < q) (x : ℂ) :
    midline f j x = 0 := by
  apply Wall.two_reflections (F:=midline f j) (mid_cap p s v e Cap.id).poly _ _ _ x
  · have w : Wall.trace f 0 = 0 := by
      funext d
      rw [Wall.trace,h.anti 2 d 0,h.frame.axis,h.anti 2 (-d) 0,h.frame.axis]
      simp
    rw [midline,w,map_zero]
  · intro a
    have w : Wall.trace f (-a) = Wall.trace f a := by
      funext d
      have y := h.flip 2 a (-d)
      rw [neg_neg] at y
      rw [Wall.trace,Wall.trace,y,h.flip,add_comm]
    rw [midline,midline,w]
  intro u
  by_cases y : u = 0
  · rw [y,add_zero,sub_zero]
  have z := front_zero h p s v e high u
  rw [front_eq h] at z
  exact sub_eq_zero.mp ((mul_eq_zero.mp z).resolve_left (mul_ne_zero (by norm_num) y))

theorem near_top (h : Frame f) {x : ℂ} (a : x ≠ 0)
    (z : extract (j+1) (f 2 x) ≠ 0) (v : ∀ i, j+1 < i → extract i (f 2 x) = 0) :
    midline f j x ≠ 0 := by
  have p := on_line h.poly (cn1 2) (cn1 x) var1
  have i := reflected_read (l:=f 2 x) p (m:=j+1) (fun k l => v k (by omega)) x
  have k := reflected_read (l:=f 2 x) p v x
  have u : (fun t => f 2 x (x-t)) = (-1:ℂ) • (f 2 x) := by
    funext t
    rw [h.mirror,Pi.smul_apply,smul_eq_mul,neg_one_mul]
  rw [u,map_smul,smul_eq_mul,neg_one_mul,v (j+1+1) (by omega),mul_zero,zero_mul,add_zero,
    pow_succ] at i
  have l : (-1:ℂ)^j = 1 := by
    apply mul_left_cancel₀ z
    linear_combination i
  rw [u,map_smul,smul_eq_mul,l,mul_one] at k
  intro y
  unfold midline Wall.trace at y
  rw [read_plus,opposite_read (l:=f 2 x) p,l,mul_one] at y
  have b : (j:ℂ)+1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero j
  apply mul_ne_zero (mul_ne_zero b z) a
  linear_combination -k - y

theorem width (h : Leader f) (p : Poly3 g) (s : Scale r g)
    (e : ∀ t x y, f t x y = t^q*g t x y) {x : ℂ} (w : extract j (f 2 x) ≠ 0) :
    q + 3*j ≤ 3*r + 6 := by
  have a : x ≠ 0 := by
    intro u
    apply w
    have v : f 2 x = 0 := by
      funext y
      rw [u,h.anti,h.frame.axis,neg_zero]
      rfl
    rw [v,map_zero]
  have cap : Cap r (f 2 x) := by
    have u := (line p s (Cap.const 1 2) (Cap.const 1 x) Cap.id).times (2^q)
    rwa [show f 2 x = fun y => 2^q*g 2 x y from funext (e 2 x)]
  obtain ⟨P,l,y⟩ := cap
  rw [funext y,extract_eval] at w
  have nz : P ≠ 0 := by intro b; simp [b] at w
  have d : j ≤ P.natDegree := le_of_not_gt (fun t => w (coeff_eq_zero_of_natDegree_lt t))
  have top : extract P.natDegree (f 2 x) ≠ 0 := by
    rw [funext y,extract_eval]
    exact leadingCoeff_ne_zero.mpr nz
  have z : ∀ i, P.natDegree < i → extract i (f 2 x) = 0 :=
    fun _ t => Cap.zeroAbove (show Cap P.natDegree (f 2 x) from ⟨P,le_rfl,y⟩) t
  cases eq : P.natDegree with
  | zero =>
    rw [eq,extract_zero (on_line h.poly (cn1 2) (cn1 x) var1),h.frame.axis] at top
    contradiction
  | succ m =>
    rw [eq] at top z
    by_contra! b
    exact near_top h.frame a top z (mid_zero h p s (by omega) e (by omega) x)

#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.Elimination.mid_zero
#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.Elimination.near_top
#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.Elimination.width
end Elimination
end Probe

end
end TasakaFour.EvenRows.Graph.EdgeOrder
