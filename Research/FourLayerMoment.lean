import FourLayerSwap

/-! The quadratic coefficient of the normal equation is the first
moment of the layer. It supplies a scalar pivot in every positive layer. -/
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

theorem tangent (p : Grade k g) (h : Residue g) (l : m ≤ k) (u : Before k m g) :
    extract 1 (fun d => skewBand g m 1 (1+d)) = 0 := by
  obtain ⟨F,b,e⟩ := (laws p h l u).1.2.1
  let A := fun d => skewBand g m 1 (1+d)
  have a : Biform (fun d _ => A d) :=
    fun {_ _} d _ => skew_poly g m (.cn 1) ((Poly.cn 1).add d)
  have v : Poly1 A := a.line 0
  have w : (fun d => 2*(d^3*A d)+6*(d^2*A d)+4*(d^1*A d)) =
      (fun d => d^4*F d 1) := by
    funext d
    rw [← e,normal,pair_formula,rim]
    dsimp only [A]
    ring
  have y := congrArg (extract 2) w
  have z : extract 0 A = 0 := by rw [extract_zero v]; simp [A,skewBand]
  rw [read_plus,read_plus,read_mul,read_mul,read_mul,extract_low v (by decide : 2 < 3),
    extract_shift v 2 0,extract_shift v 1 1,z,extract_low (b.line 1) (by decide : 2 < 4)] at y
  change extract 1 A = 0
  linear_combination y/4

theorem slope_at_one (n : ℕ) (c : ℂ) :
    extract 1 (fun x => (1+x)^n*c) = (n:ℂ)*c := by
  have e : (fun x : ℂ => (1+x)^n*c) = fun x => c*(1+x)^n := by
    funext x
    ring
  have d : (fun x : ℂ => (1+x)^n) = fun x => ((1+Polynomial.X)^n).eval x := by
    funext x
    simp
  rw [e,read_mul,d,extract_eval,coeff_one_add_X_pow,Nat.choose_one_right,mul_comm]

def moment (g : Tri) (m : ℕ) :=
  ∑ i ∈ range (m+1), (((m-i:ℕ):ℂ)-(i:ℂ))*entry g i (m-i)

theorem balance_moment (p : Grade k g) (h : Residue g) (l : m ≤ k)
    (u : Before k m g) : moment g m = 0 := by
  have e : (fun d => skewBand g m 1 (1+d)) =
      ∑ i ∈ range (m+1), (fun d : ℂ =>
        (1+d)^(2*(m-i))*entry g i (m-i) - (1+d)^(2*i)*entry g i (m-i)) := by
    funext d
    simp only [skewBand,band,Finset.sum_apply,one_pow,one_mul,mul_one,sum_sub_distrib]
  have b := tangent p h l u
  rw [e,map_sum] at b
  apply mul_left_cancel₀ (by norm_num : (2:ℂ) ≠ 0)
  rw [moment,mul_sum,mul_zero,← b]
  apply sum_congr rfl
  intro i _
  rw [read_minus,slope_at_one,slope_at_one,Nat.cast_mul,Nat.cast_mul,Nat.cast_ofNat]
  ring

theorem pivot (p : Grade k g) (h : Residue g) (l : m ≤ k) (u : Before k m g)
    (a : i ≤ m) (b : m-i ≠ i)
    (v : ∀ j, j ≤ m → j ≠ i → j ≠ m-j → entry g j (m-j) = 0) :
    entry g i (m-i) = 0 := by
  have z := balance_moment p h l u
  unfold moment at z
  rw [sum_eq_single_of_mem i (mem_range.mpr (by omega))] at z
  · exact (mul_eq_zero.mp z).resolve_left (sub_ne_zero.mpr (by exact_mod_cast b))
  intro j w q
  rw [mem_range] at w
  by_cases c : j = m-j
  · rw [← c,sub_self,zero_mul]
  rw [v _ (by omega) q c,mul_zero]

#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.Elimination.Layer.pivot
#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.Elimination.Layer.tangent
#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.Elimination.Layer.balance_moment
end Layer
end Elimination
end Probe

end
end TasakaFour.EvenRows.Graph.EdgeOrder
