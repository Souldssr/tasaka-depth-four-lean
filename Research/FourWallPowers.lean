import FourWallContraction

/-! Uniform scalar estimates for a moving boundary layer. One block
is 63 degrees. The reciprocal estimate allows arbitrarily many blocks. -/
namespace TasakaFour.EvenRows.Graph.EdgeOrder
noncomputable section
open Finset BrownThree
variable {f g : Tri}

namespace Probe

namespace Wall
open Drift
variable {B H M : ℝ} {m : ℕ}
variable {b c r L : ℝ}

variable {n : ℕ}

theorem advance {x p q : ℝ} (u : 0 < L) (v : 0 ≤ L-x) (a : 0 ≤ x)
    (i : 0 < p) (j : 0 < q) (h : p*L ≤ q*(n:ℝ)*x) :
    ((L-x)/L)^n ≤ q/(q+p) := by
  let t := x/L
  have t0 : 0 ≤ t := div_nonneg a u.le
  have t1 : t ≤ 1 := (div_le_one u).mpr (by linarith)
  have eq : (L-x)/L = 1-t := by rw [sub_div,div_self u.ne']
  have y : p/q ≤ (n:ℝ)*t := by
    unfold t
    rw [← mul_div_assoc,div_le_div_iff₀ j u]
    linarith only [h]
  have b : 1+p/q ≤ (1+t)^n :=
    (add_le_add le_rfl y).trans (one_add_mul_le_pow (by linarith) n)
  have k := mul_le_mul_of_nonneg_left b (pow_nonneg (sub_nonneg.mpr t1) n)
  rw [← mul_pow] at k
  have d : (1-t)^n*(1+p/q) ≤ 1 :=
    k.trans (pow_le_one₀ (mul_nonneg (sub_nonneg.mpr t1) (by positivity)) (by nlinarith))
  rw [eq,le_div_iff₀ (by positivity)]
  have r := mul_le_mul_of_nonneg_right d j.le
  rw [mul_assoc,add_mul,div_mul_cancel₀ _ j.ne'] at r
  linarith only [r]

theorem blocks {x y : ℝ} (z : 0 ≤ x) (u : x ≤ 1) (j : x^n ≤ y) (v : 63*n ≤ m) :
    x^m ≤ y^63 := by
  apply (pow_le_pow_of_le_one z u v).trans
  rw [Nat.mul_comm,pow_mul]
  exact pow_le_pow_left₀ (pow_nonneg z _) j _

theorem absorb {q : ℝ} (a : 0 ≤ q) (l : q ≤ 1/2) (s : 1 ≤ n) :
    (n:ℝ)*q^n ≤ q := by
  induction n, s using Nat.le_induction with
  | base => simp
  | succ i hi ih =>
    have u : 1 ≤ (i:ℝ) := by exact_mod_cast hi
    have v : ((i:ℝ)+1)*q ≤ i := by
      linarith only [u,mul_le_mul_of_nonneg_left l (by positivity : 0 ≤ (i:ℝ)+1)]
    rw [Nat.cast_succ,pow_succ',← mul_assoc]
    exact (mul_le_mul_of_nonneg_right v (pow_nonneg a i)).trans ih

theorem fixed {x y : ℝ} (z : 0 ≤ x) (u : x ≤ y) (j : y ≤ 1) {i : ℕ} (v : i ≤ m) :
    x^m ≤ y^i :=
  (pow_le_pow_left₀ z u _).trans (pow_le_pow_of_le_one (z.trans u) j v)

theorem Sector.level (w : Sector b c r L) :
    24*(b+c) ≤ L ∧ L ≤ 24*(b+c)+4*(c-b) := by
  have i := w.pos
  have j := w.gap
  have v := w.side
  have a := w.top
  rcases w.order with ⟨x,y⟩|⟨x,y⟩
  · rw [x,branch (by linarith) (by linarith) (by linarith),max_eq_left
      (by linarith : 5-3*c ≤ 3*(c+1))] at a
    constructor <;> linarith
  rw [x,branch (by linarith) i.le (by linarith),max_eq_right
    (by linarith : 3*(b+1) ≤ 5-3*b)] at a
  constructor <;> linarith

#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.Wall.advance
#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.Wall.absorb
#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.Wall.Sector.level
end Wall
end Probe

end
end TasakaFour.EvenRows.Graph.EdgeOrder
