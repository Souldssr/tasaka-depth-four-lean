import FourWallIntervals

/-! At b=c the paired difference degenerates. Vary b and c in opposite
directions while keeping their sum equal to 2. The six remaining terms
sample only the first coordinates 1-u, 1+u and -2u. -/
namespace TasakaFour.EvenRows.Graph.EdgeOrder
noncomputable section
open Finset BrownThree
variable {f g : Tri}

namespace Probe

namespace Wall
open Drift
variable {B H M : ℝ} {m : ℕ}
variable {b c r L : ℝ}

def trace (f : Tri) (x d : ℂ) := f 2 x d + f 2 x (-d)

def response (f : Tri) (d u : ℂ) :=
  -(eight f (1-u) 0 0 (1+u) d) - eight f (1+u) 0 0 (1-u) d +
    eight f (1-u) 0 (1-u) (1+u) d - eight f (1+u) 0 (1-u) (1+u) d -
    2*four f (-2*u) 0 (1-u) d + 2*four f (-2*u) 0 (1+u) d

theorem center (h : Leader f) (d u : ℂ) :
    response f d u = 4*u*(trace f (1+u) d - trace f (1-u) d) := by
  have e (x : ℂ) : eight f (1-u) (1+u) 0 x d =
      2*four f (-2*u) 0 x d - 4*u*trace f x d := by
    rw [eight,show 1-u+(1+u) = 2 by ring,show 1-u-(1+u) = -2*u by ring]
    simp only [four,trace,add_zero,sub_zero]
    ring
  have a := test_eq f (1-u) (1+u) d
  rw [h.sum,mul_zero,test,e,e] at a
  unfold response
  linear_combination -a

theorem trace_poly (p : Poly3 f) (d : ℂ) :
    Poly1 (fun u => trace f (1+u) d) := by
  obtain ⟨a,i⟩ := on_line p (cn1 2) (shift1 1) (cn1 d)
  obtain ⟨b,j⟩ := on_line p (cn1 2) (shift1 1) (cn1 (-d))
  exact ⟨a+b,fun u => by rw [Polynomial.eval_add,← i,← j]; rfl⟩

theorem diff_poly (p : Poly3 f) (d : ℂ) :
    Poly1 (fun u => trace f (1+u) d - trace f (1-u) d) := by
  obtain ⟨q,e⟩ := trace_poly p d
  refine ⟨q - q.comp (-Polynomial.X),?_⟩
  intro u
  rw [Polynomial.eval_sub,Polynomial.eval_comp,Polynomial.eval_neg,Polynomial.eval_X,
    ← e,← e]
  simp only [sub_eq_add_neg]

theorem response_coeff (h : Leader f) (d : ℂ) (k : ℕ) :
    extract (k+1) (response f d) =
    4 * (1-(-1:ℂ)^k) * extract k (fun u => trace f (1+u) d) := by
  let A := fun u : ℂ => trace f (1+u) d
  let C := fun u : ℂ => trace f (1+u) d - trace f (1-u) d
  have e : response f d = (4:ℂ) • (fun u : ℂ => u^1*C u) := by
    funext u
    rw [center h,Pi.smul_apply,smul_eq_mul,pow_one,mul_assoc]
  rw [e,map_smul,smul_eq_mul,add_comm k,extract_shift (show Poly1 C from diff_poly h.poly d)]
  have a : C = A - (fun u => A (-u)) := by
    funext u
    simp only [A,C,Pi.sub_apply,sub_eq_add_neg]
  rw [a,map_sub,opposite_read (show Poly1 A from trace_poly h.poly d)]
  unfold A
  ring

theorem even_coeff (h : Leader f) (d : ℂ) (i : ℕ) :
    extract (2*i+2) (response f d) = 8 * extract (2*i+1) (fun u => trace f (1+u) d) := by
  rw [show 2*i+2 = (2*i+1)+1 by omega,response_coeff h,
    (show Odd (2*i+1) from ⟨i,rfl⟩).neg_one_pow]
  ring

theorem symmetric (h : Leader f) {d : ℂ}
    (e : ∀ i, extract (2*i+2) (response f d) = 0) (u : ℂ) :
    trace f (1+u) d = trace f (1-u) d := by
  apply sub_eq_zero.mp
  apply extract_ext (diff_poly h.poly d) _ u
  intro k
  let A := fun v : ℂ => trace f (1+v) d
  have a : (fun v : ℂ => trace f (1+v) d - trace f (1-v) d) = A - (fun v => A (-v)) := by
    funext v
    simp only [A,Pi.sub_apply,sub_eq_add_neg]
  rw [a,map_sub,opposite_read (show Poly1 A from trace_poly h.poly d)]
  rcases Nat.even_or_odd k with y|⟨i,rfl⟩
  · rw [y.neg_one_pow,mul_one,sub_self]
  have b := e i
  rw [even_coeff h] at b
  have w : extract (2*i+1) A = 0 := (mul_eq_zero.mp b).resolve_left (by norm_num)
  rw [w,zero_mul,sub_zero]

#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.Wall.center
#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.Wall.response_coeff
#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.Wall.even_coeff
#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.Wall.symmetric
end Wall
end Probe

end
end TasakaFour.EvenRows.Graph.EdgeOrder
