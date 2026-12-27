import FourCrownGrade

/-! Reading the coefficient in a common scale preserves the six-term
equation. A nonzero solution has a nonzero even homogeneous component. -/
namespace TasakaFour.EvenRows.Graph.EdgeOrder
noncomputable section
open Finset BrownThree
variable {f g : Tri}

namespace Probe

def part (d : ℕ) (g : Tri) : Tri := fun t x y =>
  extract d (fun u => zoom g u t x y)

open Polynomial in
theorem part_scale (p : Poly3 g) (d : ℕ) (u t x y : ℂ) :
    part d g (u*t) (u*x) (u*y) = u^d * part d g t x y := by
  obtain ⟨q,e⟩ := affine_ray p t x y
  have z : (fun v => zoom g v (u*t) (u*x) (u*y)) =
      (fun v => (q.comp (C u * Polynomial.X)).eval v) := by
    funext v
    rw [zoom,← mul_assoc,← mul_assoc,← mul_assoc,mul_comm v u,eval_comp,eval_mul,eval_C,eval_X]
    exact e _
  rw [part,z,extract_eval,comp_C_mul_X_coeff,part,mul_comm]
  unfold zoom
  rw [funext e,extract_eval]

theorem part_inv (h : Invariant g) (d : ℕ) : Invariant (part d g) := by
  have p : Regular (zoom g) := h.poly _ _ _
    ((Poly.var 0).mul (.var 1)) ((Poly.var 0).mul (.var 2)) ((Poly.var 0).mul (.var 3))
  refine ⟨p.read (extract d),?_,?_,?_,?_⟩
  · intro t x y; simp only [part,zoom,mul_neg,h.even]
  · intro t x y; simp only [part,zoom,mul_neg,h.flip]
  · intro t x y
    exact congrArg (extract d) (funext fun u => (h.zoomed u).sym t x y)
  intro t x y; simp only [part,zoom,mul_sub,h.mirror]

theorem read_test (L : (ℂ → ℂ) →ₗ[ℂ] ℂ) (g : Tri) (b c d : ℂ) :
    test (dress (fun t x y => L (fun u => zoom g u t x y))) b c d =
      L (fun u => test (dress (zoom g u)) b c d) := by
  let G : Tri := fun t x y => L (fun u => zoom g u t x y)
  have plus (v w : ℂ → ℂ) : L (fun u => v u + w u) = L v + L w := map_add L v w
  have minus (v w : ℂ → ℂ) : L (fun u => v u - w u) = L v - L w := map_sub L v w
  have mult (r : ℂ) (v : ℂ → ℂ) : L (fun u => r * v u) = r * L v := map_smul L r v
  have w (t p x y : ℂ) : four (dress G) t p x y =
      L (fun u => four (dress (zoom g u)) t p x y) := by
    simp only [four,dress,G,plus,mult]
  have e (i j p x y : ℂ) : eight (dress G) i j p x y =
      L (fun u => eight (dress (zoom g u)) i j p x y) := by
    simp only [eight,plus,mult,w]
  change test (dress G) b c d = _
  simp only [test,e,plus,minus]

theorem part_residue (h : Residue g) (d : ℕ) : Residue (part d g) := by
  refine ⟨part_inv h.toInvariant d,?_⟩
  intro b c y
  have z (u : ℂ) : test (dress (zoom g u)) b c y = 0 := by
    rw [test_eq]
    by_cases e : u = 0
    · have hz : zoom g u = fun _ _ _ => 0 := by
        funext t x y
        simp only [zoom,e,zero_mul,h.origin]
      rw [hz]
      simp [balance,lead,around,dress]
    rw [(h.zoomed u e).sum,mul_zero]
  have v := read_test (extract d) g b c y
  rw [funext z,show (fun _ : ℂ => (0 : ℂ)) = 0 from rfl,map_zero,test_eq] at v
  exact (mul_eq_zero.mp v).resolve_left (by norm_num)

theorem some_part (h : Residue g) (t x y : ℂ) (w : g t x y ≠ 0) :
    ∃ k : ℕ, part (2*k) g t x y ≠ 0 := by
  obtain ⟨q,e⟩ := affine_ray h.poly t x y
  by_contra! a
  have z : q = 0 := by
    ext d
    rw [Polynomial.coeff_zero,← extract_eval,← funext e]
    rcases Nat.even_or_odd d with ⟨k,hk⟩ | o
    · rw [hk,← two_mul]
      exact a k
    have j := part_scale h.poly d (-1) t x y
    have v := part_inv h.toInvariant d
    rw [neg_one_mul,neg_one_mul,neg_one_mul,v.even,v.flip,o.neg_one_pow,neg_one_mul] at j
    change part d g t x y = 0
    linear_combination j/2
  apply w
  simpa only [one_mul,z,Polynomial.eval_zero] using e 1

#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.part_residue
#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.some_part
end Probe

end
end TasakaFour.EvenRows.Graph.EdgeOrder
