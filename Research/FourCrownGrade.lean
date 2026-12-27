import FourCrownAxes

/-! Cancellation of an invariant homogeneous factor preserves both
the symmetries and the complementary degree, including at its zeros. -/
namespace TasakaFour.EvenRows.Graph.EdgeOrder
noncomputable section
open Finset BrownThree
variable {f g : Tri}

namespace Probe

variable {k d : ℕ} {P : Tri}

theorem mul1 {r : ℂ → ℂ} (z : ℂ) (p : Poly1 r) : Poly1 (fun v => z * r v) := by
  obtain ⟨q,e⟩ := p
  exact ⟨Polynomial.C z * q,fun v => by simp only [e,Polynomial.eval_mul,Polynomial.eval_C]⟩

theorem gap1 {r : ℂ → ℂ} (p : Poly1 r) (k : ℕ) (z : ℂ) :
    Poly1 (fun v => r v - v^k*z) := by
  obtain ⟨q,e⟩ := p
  exact ⟨q - Polynomial.X^k * Polynomial.C z, fun v => by
    simp only [e,Polynomial.eval_sub,Polynomial.eval_mul,Polynomial.eval_pow,
      Polynomial.eval_X,Polynomial.eval_C]⟩

structure Grade (k : ℕ) (f : Tri) : Prop extends Invariant f where
  scale : ∀ u t x y : ℂ, f (u*t) (u*x) (u*y) = u^(2*k)*f t x y

theorem Grade.sub (a : Grade k f) (b : Grade k g) :
    Grade k (fun t x y => f t x y - g t x y) := by
  refine ⟨⟨fun _ _ _ x y z => (a.poly _ _ _ x y z).sub (b.poly _ _ _ x y z),
    ?_,?_,?_,?_⟩,?_⟩
  · intro t x y; rw [a.even,b.even]
  · intro t x y; rw [a.flip,b.flip]
  · intro t x y; rw [a.sym,b.sym]
  · intro t x y; rw [a.mirror,b.mirror]
  intro u t x y; rw [a.scale,b.scale,mul_sub]

theorem Grade.base (h : Grade k f) : Grade k (fun _ x y => f 0 x y) := by
  refine ⟨⟨fun _ _ _ _ b c => h.poly _ _ _ (Poly.cn 0) b c,fun _ _ _ => rfl,
    fun _ x y => h.flip 0 x y, fun _ x y => h.sym 0 x y,fun _ x y => h.mirror 0 x y⟩,?_⟩
  intro u _ x y
  simpa only [mul_zero] using h.scale u 0 x y

theorem invariant_quot (h : Invariant f) (a : Invariant P) (w : P 1 2 1 ≠ 0)
    (p : Poly3 g) (e : ∀ t x y, f t x y = P t x y * g t x y) : Invariant g := by
  refine ⟨p,?_,?_,?_,?_⟩
  · intro t x y
    apply sub_eq_zero.mp
    apply cancel3 a.poly w (f:=fun t x y => g (-t) x y - g t x y)
      (fun _ _ _ i j l => (p _ _ _ i.neg j l).sub (p _ _ _ i j l))
    intro i j l
    have b := h.even i j l
    rw [e,e,a.even] at b
    rw [mul_sub,b,sub_self]
  · intro t x y
    apply sub_eq_zero.mp
    apply cancel3 a.poly w (f:=fun t x y => g t (-x) (-y) - g t x y)
      (fun _ _ _ i j l => (p _ _ _ i j.neg l.neg).sub (p _ _ _ i j l))
    intro i j l
    have b := h.flip i j l
    rw [e,e,a.flip] at b
    rw [mul_sub,b,sub_self]
  · intro t x y
    apply sub_eq_zero.mp
    apply cancel3 a.poly w (f:=fun t x y => g t y x - g t x y)
      (fun _ _ _ i j l => (p _ _ _ i l j).sub (p _ _ _ i j l))
    intro i j l
    have b := h.sym i j l
    rw [e,e,a.sym] at b
    rw [mul_sub,b,sub_self]
  intro t x y
  apply sub_eq_zero.mp
  apply cancel3 a.poly w (f:=fun t x y => g t x (x-y) - g t x y)
    (fun _ _ _ i j l => (p _ _ _ i j (j.sub l)).sub (p _ _ _ i j l))
  intro i j l
  have b := h.mirror i j l
  rw [e,e,a.mirror] at b
  rw [mul_sub,b,sub_self]

theorem Grade.divide (h : Grade k f) (a : Grade d P) (w : P 1 2 1 ≠ 0) (b : DivBy f P) :
    f = 0 ∨ (d ≤ k ∧ ∃ r, Grade (k-d) r ∧ ∀ t x y, f t x y = P t x y * r t x y) := by
  obtain ⟨r,p,e⟩ := b.quot
  by_cases l : d ≤ k
  · right
    refine ⟨l,r,⟨invariant_quot h.toInvariant a.toInvariant w p e,?_⟩,e⟩
    intro u t x y
    apply sub_eq_zero.mp
    refine cancel3 a.poly w (f:=fun i j m => r (u*i) (u*j) (u*m) - u^(2*(k-d))*r i j m)
      (fun _ _ _ i j m => (p _ _ _ ((Poly.cn u).mul i) ((Poly.cn u).mul j)
        ((Poly.cn u).mul m)).sub ((Poly.cn _).mul (p _ _ _ i j m))) ?_ t x y
    intro i j m
    have z (v : ℂ) : v^(2*d) * (P i j m * (r (v*i) (v*j) (v*m) - v^(2*(k-d))*r i j m)) = 0 := by
      have z := h.scale v i j m
      rw [e,e,a.scale,show 2*k = 2*d+2*(k-d) by omega,pow_add] at z
      linear_combination z
    exact cancel_off (mul1 (P i j m) (gap1 (affine_ray p i j m) (2*(k-d)) (r i j m)))
      (fun v hv => (mul_eq_zero.mp (z v)).resolve_left
        (pow_ne_zero _ hv)) u
  left
  funext t x y
  have eq : (fun v : ℂ => v^(2*d) * (P t x y * r (v*t) (v*x) (v*y))) =
      (fun v : ℂ => v^(2*k) * f t x y) := by
    funext v
    rw [← h.scale,e,a.scale,mul_assoc]
  have z := extract_low (mul1 (P t x y) (affine_ray p t x y))
    (show 2*k < 2*d by omega)
  rw [eq] at z
  have j := extract_shift (cn1 (f t x y)) (2*k) 0
  rw [add_zero,z,extract_zero (cn1 _)] at j
  exact j.symm

#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.Grade.divide
end Probe

end
end TasakaFour.EvenRows.Graph.EdgeOrder
