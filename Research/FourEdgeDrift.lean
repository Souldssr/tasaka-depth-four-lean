import FourEdgeRectangle
import FourEdgeScale

/-! # An even reading of the translated rectangle detects the lowest term -/
namespace TasakaFour.EvenRows
noncomputable section
open Finset BrownThree
namespace Graph
variable {n : ℕ} {u : Quad n} {v : Rows n}
variable {K : ℕ → Bi}
namespace EdgeOrder
variable {F G : Box} {f g : Tri} {i j k m : ℕ}

structure Mirrors (f : Tri) : Prop where
  left : ∀ x y z, f x (x-y) z = -f x y z
  right : ∀ x y z, f x y (x-z) = -f x y z

def drift (f : Tri) (x y z a : ℂ) :=
  f (x+a) (y+a) (z+a) + f (x+a) (-y+a) (z+a) +
  f (x+a) (y+a) (-z+a) + f (x+a) (-y+a) (-z+a)

theorem drift_poly (p : Poly3 f) (x y z : ℂ) : Poly1 (drift f x y z) := by
  have h : Regular (fun a x y z => drift f x y z a) := by
    have x₁ := (Poly.var 1).add (.var 0)
    have y₁ := (Poly.var 2).add (.var 0)
    have y₂ := (Poly.var 2).neg.add (.var 0)
    have z₁ := (Poly.var 3).add (.var 0)
    have z₂ := (Poly.var 3).neg.add (.var 0)
    exact (((p _ _ _ x₁ y₁ z₁).add (p _ _ _ x₁ y₂ z₁)).add
      (p _ _ _ x₁ y₁ z₂)).add (p _ _ _ x₁ y₂ z₂)
  exact h.line var1 (cn1 x) (cn1 y) (cn1 z)

theorem Mirrors.rect (h : Mirrors f) (e : ∀ x y z, f x y z = x^m*g x y z)
    (x y z a : ℂ) : drift f x y z a = (x+a)^m * Rect g (x-a) (x+a) (y+a) (z+a) := by
  have ey (u : ℂ) : f (x+a) (-y+a) u = -f (x+a) (y+x) u := by
    rw [show -y+a = x+a-(y+x) by ring,h.left]
  have ez (u : ℂ) : f (x+a) u (-z+a) = -f (x+a) u (z+x) := by
    rw [show -z+a = x+a-(z+x) by ring,h.right]
  unfold drift Rect
  rw [ey,ey,ez,ez,show y+a+(x-a)=y+x by ring,show z+a+(x-a)=z+x by ring]
  simp only [e]
  ring

theorem scale_test (p : Poly3 f) (h : Mirrors f) (e : ∀ x y z, f x y z = x^m*g x y z)
    (b : Regular F) (r : ∀ w x y z, Rect g w x y z = w^2*F w x y z)
    (v : ∀ x y z, extract 1 (drift f x y z) = 0)
    (y z : ℂ) : ((m:ℂ)-2) * F 0 0 y z = 0 := by
  have s (x : ℂ) (hx : x ≠ 0) : extract 1 (fun u => (1+u)^m * (1-u)^2 *
      F (x-x*u) (x+x*u) (y+x*u) (z+x*u)) = 0 := by
    let l (u : ℂ) := (1+u)^m * (1-u)^2 * F (x-x*u) (x+x*u) (y+x*u) (z+x*u)
    have t : (fun u => drift f x y z (x*u)) = (x^m*x^2) • l := by
      funext u
      rw [h.rect e,r,Pi.smul_apply,smul_eq_mul]
      unfold l
      rw [show x+x*u=x*(1+u) by ring,show x-x*u=x*(1-u) by ring,mul_pow,mul_pow]
      ring
    have a := first_scale (drift_poly p x y z) x
    rw [t,v,mul_zero,map_smul,smul_eq_mul] at a
    exact (mul_eq_zero.mp a).resolve_left (mul_ne_zero (pow_ne_zero _ hx) (pow_ne_zero _ hx))
  have t := cancel_off (first_poly b y z m) s 0
  simpa only [zero_mul,add_zero,sub_zero,first_factor] using t

#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.scale_test
end EdgeOrder
end Graph
end
end TasakaFour.EvenRows
