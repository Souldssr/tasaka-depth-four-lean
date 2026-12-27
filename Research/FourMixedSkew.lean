import FourMixedVanish

/-!
# A symmetric average in the last two variables of a skew polynomial

Take B(x,y,z) = H(x,y,y+z) - H(x,z,y+z). Its parity is even,
odd, odd. The alternating difference of four copies vanishes
on the sum-zero hyperplane. The quartic lemma makes this a
polynomial identity and gives a translation period for H.
-/
namespace TasakaFour.Mixed
noncomputable section
open BrownThree Polynomial

structure Skew (H : Tri) : Prop where
  poly : Poly3 H
  swap : ∀ x y z, H x y z = -H y x z
  evenX : ∀ x y z, H (-x) y z = H x y z
  evenZ : ∀ x y z, H x y (-z) = H x y z
  boundary : ∀ x z, H x 0 z = 0

def SymShift (H : Tri) : Prop := ∀ x y z,
  H x y (z+y) + H x y (z-y) = H x z (y+z) + H x z (y-z)

def edge (H : Tri) : Tri := fun x y z => H x y (y+z) - H x z (y+z)

def cross (B : Tri) : Four := fun t =>
  B (t 0) (t 1) (t 2) - B (t 3) (t 1) (t 2) +
  B (t 1) (t 0) (t 3) - B (t 2) (t 0) (t 3)

namespace Skew
variable {H : Tri} (h : Skew H)
include h

theorem evenY (x y z : ℂ) : H x (-y) z = H x y z := by
  rw [h.swap x (-y),h.evenX,← h.swap]

theorem edge_poly : Poly3 (edge H) :=
  fun _ _ _ p q r => (h.poly _ _ _ p q (q.add r)).sub (h.poly _ _ _ p r (q.add r))

theorem odd (e : SymShift H) (x y z : ℂ) :
    edge H x y (-z) = -edge H x y z := by
  unfold edge
  rw [h.evenY,← sub_eq_add_neg]
  have w := e x y z
  rw [add_comm z y,show z-y=-(y-z) by ring,h.evenZ] at w
  linear_combination w

theorem parity (e : SymShift H) : Paired (cross (edge H)) := by
  have x0 (x y z : ℂ) : edge H (-x) y z = edge H x y z := by
    unfold edge
    rw [h.evenX,h.evenX]
  have y0 (x y z : ℂ) : edge H x (-y) z = -edge H x y z := by
    have t := h.odd e x z y
    unfold edge at *
    rw [add_comm z (-y),add_comm z y] at t
    linear_combination -t
  intro a b c d
  simp [cross,x0,y0,h.odd e]
  ring

theorem plane (a b c d : ℂ) (s : a+b+c+d=0) :
    cross (edge H) ![a,b,c,d] = 0 := by
  have t : a+d=-(b+c) := by linear_combination s
  change edge H a b c - edge H d b c + edge H b a d - edge H c a d = 0
  simp only [edge,t,h.evenZ]
  linear_combination h.swap a b (b+c) - h.swap a c (b+c) -
    h.swap d b (b+c) + h.swap d c (b+c)

theorem edge_zero (e : SymShift H) (x y z : ℂ) : edge H x y z = 0 := by
  have p := h.edge_poly
  have k : Poly (cross (edge H)) :=
    (((p _ _ _ (.var 0) (.var 1) (.var 2)).sub
      (p _ _ _ (.var 3) (.var 1) (.var 2))).add
      (p _ _ _ (.var 1) (.var 0) (.var 3))).sub (p _ _ _ (.var 2) (.var 0) (.var 3))
  have v : ∀ t, cross (edge H) t = 0 := by
    apply vanish k (h.parity e) h.plane
      (p := fun t => edge H (t 3) (t 1) (t 2))
      (q := fun t => edge H (t 2) (t 0) (t 3))
      (r := fun t => -edge H (t 1) (t 0) (t 3))
      (s := fun t => -edge H (t 0) (t 1) (t 2))
    all_goals first | (intro u t; simp [dilate]) | (intro t; unfold cross; ring)
  have h0 : edge H 0 y z = 0 := by
    unfold edge
    rw [h.swap 0 y,h.swap 0 z,h.boundary,h.boundary]
    ring
  have k0 (a b : ℂ) : edge H a b 0 = 0 := by
    have r := h.odd e a b 0
    rw [neg_zero] at r
    linear_combination r/2
  simpa [cross,h0,k0] using v ![x,y,z,0]

theorem zero (e : SymShift H) (x y z : ℂ) : H x y z = 0 := by
  have tr (y t : ℂ) : H x (y+t) t = H x y t := by
    have r := h.edge_zero e x (y+t) (-y)
    rw [edge,show y+t+ -y=t by ring,h.evenY] at r
    exact sub_eq_zero.mp r
  have nz (t : ℂ) (ht : t ≠ 0) : H x y t = 0 := by
    have line : Poly1 (fun u => H x (u*t) t) :=
      (h.poly _ _ _ (.cn x) ((Poly.var 0).mul (.cn t)) (.cn t)).line
        (u := fun u _ => u) (fun _ => ⟨X, fun u => by simp⟩)
    have v (n : ℕ) : H x (n*t) t = 0 := by
      induction n with
      | zero => simp [h.boundary]
      | succ n ih => rw [Nat.cast_succ,add_mul,one_mul,tr,ih]
    simpa only [div_mul_cancel₀ y ht] using line.naturals v (y/t)
  have line : Poly1 (fun t => H x y (t+1)) :=
    (h.poly _ _ _ (.cn x) (.cn y) ((Poly.var 0).add (.cn 1))).line
      (u := fun u _ => u) (fun _ => ⟨X, fun u => by simp⟩)
  simpa only [sub_add_cancel] using line.naturals
    (fun n => nz (n+1) (by exact_mod_cast Nat.succ_ne_zero n)) (z-1)

end Skew
#print axioms TasakaFour.Mixed.Skew.edge_zero
#print axioms TasakaFour.Mixed.Skew.zero
end
end TasakaFour.Mixed
