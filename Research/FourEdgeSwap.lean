import FourEdgeOrder

/-! # Reflections and interchange after removing an odd power -/
namespace TasakaFour.EvenRows
noncomputable section
open Finset BrownThree
namespace Graph
variable {n : ℕ} {u : Quad n} {v : Rows n}
variable {K : ℕ → Bi}
namespace EdgeOrder
variable {F G : Box} {f g : Tri} {i j k m : ℕ}

structure OddLayer (G : Box) : Prop where
  reg : Regular G
  mirror : Mirrors (G 0)
  odd : ∀ x y z, G 0 (-x) (-y) (-z) = -G 0 x y z
  swap : ∀ a x y z, G a (x+a) (y+a) (z+a) = G (-a) x z y

theorem Correspondence.oddLayer (u : Correspondence F) (p : Regular G)
    (h : ∀ a x y z, F a x y z = a^k * G a x y z) (b : Odd k) : OddLayer G := by
  refine ⟨p,u.at_zero p h,?_,?_⟩
  · have l : Regular (fun a x y z => G (-a) (-x) (-y) (-z) + G a x y z) :=
      Poly.add (p.subst (Poly.var 0).neg (Poly.var 1).neg (Poly.var 2).neg
        (Poly.var 3).neg) p
    intro x y z
    have t := l.cancel (fun a x y z ha => by
      apply mul_left_cancel₀ (pow_ne_zero k ha)
      have e := u.even a x y z
      rw [h,h,b.neg_pow,neg_mul] at e
      rw [mul_add,mul_zero]
      linear_combination -e) 0 x y z
    rw [neg_zero] at t
    exact eq_neg_of_add_eq_zero_left t
  · have l : Regular (fun a x y z => G a (x+a) (y+a) (z+a) - G (-a) x z y) :=
      Poly.sub (p.subst (.var 0) ((Poly.var 1).add (.var 0)) ((Poly.var 2).add (.var 0))
        ((Poly.var 3).add (.var 0))) (p.subst (Poly.var 0).neg (.var 1) (.var 3) (.var 2))
    intro a x y z
    exact sub_eq_zero.mp (l.cancel (fun a x y z ha => by
      apply mul_left_cancel₀ (pow_ne_zero k ha)
      have e := u.swap a x y z
      rw [h,h,b.neg_pow,neg_mul,neg_neg] at e
      rw [mul_sub,e,sub_self,mul_zero]) a x y z)

def fourSigns (F : Box) : Box := fun a x y z => panel (F a) x y z
def signed (F : Box) : Box := fun a x y z => fourSigns F a x y z + fourSigns F (-a) x y z

theorem Regular.signs (p : Regular F) : Regular (fourSigns F) :=
  Poly.add (Poly.add (Poly.add p (p.subst (.var 0) (.var 1) (Poly.var 2).neg (.var 3)))
    (p.subst (.var 0) (.var 1) (.var 2) (Poly.var 3).neg))
    (p.subst (.var 0) (.var 1) (Poly.var 2).neg (Poly.var 3).neg)

theorem fourSigns_mul (h : ∀ a x y z, F a x y z = a^k*G a x y z)
    (a x y z : ℂ) : fourSigns F a x y z = a^k*fourSigns G a x y z := by
  simp only [fourSigns,panel,h,mul_add]

theorem extract_neg {l : ℂ → ℂ} (p : Poly1 l) :
    extract 1 (fun a => l (-a)) = -extract 1 l := by
  simpa only [neg_one_mul] using first_scale p (-1)

theorem extract_sub (i : ℕ) (h l : ℂ → ℂ) :
    extract i (fun a => h a - l a) = extract i h - extract i l :=
  map_sub (extract i) h l

#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Correspondence.oddLayer
end EdgeOrder
end Graph
end
end TasakaFour.EvenRows
