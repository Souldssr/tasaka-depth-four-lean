import FourEdgeExtract

/-! # Two simultaneous displacements and their mixed coefficient -/
namespace TasakaFour.EvenRows
noncomputable section
open Finset BrownThree
namespace Graph
variable {n : ℕ} {u : Quad n} {v : Rows n}
variable {K : ℕ → Bi}
namespace EdgeOrder
variable {F G : Box} {f g : Tri} {i j k m : ℕ}

def Rect (f : Tri) (w x y z : ℂ) :=
  f x (y+w) (z+w) - f x (y+w) z - f x y (z+w) + f x y z

theorem first_of_diff {h l : ℂ → ℂ} (p : Poly1 l) (c : ℂ)
    (e : ∀ w, h w - c = w * l w) : extract 1 h = l 0 := by
  have b : h = (fun w => w^(1:ℕ)*l w) + (fun _ => c) := by
    funext w
    rw [Pi.add_apply,pow_one]
    exact sub_eq_iff_eq_add.mp (e w)
  rw [b,map_add,extract_shift (i:=0) p 1,extract_zero p]
  have t : extract 1 (fun _ => c) = 0 := by
    simpa only [Polynomial.eval_C,Polynomial.coeff_C,one_ne_zero,ite_false] using
      extract_eval 1 (Polynomial.C c)
  rw [t,add_zero]

theorem mixed_slope (p : Regular F) (q : Regular G)
    (e : ∀ w x y z, F w x y (z+w) - F w x y z = w * G w x y z)
    (x y z : ℂ) : extract 1 (fun w => F 0 x y (z+w)) = G 0 x y z := by
  have h : Regular (fun w x y z => F w x y z - F 0 x y z) :=
    Poly.sub p (p.subst (Poly.cn 0) (.var 1) (.var 2) (.var 3))
  obtain ⟨B,b,hb⟩ := h.divide (by intros; simp only [sub_self])
  let L : Box := fun w x y z => G w x y z - B w x y (z+w) + B w x y z
  have l : Regular L :=
    Poly.add (Poly.sub q (b.subst (.var 0) (.var 1) (.var 2)
      ((Poly.var 3).add (Poly.var 0)))) b
  have r := first_of_diff (h:=fun w => F 0 x y (z+w))
    (l.line var1 (cn1 x) (cn1 y) (cn1 z)) (F 0 x y z) (fun w => by
      unfold L
      linear_combination e w x y z - hb w x y (z+w) + hb w x y z)
  simpa only [L,add_zero,sub_add_cancel] using r

theorem rectangle (p : Poly3 f) :
    ∃ G : Box, Regular G ∧ (∀ w x y z, Rect f w x y z = w^2 * G w x y z) ∧
      ((∀ y z, G 0 0 y z = 0) → (∀ y, f 0 y 0 = 0) → (∀ z, f 0 0 z = 0) →
       ∀ y z, f 0 y z = 0) := by
  have h : Regular (fun w x y z => f x (y+w) z - f x y z) :=
    Poly.sub (p _ _ _ (.var 1) ((Poly.var 2).add (.var 0)) (.var 3))
      (p _ _ _ (.var 1) (.var 2) (.var 3))
  obtain ⟨A,a,ha⟩ := h.divide (by intros; simp only [add_zero,sub_self])
  have s : Regular (fun w x y z => A w x y (z+w) - A w x y z) :=
    Poly.sub (a.subst (.var 0) (.var 1) (.var 2) ((Poly.var 3).add (.var 0))) a
  obtain ⟨G,q,hg⟩ := s.divide (by intros; simp only [add_zero,sub_self])
  refine ⟨G,q,fun w x y z => ?_,fun e ez ey y z => ?_⟩
  · unfold Rect
    linear_combination ha w x y (z+w) - ha w x y z + w * hg w x y z
  · have v (t : ℂ) := slope_zero (on_line (a.slice 0) (cn1 0) (cn1 t) var1)
      (fun u => (mixed_slope a q hg 0 t u).trans (e t u)) z
    have r (t u : ℂ) : extract 1 (fun w => f 0 (t+w) u) = A 0 0 t u :=
      first_of_diff (a.line var1 (cn1 0) (cn1 t) (cn1 u)) (f 0 t u) (fun w => ha w 0 t u)
    have z0 (t : ℂ) : A 0 0 t 0 = 0 := by
      rw [← r]
      simp only [ez]
      exact map_zero (extract 1)
    exact (slope_zero (on_line p (cn1 0) var1 (cn1 z)) (fun t =>
      (r t z).trans ((v t).trans (z0 t))) y).trans (ey z)

#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.rectangle
end EdgeOrder
end Graph
end
end TasakaFour.EvenRows
