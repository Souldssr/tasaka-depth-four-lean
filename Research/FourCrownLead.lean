import FourCrownMean

/-! # Keeping the leading coefficient in the even projection -/
namespace TasakaFour.EvenRows
noncomputable section
open Finset BrownThree
namespace Graph
variable {n : ℕ} {u : Quad n} {v : Rows n}
variable {K : ℕ → Bi}
namespace EdgeOrder
variable {F G : Box} {f g : Tri} {i j k m : ℕ}

theorem hybrid_poly (v : Rows n) (b c p x y : ℂ) :
    Poly1 (fun a => hybrid v a b c p x y) := by
  have u (q z : ℂ) : Regular (fun a _ _ _ => area distance v a b c q x z) :=
    poly_area v (.var 0) (.cn b) (.cn c) (.cn q) (.cn x) (.cn z)
  have t : Regular (fun a _ _ _ =>
      (area distance v a b c p x y + area distance v a b c p x (-y) +
      area distance v a b c (-p) x y + area distance v a b c (-p) x (-y)) * (1/4)) :=
    (Poly.add (Poly.add (Poly.add (u p y) (u p (-y))) (u (-p) y)) (u (-p) (-y))).mul
      (Poly.cn (1/4))
  have eq : (fun a => hybrid v a b c p x y) = fun a =>
      (area distance v a b c p x y + area distance v a b c p x (-y) +
      area distance v a b c (-p) x y + area distance v a b c (-p) x (-y)) * (1/4) := by
    funext a
    rw [← hybrid_avg]
    ring
  rw [eq]
  exact t.line var1 (cn1 0) (cn1 0) (cn1 0)

def lead (f : Tri) : Edges := fun b c p x y =>
  ((b+c)*around f (b-c) p x y + (b-c)*around f (b+c) p x y)/2

theorem lead_read (e : TopAt (thinArea distance v) (m+1)) :
    reading evenShift v (extract m) = lead (crown v m) := by
  have u : Even m := by
    have h := e.odd (thin_reg v) (thin_mirror v)
    rw [Nat.even_iff]
    rw [Nat.odd_iff] at h
    omega
  funext b c p x y
  let t := fun c a => hybrid v a b c p x y
  have h : (4:ℂ) • (fun a => area evenShift v a b c p x y) =
      t c + t (-c) + (fun a => t c (-a)) + (fun a => t (-c) (-a)) :=
    funext (fun a => outer_avg v a b c p x y)
  have z := congrArg (extract m) h
  have r (q : ℂ) : extract m (t q) =
      (b+q)*around (crown v m) (b-q) p x y := hybrid_read e b q p x y
  have w (q : ℂ) : extract m (fun a => t q (-a)) = extract m (t q) := by
    have l : Poly1 (t q) := hybrid_poly v b q p x y
    rw [opposite_read l,u.neg_one_pow,mul_one]
  simp only [map_add,map_smul,smul_eq_mul,w,r,sub_neg_eq_add,← sub_eq_add_neg] at z
  unfold reading lead
  linear_combination z / 4

#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.lead_read
end EdgeOrder
end Graph
end
end TasakaFour.EvenRows
