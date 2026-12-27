import FourCrownRaw

/-! # Averaging each triangle separately -/
namespace TasakaFour.EvenRows
noncomputable section
open Finset BrownThree
namespace Graph
variable {n : ℕ} {u : Quad n} {v : Rows n}
variable {K : ℕ → Bi}
namespace EdgeOrder
variable {F G : Box} {f g : Tri} {i j k m : ℕ}

def hybrid (v : Rows n) : Six := fun a b c p x y =>
  ∑ u, (v u : ℂ) * (triangle distance u.a u.b a b c * triangle evenShift u.c u.d p x y -
                     triangle distance u.c u.d a b c * triangle evenShift u.a u.b p x y)

theorem hybrid_avg (v : Rows n) (a b c p x y : ℂ) :
    4 * hybrid v a b c p x y =
      area distance v a b c p x y + area distance v a b c p x (-y) +
      area distance v a b c (-p) x y + area distance v a b c (-p) x (-y) := by
  simp only [hybrid,area,Finset.mul_sum,← sum_add_distrib]
  apply sum_congr rfl
  intro u _
  linear_combination
    (v u : ℂ) * triangle distance u.a u.b a b c * tri_signs u.c u.d p x y -
    (v u : ℂ) * triangle distance u.c u.d a b c * tri_signs u.a u.b p x y

theorem outer_avg (v : Rows n) (a b c p x y : ℂ) :
    4 * area evenShift v a b c p x y =
      hybrid v a b c p x y + hybrid v a b (-c) p x y +
      hybrid v (-a) b c p x y + hybrid v (-a) b (-c) p x y := by
  simp only [hybrid,area,Finset.mul_sum,← sum_add_distrib]
  apply sum_congr rfl
  intro u _
  linear_combination
    (v u : ℂ) * triangle evenShift u.c u.d p x y * tri_signs u.a u.b a b c -
    (v u : ℂ) * triangle evenShift u.a u.b p x y * tri_signs u.c u.d a b c

def around (f : Tri) : Box := fun b p x y =>
  (f b (x-p) (y-p) + f b (x-p) (-y-p) +
   f b (x+p) (y+p) + f b (x+p) (-y+p))/4

theorem hybrid_read (e : TopAt (thinArea distance v) (m+1)) (b c p x y : ℂ) :
    extract m (fun a => hybrid v a b c p x y) =
      (b+c)*around (crown v m) (b-c) p x y := by
  let t := fun p y a => area distance v a b c p x y
  have h : (4:ℂ) • (fun a => hybrid v a b c p x y) =
      t p y + t p (-y) + t (-p) y + t (-p) (-y) :=
    funext (fun a => hybrid_avg v a b c p x y)
  have a := congrArg (extract m) h
  have r (q z : ℂ) : extract m (t q z) =
      (b+c)*crown v m (b-c) (x-q) (z-q) := raw_read e b c q x z
  simp only [map_add,map_smul,smul_eq_mul,r,sub_neg_eq_add] at a
  unfold around
  linear_combination a / 4

#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.hybrid_read
end EdgeOrder
end Graph
end
end TasakaFour.EvenRows
