import FourLineFacet

/-! # The top even coefficient at an arbitrary base point of two triangles -/
namespace TasakaFour.EvenRows
noncomputable section
open Finset BrownThree
namespace Graph
variable {n : ℕ} {u : Quad n} {v : Rows n}
variable {K : ℕ → Bi}
namespace EdgeOrder
variable {F G : Box} {f g : Tri} {i j k m : ℕ}

def crown (v : Rows n) (m : ℕ) : Tri :=
  fun x y z => -(((m:ℂ)+1)/2) * facet (thinArea distance v) (m+1) x y z

theorem crown_nonzero (e : TopAt (thinArea distance v) (m+1)) :
    ∃ x y z, crown v m x y z ≠ 0 := by
  obtain ⟨x,y,z,h⟩ := e.1
  have t : ((m:ℂ)+1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero m
  exact ⟨x,y,z,mul_ne_zero (neg_ne_zero.mpr (div_ne_zero t (by norm_num))) h⟩

theorem crown_odd (e : TopAt (thinArea distance v) (m+1)) (x y z : ℂ) :
    crown v m (-x) y z = -crown v m x y z := by
  rw [crown,crown,thin_top_flip v e,mul_neg]

theorem crown_poly (v : Rows n) (m : ℕ) : Poly3 (crown v m) := by
  intro x y z hx hy hz
  exact (Poly.cn _).mul ((thin_reg v).read (extract (m+1)) x y z hx hy hz)

theorem crown_equal (h : C₄ n (doubleRow v) = 0) (m : ℕ) (x z : ℂ) :
    crown v m x x z = 0 := by
  have t : (fun a => thinArea distance v a x x z) = 0 := by
    funext a
    rw [thinArea,area_rev distance_sym,equal_edge h _ _ _ _ _ _ rfl,neg_zero,Pi.zero_apply]
  rw [crown,facet,t,map_zero,mul_zero]

theorem raw_read (e : TopAt (thinArea distance v) (m+1)) (b c p x y : ℂ) :
    reading distance v (extract m) b c p x y =
      (b+c) * crown v m (b-c) (x-p) (y-p) := by
  have t (a : ℂ) : area distance v a b c p x y =
      thinArea distance v (a + -c) (b-c) (x-p) (y-p) := by
    rw [← area_cycle distance_sym v c a b,area_translate,thinArea,sub_eq_add_neg a c]
  simp only [reading,t]
  rw [shifted_read ((thin_reg v).line var1 (cn1 (b-c)) (cn1 (x-p)) (cn1 (y-p)))
    (fun i hi => e.2 i hi _ _ _)]
  change facet _ m _ _ _ + ((m:ℂ)+1) * facet _ (m+1) _ _ _ * -c = _
  rw [e.next (thin_reg v) (thin_mirror v),crown]
  ring

#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.crown_equal
#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.raw_read
end EdgeOrder
end Graph
end
end TasakaFour.EvenRows
