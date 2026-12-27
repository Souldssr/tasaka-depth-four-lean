import FourSymmetricMoments

/-! # The constant last face when the first two slots agree under exchange -/
namespace TasakaFour.Column.Curvature
noncomputable section
open Finset LinearMap
variable {n : ℕ} {q : Rows n} {f : Tensor}
open BrownThree Module
variable {s t : ℕ}
open FaceConditions Recovery
variable {P W : Triple.Form} {l : ℕ}
variable {A B C D : ℕ}

namespace PrefixSym
variable (h : PrefixSym f) (e : Equation n f) (b : Box n s f)
include h e b

theorem final_sym (cut : ∀ i j k d, f i j k d ≠ 0 → k < D ∧ d ≤ D) (x y z : ℕ) :
    f x y z D = f x z y D := by
  refine jump_detect (fun i j => f x i j D) (y+z) ?_ y z rfl
  intro a r _
  have u := h.full e b x a D r
  have v : f x r D a = 0 := not_not.mp fun ne => (lt_irrefl D) (cut _ _ _ _ ne).1
  have d : jump a D (f x r) = 0 := by
    apply jump_vanish
    intro i j ij
    have t (i j : ℕ) (g : D < i ∨ D < j) : f x r i j = 0 := by
      by_contra ne
      have := cut _ _ _ _ ne
      omega
    rw [t _ _ (by omega),t _ _ (by omega)]
  rw [v,d] at u
  simpa using u

theorem final_moment (cut : ∀ i j k d, f i j k d ≠ 0 → k < D ∧ d ≤ D+1) :
    SymMom (mid f D) (fun i j k => -f k j i (D+1)) := by
  have t := h.tri e b D
  refine ⟨t.skew,t.jac,fun i j k => congrArg Neg.neg
      (h.final_sym e b (D:=D+1) (fun i j k d ne => by have := cut i j k d ne; omega) k j i),
    fun i j k => congrArg Neg.neg (h k j i (D+1)),?_⟩
  intro i j k
  have z (a b : ℕ) (u : D ≤ a ∨ D+1 < b) : f k j a b = 0 := by
    by_contra ne
    have := cut _ _ _ _ ne
    omega
  rw [h.line e b,two,jump,sum_range_succ]
  have v : (∑ r ∈ range i, bin (i+1) r *
      (f k j (i+1+D-r) r - f k j r (i+1+D-r))) = 0 := by
    apply sum_eq_zero
    intro r hr
    have := mem_range.mp hr
    rw [z _ _ (by omega),z r _ (by omega),sub_zero,mul_zero]
  rw [v,show i+1+D-i=D+1 by omega,z D _ (by omega),z (D+1) _ (by omega)]
  ring

theorem constant_face (cut : ∀ i j k d, f i j k d ≠ 0 → k < D ∧ d ≤ D+1)
    (i j k : ℕ) : f i j k (D+1) = f (i+j+k) 0 0 (D+1) := by
  have u := (h.final_moment e b cut).classify k j i
  rw [show k+j+i=i+j+k by omega] at u
  exact neg_inj.mp u

omit h e b in
theorem high_last (sym : PrefixSym (values q)) (hz : Vanishes (Z n) q) (p : Peaks q A B C D)
    (gap : C+2 ≤ D) :
    n ≤ A+D ∧ values q (n-D) 0 0 D ≠ 0 ∧
    ∀ i j k, i+j+k+D=n → values q i j k D = values q (n-D) 0 0 D := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : D ≠ 0)
  have v (i j k : ℕ) (u : i+j+k+(d+1)=n) :
      values q i j k (d+1) = values q (n-(d+1)) 0 0 (d+1) := by
    rw [sym.constant_face (equation_of_column hz) (unbounded_box q) (D:=d)
      (fun x y z t ne => by have := p.val x y z t ne; omega),show i+j+k=n-(d+1) by omega]
  obtain ⟨u,w,r⟩ := p.last
  have ne : values q (n-(d+1)) 0 0 (d+1) ≠ 0 := by
    change u.d = d+1 at r
    rw [← v u.a u.b u.c (by have := u.total; omega),← r,values_at]
    exact w
  have := p.val _ _ _ _ ne
  exact ⟨by omega,ne,v⟩

end PrefixSym
#print axioms TasakaFour.Column.Curvature.PrefixSym.final_sym
#print axioms TasakaFour.Column.Curvature.PrefixSym.constant_face
#print axioms TasakaFour.Column.Curvature.PrefixSym.high_last
end
end TasakaFour.Column.Curvature
