import FourAxisTail

/-! # A bound on the final position from the axis formula -/
namespace TasakaFour.Column.Curvature
noncomputable section
open Finset LinearMap
variable {n : ℕ} {q : Rows n} {f : Tensor}
open BrownThree Module
variable {s t : ℕ}
open FaceConditions Recovery
variable {P W : Triple.Form} {l : ℕ}
variable {u v : Triple.Form} {r m : ℕ}
variable {A B C D : ℕ}

theorem axis_step (u : Triple.Form) (i : ℕ) :
    axis u (i+2) = axis u (i+1) - u i 0 0 := by
  rw [axis,axis,show i+2-1=i+1 by omega,show i+1-1=i by omega,sum_range_succ]
  ring

theorem Initial.axis_zero (p : Initial r u)
    (v : ∀ i j k, u i j k ≠ 0 → i ≤ A) (i : ℕ) (hr : A+i+2 < r) : u i 0 0 = 0 := by
  have z (x j k : ℕ) (hx : A < x) : u x j k = 0 :=
    not_not.mp fun ne => hx.not_ge (v _ _ _ ne)
  have a := p.formula (A+1) 0 (i+1) (by omega)
  have g := axis_step u (A+1+(i+1))
  rw [z _ _ _ (by omega)] at g
  rw [z _ _ _ (by omega),pattern,add_zero,zero_add,axis_step u i,g] at a
  linear_combination a

namespace PrefixSym
variable (sym : PrefixSym (values q)) (hz : Vanishes (Z n) q) (p : Peaks q A B C D)
include sym hz p

theorem axis_bound (i d : ℕ) (ne : values q i 0 0 d ≠ 0) : d ≤ A+C+3 := by
  have a := sym.initial (equation_of_column hz) (unbounded_box q)
    (C:=C) (fun _ _ _ _ t => (p.val _ _ _ _ t).2.2.1)
  have v : ∀ i j k, triangle n (values q) i j k ≠ 0 → i ≤ A :=
    fun i j k t => (p.val _ _ _ _ t).1
  have := (unbounded_box q _ _ _ _ ne).1
  by_contra bad
  have w := a.axis_zero v i (by omega)
  rw [triangle,show n-(i+0+0)=d by omega] at w
  exact ne w

theorem final_bound : D ≤ 2*A+4 := by
  have w := sym.peaks hz p
  by_cases h : C+2 ≤ D
  · have a := sym.axis_bound hz p _ _ (sym.high_last hz p h).2.1
    omega
  omega

theorem dichotomy : D ≤ A+2 ∨ (n ≤ A+D ∧ D ≤ 2*A+4 ∧ n ≤ 3*A+4) := by
  have w := sym.peaks hz p
  rcases le_or_gt D (A+2) with t|t
  · exact Or.inl t
  have a := (sym.high_last hz p (by omega)).1
  have b := sym.final_bound hz p
  exact Or.inr ⟨a,b,by omega⟩

end PrefixSym

#print axioms TasakaFour.Column.Curvature.Initial.axis_zero
#print axioms TasakaFour.Column.Curvature.PrefixSym.axis_bound
#print axioms TasakaFour.Column.Curvature.PrefixSym.final_bound
#print axioms TasakaFour.Column.Curvature.PrefixSym.dichotomy
end
end TasakaFour.Column.Curvature
