import FourInitialModel

/-! # A single axis determines all faces above the third-position bound -/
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

def triangle (n : ℕ) (f : Tensor) : Triple.Form := fun x y z => f x y z (n-(x+y+z))

namespace PrefixSym
variable (h : PrefixSym f) (e : Equation n f) (b : Box n s f)
include h e b

theorem initial (c : ∀ i j k d, f i j k d ≠ 0 → k ≤ C) :
    Initial (n-C-1) (triangle n f) := by
  constructor
  · intro x y z
    rw [triangle,triangle,add_comm x y,h]
  intro k x a ha
  by_cases z : a=0
  · simp [z,lowerSum]
  let d := n-(k+x+a)
  have big : C < d := by unfold d; omega
  have t := h.line e b a x k d
  have l : lowerSum (diff (triangle n f) k) a x =
      lowerSum (level (mid f d) k) a x := by
    apply sum_congr rfl
    intro i hi
    have := mem_range.mp hi
    rw [diff,triangle,triangle,show n-(k+i+(a+x-i))=d by unfold d; omega,
      show n-(k+(a+x-i)+i)=d by unfold d; omega]
    rfl
  have z₁ : f k x d a = 0 := not_not.mp fun ne => big.not_ge (c _ _ _ _ ne)
  have z₂ : jump a d (f k x) = -(∑ i ∈ range a, bin a i * triangle n f k x i) := by
    rw [jump,← sum_neg_distrib]
    apply sum_congr rfl
    intro i hi
    have := mem_range.mp hi
    have u : f k x (a+d-i) i = 0 := by
      by_contra ne
      have := c _ _ _ _ ne
      omega
    rw [u,triangle,show n-(k+x+i)=a+d-i by unfold d; omega]
    ring
  rw [l,t,two,z₁,z₂]
  ring

theorem model (c : ∀ i j k d, f i j k d ≠ 0 → k ≤ C)
    (i j k d : ℕ) (sm : i+j+k+d=n) (cut : C+2 ≤ d) :
    f i j k d = pattern (axis (triangle n f)) i j k := by
  have t := (h.initial e b c).formula i j k (by omega)
  rwa [triangle,show n-(i+j+k)=d by omega] at t

theorem model_edge (c : ∀ i j k d, f i j k d ≠ 0 → k ≤ C)
    (i j k : ℕ) (sm : i+j+k+(C+1)=n) :
    f i j k (C+1) - pattern (axis (triangle n f)) i j k =
      f i k j (C+1) - pattern (axis (triangle n f)) i k j := by
  have t := (h.initial e b c).boundary i j k (by omega)
  unfold triangle at t ⊢
  rwa [show n-(i+j+k)=C+1 by omega,show n-(i+k+j)=C+1 by omega] at t

end PrefixSym

#print axioms TasakaFour.Column.Curvature.PrefixSym.model
#print axioms TasakaFour.Column.Curvature.PrefixSym.model_edge
end
end TasakaFour.Column.Curvature
