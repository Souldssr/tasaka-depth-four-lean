import FourConstantFace

/-!
# All initial diagonals governed by the same binomial equation

Write a column at fixed weight as a function of its first three
indices. Above the third-position bound the last position drops
out of the equation. The model below solves that equation for any
choice of a univariate function.
-/
namespace TasakaFour.Column.Curvature
noncomputable section
open Finset LinearMap
variable {n : ℕ} {q : Rows n} {f : Tensor}
open BrownThree Module
variable {s t : ℕ}
open FaceConditions Recovery
variable {P W : Triple.Form} {l : ℕ}
variable {u v : Triple.Form} {r m : ℕ}

def diff (u : Triple.Form) (k : ℕ) : Slice :=
  fun i j => u k i j - u k j i

structure Initial (r : ℕ) (u : Triple.Form) : Prop where
  sym : ∀ k x i, u k x i = u x k i
  eqn : ∀ k x a, k+x+a ≤ r →
    lowerSum (diff u k) a x + (∑ i ∈ range a, bin a i * u k x i) = 0

def pattern (b : ℕ → ℚ) : Triple.Form :=
  fun x y z => b (x+z+1) + b (y+z+1) - b z - b (x+y+z+2)

def axis (u : Triple.Form) (i : ℕ) := -(∑ t ∈ range (i-1), u t 0 0)

theorem pattern_axis (u : Triple.Form) (i : ℕ) :
    pattern (axis u) i 0 0 = u i 0 0 := by
  simp only [pattern,axis,add_zero,Nat.add_sub_cancel,Nat.zero_sub,Finset.range_zero,
    sum_empty,neg_zero]
  rw [show i+2-1=i+1 by omega,sum_range_succ]
  ring

theorem pattern_eqn (b : ℕ → ℚ) (r : ℕ) : Initial r (pattern b) := by
  constructor
  · intro k x i
    rw [pattern,pattern,add_comm k x]
    ring
  intro k x a _
  let w : ℕ → ℚ := fun i => bin a i *
    (diff (pattern b) k i (a+x-i) + pattern b k x i)
  have e : (∑ i ∈ range a, w i) = -(∑ i ∈ range a, w i) := by
    rw [← sum_neg_distrib,← sum_range_reflect _ a]
    apply sum_congr rfl
    intro i hi
    have t := mem_range.mp hi
    let j := a-1-i
    have x1 : a+x-j=x+i+1 := by unfold j; omega
    have x2 : a+x-i=x+j+1 := by unfold j; omega
    change bin a (a-1-i) * (diff (pattern b) k j (a+x-j) + pattern b k x j) = -w i
    rw [bin_rev _ _ t,x1]
    unfold w
    rw [x2]
    simp only [diff,pattern]
    ring!
  have z := neg_eq_self.mp e.symm
  simpa only [lowerSum,w,mul_add,sum_add_distrib] using z

theorem Initial.sub (h : Initial r u) (g : Initial r v) : Initial r (u-v) := by
  constructor
  · intro k x i
    simp only [Pi.sub_apply,h.sym k x i,g.sym k x i]
  intro k x a s
  have b := h.eqn k x a s
  have c := g.eqn k x a s
  have d : diff (u-v) k = fun i j => diff u k i j - diff v k i j := by
    funext i j
    simp only [diff,Pi.sub_apply]
    ring
  rw [d]
  simp only [Pi.sub_apply,lowerSum,mul_sub,sum_sub_distrib] at b c ⊢
  linear_combination b - c

theorem Initial.swap (p : Initial r u) (z : ∀ i j k, i+j+k<m → u i j k = 0)
    (hr : m ≤ r) (k x y : ℕ) (sm : k+x+y=m) : u k x y = u k y x := by
  refine jump_detect (u k) (x+y) ?_ x y rfl
  intro a i t
  have b := p.eqn k i a (by omega)
  have g : (∑ j ∈ range a, bin a j * u k i j) = 0 := by
    apply sum_eq_zero
    intro j hj
    have := mem_range.mp hj
    rw [z _ _ _ (by omega),mul_zero]
  rw [g,add_zero] at b
  rw [neg_jump,show (fun i j => u k i j - u k j i) = diff u k from rfl,b,neg_zero]

#print axioms TasakaFour.Column.Curvature.pattern_eqn
#print axioms TasakaFour.Column.Curvature.Initial.swap
end
end TasakaFour.Column.Curvature
