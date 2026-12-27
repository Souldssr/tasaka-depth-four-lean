import FourBandRadius

/-! # Polynomial differences on a line and an alternating triangle -/
namespace TasakaFour.Column.Pentagon
noncomputable section
open Finset BrownThree Moments Curvature FaceConditions Recovery Series Square
abbrev Bi := ℚ → ℚ → ℚ
variable {f g : Bi} {a b s t : ℚ}

def Along (u : ℚ → ℚ) := ∃ p : Polynomial ℚ, ∀ t, p.eval t = u t

namespace Along
open Polynomial
variable {p q : ℚ → ℚ}

theorem coord : Along fun x => x := ⟨Polynomial.X,fun _ => eval_X⟩
theorem cn (c : ℚ) : Along (fun _ => c) := ⟨C c,fun _ => eval_C⟩

theorem add (u : Along p) (v : Along q) : Along (fun x => p x + q x) := by
  obtain ⟨P,h⟩ := u
  obtain ⟨Q,r⟩ := v
  exact ⟨P+Q, fun t => by rw [eval_add,h,r]⟩

theorem sub (u : Along p) (v : Along q) : Along (fun x => p x - q x) := by
  obtain ⟨P,h⟩ := u
  obtain ⟨Q,r⟩ := v
  exact ⟨P-Q, fun t => by rw [eval_sub,h,r]⟩

theorem mul (u : Along p) (v : Along q) : Along (fun x => p x * q x) := by
  obtain ⟨P,h⟩ := u
  obtain ⟨Q,r⟩ := v
  exact ⟨P*Q, fun t => by rw [eval_mul,h,r]⟩

theorem pow (u : Along p) (n : ℕ) : Along (fun x => p x ^ n) := by
  obtain ⟨P,h⟩ := u
  exact ⟨P^n, fun t => by rw [eval_pow,h]⟩

theorem total {α : Type} {u : α → ℚ → ℚ} (l : Finset α) (h : ∀ i ∈ l, Along (u i)) :
    Along (fun x => ∑ i ∈ l, u i x) := by
  classical
  induction l using Finset.induction_on with
  | empty => simpa using cn 0
  | @insert i l e ih =>
    simp only [sum_insert e]
    exact (h i (mem_insert_self _ _)).add (ih (fun j hj => h j (mem_insert_of_mem hj)))

theorem fixed (u : Along p) (ht : t ≠ 0) (h : ∀ z, p (z+t) = p z) (a b : ℚ) :
    p a = p b := by
  obtain ⟨P,v⟩ := u
  have eq (n : ℕ) : p (b+n*t) = p b := by
    induction n with
    | zero => simp
    | succ n ih => rw [Nat.cast_succ,add_mul,one_mul,← add_assoc,h,ih]
  have inj : Function.Injective (fun n : ℕ => b+n*t) := by
    intro i j g
    exact_mod_cast mul_right_cancel₀ ht (add_left_cancel g)
  have e : P-C (p b) = 0 := by
    apply eq_zero_of_infinite_isRoot
    apply (Set.infinite_range_of_injective inj).mono
    rintro _ ⟨i,rfl⟩
    simp only [Set.mem_ofPred_eq,IsRoot.def,eval_sub,v,eval_C,eq,sub_self]
  rw [← v a,sub_eq_zero.mp e,eval_C]

end Along

structure Edge (f : Bi) : Prop where
  poly : ∀ {x y : ℚ → ℚ}, Along x → Along y → Along (fun u => f (x u) (y u))
  swap : ∀ x y, f x y = -f y x
  neg : ∀ x y, f (-x) y = f x y
  axis : ∀ y, f 0 y = 0

def triangle (f : Bi) (x y z : ℚ) := f x y + f y z + f z x
def pairShift (f : Bi) (x y t : ℚ) :=
  (triangle f (x+t) y t + triangle f (x-t) y t +
    triangle f (y+t) x t + triangle f (y-t) x t)/2

namespace Edge
variable (p : Edge f)
include p

theorem last (x y : ℚ) : f x (-y) = f x y := by rw [p.swap,p.neg,← p.swap]

theorem flip (x y z : ℚ) : triangle f x y z = -triangle f y x z := by
  unfold triangle
  linear_combination p.swap x y + p.swap y z + p.swap z x

theorem turn (x y z : ℚ) : triangle f x y z = -triangle f x z y := by
  unfold triangle
  linear_combination p.swap x y + p.swap y z + p.swap z x

theorem even (x y z : ℚ) : triangle f x y (-z) = triangle f x y z := by
  rw [triangle,triangle,p.last,p.neg]

theorem eval {x y z : ℚ → ℚ} (h : Along x) (k : Along y) (v : Along z) :
    Along (fun u => triangle f (x u) (y u) (z u)) :=
  ((p.poly h k).add (p.poly k v)).add (p.poly v h)

theorem sub (q : Edge g) : Edge (fun x y => f x y - g x y) := by
  refine ⟨fun a b => (p.poly a b).sub (q.poly a b),?_,?_,?_⟩
  · intro x y
    rw [p.swap x y,q.swap x y]
    ring
  · intro x y
    rw [p.neg,q.neg]
  · intro x
    rw [p.axis,q.axis,sub_zero]

end Edge
#print axioms TasakaFour.Column.Pentagon.Along.fixed
end
end TasakaFour.Column.Pentagon
