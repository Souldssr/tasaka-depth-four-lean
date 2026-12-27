import FourWedgeInput

/-!
# An equation in the four-letter Lie functional alone

All operators in ClosedEq are defined by finite rational sums.
The original column and the two-letter kernel do not occur.
-/
namespace TasakaFour.Column.Curvature
noncomputable section
open Finset LinearMap
variable {n : ℕ} {q : Rows n} {f : Tensor}
open BrownThree Module
variable {s t : ℕ}
open FaceConditions

def termL (F : Tensor) (i j y b : ℕ) :=
  output F i j y b + F i j b y - first F i j b y - first F i j y b

def termM (F : Tensor) (i j y a : ℕ) :=
  output F i j y a - first F i j y a

def input (F : Tensor) (x y a b : ℕ) : ℚ :=
  lowerSum (fun i j => termL F i j y b) x a +
  lowerSum (fun i j => termM F i j y a) x b

def side (F : Tensor) (x y a b : ℕ) := input F x y a b - input F y x a b

def ClosedEq (F : Tensor) : Prop := ∀ x y a b,
  wedge (fun i j => output F i j a b) x y = two (side F x y) a b

section
variable (e : Equation n f) (hb : Box n s f) (h : PairZero f)
include e hb h

theorem termL_eq (i j y b : ℕ) :
    termL (bracket f) i j y b = diffL f i j b y + jump y b (diffR f i j) := by
  rw [termL,output_eq e hb h,first_eq e hb h,first_eq e hb h,two]
  unfold bracket diffL diffR frontComm backComm
  ring

theorem termM_eq (i j y a : ℕ) :
    termM (bracket f) i j y a = between f i j a y + jump y a (diffR f i j) := by
  rw [termM,output_eq e hb h,first_eq e hb h,two]
  unfold between diffR backComm
  ring

theorem input_split (x y a b : ℕ) :
    input (bracket f) x y a b = entry f x y a b + mix f x y a b := by
  simp only [input,entry,mix,termL_eq e hb h,termM_eq e hb h,lowerSum,mul_add,sum_add_distrib]
  ring

theorem side_eq (x y a b : ℕ) :
    side (bracket f) x y a b = wedge (fun i j => diffR f i j a b) x y := by
  rw [side,input_split e hb h,input_split e hb h,input_eq e hb,mix_eq h x y]
  ring

theorem closed_eq : ClosedEq (bracket f) := by
  intro x y a b
  have u : side (bracket f) x y =
      fun c d => wedge (fun i j => diffR f i j c d) x y :=
    funext fun c => funext fun d => side_eq e hb h _ _ c d
  rw [u,two_wedge (diffR f)]
  simp only [output_eq e hb h]

end

structure System (n : ℕ) (F : Tensor) : Prop where
  wt : ∀ i j k d, F i j k d ≠ 0 → i+j+k+d=n
  jac : ∀ d, Jacobi (fun i j k => F i j k d)
  sym : ∀ i j k d, F i j k d = F i j d k
  test : ∀ i j k d, i < periodsAt (i+j) → k≤d → (k+d)/2-k < width (k+d) → F i j k d = 0
  init : ∀ r a d, pair r r (fun i j => output F i j a d) = 0
  eqn : ClosedEq F

theorem Witness.system (w : Witness q) : System n (bracket (values q)) :=
  ⟨fun _ _ _ _ v => (bracket_bound (unbounded_box q) _ _ _ _ v).1,
    bracket_jac _,w.sym,w.grid,output_initial (equation_of_column w.eqn) (unbounded_box q) w.sym,
    closed_eq (equation_of_column w.eqn) (unbounded_box q) w.sym⟩

theorem system_failure (z : ¬TasakaSpec.IsomorphismAt (2*n+12)) :
    ∃ F : Tensor, System n F ∧ ∃ i j k d, F i j k d ≠ 0 := by
  obtain ⟨q,w⟩ := grid_failure z
  exact ⟨bracket (values q),w.system,by by_contra! bad; exact w.live bad⟩

#print axioms TasakaFour.Column.Curvature.closed_eq
#print axioms TasakaFour.Column.Curvature.system_failure

end
end TasakaFour.Column.Curvature
