import FourPotentialLie

/-! # A sufficient criterion on potentials alone -/
namespace TasakaFour.Column.Curvature
noncomputable section
open Finset LinearMap
variable {n : ℕ} {q : Rows n} {f : Tensor}
open BrownThree Module
variable {s t : ℕ}
open FaceConditions Recovery
variable {P W : Triple.Form} {l : ℕ}
variable {F G : Tensor}

structure WordSystem (n : ℕ) (G : Tensor) : Prop extends Potential G where
  wt : ∀ i j a b, G i j a b ≠ 0 → i+j+a+b=n
  normal : ∀ i j a b, G i j a b + G j i a b + G a i j b + G b i j a = 0
  test : ∀ i j k d, i < periodsAt (i+j) → k≤d → (k+d)/2-k < width (k+d) →
    G i j k d = G j i k d
  nil : ∀ a b x y, nested (word G) a b x y = 0

theorem Potential.normal_iff (h : Potential G) :
    (∀ i j a b, G i j a b + G j i a b + G a i j b + G b i j a = 0) ↔
    normalize (delta G) = G := by
  constructor
  · intro e
    funext i j a b
    unfold normalize delta
    linear_combination (h.left i a j b + h.left i b j a + h.right i j b a - e i j a b) / 4
  intro e i j a b
  have t := congrFun (congrFun (congrFun (congrFun e i) j) a) b
  unfold normalize delta at t
  linear_combination h.left i a j b + h.left i b j a + h.right i j b a - 4 * t

theorem System.wordSystem (h : System n F) : WordSystem n (normalize F) := by
  have e := restore h.sym h.jac
  have p := normalized h.sym
  refine ⟨p,?_,p.normal_iff.mpr (by rw [e]),?_,p.closed_iff.mp (by rw [e]; exact h.eqn)⟩
  · intro i j a b hn
    by_contra w
    have z : ∀ x y t, i+x+y+t ≠ n → F i x y t = 0 := by
      intro x y t g
      by_contra ne
      exact g (h.wt _ _ _ _ ne)
    apply hn
    rw [normalize,z j a b w,z a j b (by omega),z b j a (by omega)]
    ring
  intro i j k d hr ht hv
  apply sub_eq_zero.mp
  change delta (normalize F) i j k d = 0
  rw [e]
  exact h.test i j k d hr ht hv

theorem word_failure (z : ¬TasakaSpec.IsomorphismAt (2*n+12)) :
    ∃ G : Tensor, WordSystem n G ∧ ∃ i j k d, G i j k d ≠ 0 := by
  obtain ⟨F,h,i,j,k,d,hne⟩ := system_failure z
  refine ⟨normalize F,h.wordSystem,?_⟩
  by_contra! bad
  apply hne
  have e := restore h.sym h.jac
  calc
    _ = delta (normalize F) i j k d := by rw [e]
    _ = 0 := by rw [delta,bad,bad,sub_self]

theorem word_sufficient (u : ∀ G, WordSystem n G → ∀ i j k d, G i j k d = 0) :
    TasakaSpec.IsomorphismAt (2*n+12) := by
  by_contra bad
  obtain ⟨G,h,i,j,k,d,hn⟩ := word_failure bad
  exact hn (u G h i j k d)

#print axioms TasakaFour.Column.Curvature.word_failure
#print axioms TasakaFour.Column.Curvature.word_sufficient
end
end TasakaFour.Column.Curvature
