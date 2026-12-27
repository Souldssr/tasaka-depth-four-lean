import FourGraphDouble

/-! # Rows in the image of the double commutator -/
namespace TasakaFour.EvenRows
noncomputable section
open Finset BrownThree
namespace Graph
variable {n : ℕ} {u : Quad n} {v : Rows n}
variable {K : ℕ → Bi}
open Slots

def doubleRow (v : Rows n) : Rows n := dynkin (v - lastFlip n v)

theorem double_primitive (v : Rows n) : Primitive (doubleRow v) := dynkin_primitive _

def sectionValue (K : ℕ → Bi) (v : Rows n) : Edges := fun p x y z w =>
  ∑ u, (v u : ℂ) * wedge K u.a u.b u.c u.d p x y z w

def loopSum (b : Edges) : Edges := fun p x y z w =>
  b p x y z w + b x y z w p + b y z w p x + b z w p x y + b w p x y z

theorem double_whole (sym : Symmetric K) (v : Rows n) (p x y z w : ℂ) :
    whole K (doubleRow v) p x y z w = loopSum (sectionValue K v) p x y z w := by
  rw [doubleRow,dynkin_eval]
  have e : (∑ u, (lastFlip n v u : ℂ) * nested K u.a u.b u.c u.d p x y z w) =
      ∑ u, (v u : ℂ) * nested K u.a u.b u.d u.c p x y z w := by
    rw [← (((half n).trans (flip n)).trans (half n)).sum_comp
      (fun u => (v u : ℂ) * nested K u.a u.b u.d u.c p x y z w)]
    rfl
  simp only [Pi.sub_apply,Rat.cast_sub,sub_mul,sum_sub_distrib,e]
  simp only [← sum_sub_distrib,loopSum,sectionValue,← sum_add_distrib]
  apply sum_congr rfl
  intro u _
  rw [← mul_sub,double_perimeter sym]
  ring

theorem double_iff (v : Rows n) :
    C₄ n (doubleRow v) = 0 ↔
    ∀ x y z w, loopSum (sectionValue evenShift v) 0 x y z w = 0 := by
  rw [← faces_iff (double_primitive v),rooted_iff even_sym (double_primitive v)]
  simp only [double_whole even_sym]

#print axioms TasakaFour.EvenRows.Graph.double_primitive
#print axioms TasakaFour.EvenRows.Graph.double_whole
#print axioms TasakaFour.EvenRows.Graph.double_iff
end Graph
end
end TasakaFour.EvenRows
