import FourGraphRoot

/-! # Five rooted faces of a primitive kernel element -/
namespace TasakaFour.EvenRows
noncomputable section
open Finset BrownThree
namespace Graph
variable {n : ℕ} {u : Quad n} {v : Rows n}
variable {K : ℕ → Bi}

def VanishesAtZero (K : ℕ → Bi) (v : Rows n) : Prop :=
  ∀ p x y z w, p=0 ∨ x=0 ∨ y=0 ∨ z=0 ∨ w=0 → whole K v p x y z w = 0

theorem rooted_iff (sym : Symmetric K) (h : Primitive v) :
    VanishesAtZero K v ↔ ∀ x y z w, whole K v 0 x y z w = 0 := by
  constructor
  · exact fun t _ _ _ _ => t _ _ _ _ _ (Or.inl rfl)
  intro t p x y z w a
  rcases a with rfl|rfl|rfl|rfl|rfl
  · exact t _ _ _ _
  · rw [whole_cycle sym h,t]
  · rw [whole_cycle sym h,whole_cycle sym h,t]
  · rw [whole_cycle sym h,whole_cycle sym h,whole_cycle sym h,t]
  · rw [← whole_cycle sym h,t]

theorem faces_iff (h : Primitive v) : VanishesAtZero evenShift v ↔ C₄ n v=0 := by
  rw [rooted_iff even_sym h,← mean_iff]
  simp only [whole_average]
  exact ⟨fun t => funext fun x => funext fun y => funext fun z => funext fun w =>
    t x y z w,fun t _ _ _ _ => by rw [t]; rfl⟩

def side (K : ℕ → Bi) (v : Rows n) (s t p x y z : ℂ) :=
  ∑ u, (v u : ℂ) * (K u.d s t * face K u.a u.b u.c p x y z)

def pentagon (K : ℕ → Bi) (v : Rows n) (p x y z w : ℂ) :=
  side K v w p x y z w - side K v p x x y z w +
  (side K v p x p y z w - side K v x y p y z w) +
  (side K v x y p x z w - side K v y z p x z w) +
  (side K v y z p x y w - side K v z w p x y w) +
  (side K v z w p x y z - side K v w p p x y z)

theorem whole_eq (sym : Symmetric K) (h : Primitive v) (p x y z w : ℂ) :
    4 * whole K v p x y z w = pentagon K v p x y z w := by
  rw [fourfold K h]
  simp only [pentagon,side,← sum_sub_distrib,← sum_add_distrib]
  apply sum_congr rfl
  intro u _
  rw [perimeter sym]
  ring

theorem perimeter_iff (h : Primitive v) :
    C₄ n v = 0 ↔ ∀ x y z w, pentagon evenShift v 0 x y z w = 0 := by
  rw [← faces_iff h,rooted_iff even_sym h]
  simp only [← whole_eq even_sym h,mul_eq_zero,show (4:ℂ) ≠ 0 by norm_num,false_or]

def Test (n : ℕ) : Prop :=
  ∀ v : Rows n, Primitive v → (∀ x y z w, pentagon evenShift v 0 x y z w = 0) →
    v ∈ relations n

theorem graph_iff (n : ℕ) : TasakaSpec.IsomorphismAt (2*n+12) ↔ Test n := by
  rw [TasakaSpec.iso_iff_brown,brown_iff_primitive]
  exact ⟨fun f v h e => f v h ((perimeter_iff h).mpr e),
    fun f v h e => f v h ((perimeter_iff h).mp e)⟩

#print axioms TasakaFour.EvenRows.Graph.faces_iff
#print axioms TasakaFour.EvenRows.Graph.whole_eq
#print axioms TasakaFour.EvenRows.Graph.graph_iff
end Graph
end
end TasakaFour.EvenRows
