import FourJetRidge

/-! Homogeneous corrections divisible by a fixed power of T and by the equation of the paired boundary. -/
namespace TasakaFour.EvenRows.Graph.EdgeOrder
noncomputable section
open Finset BrownThree Polynomial
variable {f g : Tri}

namespace Probe
namespace Elimination
open Drift
variable {q r m j : ℕ}

namespace Layer
variable {k n a b i : ℕ}

namespace Jet

abbrev Spot := ℂ × ℂ × ℂ
def atPt (g : Tri) (p : Spot) : ℂ := g p.1 p.2.1 p.2.2

def barrier (t x y : ℂ) :=
  (t^2-(x^2-x*y+y^2))^2 * (4*(x^2-x*y+y^2)-t^2) - 27*(x*y*(x-y))^2

theorem barrier_zero (x y : ℂ) : barrier (x+y) x y = 0 := by unfold barrier; ring

theorem barrier_grade : Grade 3 barrier := by
  refine ⟨⟨fun _ _ _ a b c => ?_,?_,?_,?_,?_⟩,?_⟩
  · have u := ((b.pow 2).sub (b.mul c)).add (c.pow 2)
    exact ((((a.pow 2).sub u).pow 2).mul (((Poly.cn 4).mul u).sub (a.pow 2))).sub
      ((Poly.cn 27).mul (((b.mul c).mul (b.sub c)).pow 2))
  · intros; unfold barrier; ring
  · intros; unfold barrier; ring
  · intros; unfold barrier; ring
  · intros; unfold barrier; ring
  intros; unfold barrier; ring

theorem grade_mul (p : Grade k f) (q : Grade m g) :
    Grade (k+m) (fun t x y => f t x y*g t x y) := by
  refine ⟨⟨fun _ _ _ a b c => (p.poly _ _ _ a b c).mul (q.poly _ _ _ a b c),
    ?_,?_,?_,?_⟩,?_⟩
  · intro t x y; rw [p.even,q.even]
  · intro t x y; rw [p.flip,q.flip]
  · intro t x y; rw [p.sym,q.sym]
  · intro t x y; rw [p.mirror,q.mirror]
  intro u t x y
  rw [p.scale,q.scale,Nat.mul_add,pow_add]
  ring

def line (p : Spot) : Tri := fun t x y =>
  (p.2.1^2-p.2.1*p.2.2+p.2.2^2)*t^2 - p.1^2*(x^2-x*y+y^2)

theorem line_grade (p : Spot) : Grade 1 (line p) := by
  refine ⟨⟨fun _ _ _ a b c => ((Poly.cn _).mul (a.pow 2)).sub
    ((Poly.cn _).mul (((b.pow 2).sub (b.mul c)).add (c.pow 2))),?_,?_,?_,?_⟩,?_⟩ <;>
    intros <;> unfold line <;> ring

def lines : List Spot → ℂ → Tri
  | [], c => fun _ _ _ => c
  | p::ps, c => fun t x y => line p t x y * lines ps c t x y

theorem lines_grade (ps : List Spot) (c : ℂ) : Grade ps.length (lines ps c) := by
  induction ps with
  | nil =>
    have t : basic 0 c = lines [] c := by funext a b d; simp [basic,lines]
    rw [← t]
    exact gradeBasic 0 c
  | cons p ps ih =>
    rw [List.length_cons,add_comm]
    exact grade_mul (line_grade p) ih

theorem lines_hit {p : Spot} {ps : List Spot} (h : p ∈ ps) (c : ℂ) : atPt (lines ps c) p = 0 := by
  induction ps with
  | nil => simp at h
  | cons a ps ih =>
    simp only [List.mem_cons] at h
    change atPt (line a) p * atPt (lines ps c) p = 0
    rcases h with rfl|h
    · simp only [atPt,line]; ring
    rw [ih h,mul_zero]

theorem lines_miss {p : Spot} {ps : List Spot} (h : ∀ a ∈ ps, atPt (line a) p ≠ 0) :
    atPt (lines ps 1) p ≠ 0 := by
  induction ps with
  | nil => exact one_ne_zero
  | cons a ps ih =>
    exact mul_ne_zero (h a (by simp)) (ih (fun b v => h b (by simp [v])))

theorem lines_scale (p : Spot) (ps : List Spot) (z : ℂ) :
    atPt (lines ps z) p = atPt (lines ps 1) p * z := by
  induction ps with
  | nil => simp [atPt,lines]
  | cons a ps ih =>
    change atPt (line a) p * atPt (lines ps z) p = (atPt (line a) p * atPt (lines ps 1) p)*z
    rw [ih,mul_assoc]

def bump (a : ℕ) (ps : List Spot) (c : ℂ) : Tri :=
  fun t x y => t^(2*a)*(barrier t x y*lines ps c t x y)

theorem bump_grade (a : ℕ) (ps : List Spot) (c : ℂ) :
    Grade (a+(3+ps.length)) (bump a ps c) :=
  grade_mul (grade_power a) (grade_mul barrier_grade (lines_grade ps c))

theorem bump_before (a : ℕ) (ps : List Spot) (c : ℂ) (u : m ≤ a) :
    Before k m (bump a ps c) := by
  intro i j w _
  have e : row (bump a ps c) i = 0 := by
    funext y
    have h := (grade_mul barrier_grade (lines_grade ps c)).poly
    exact extract_low (on_line h var1 (cn1 1) (cn1 y)) (by omega : 2*i < 2*a)
  rw [entry,e,map_zero]

#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.Elimination.Layer.Jet.barrier_zero
#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.Elimination.Layer.Jet.barrier_grade
#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.Elimination.Layer.Jet.lines_hit
#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.Elimination.Layer.Jet.lines_miss
#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.Elimination.Layer.Jet.bump_grade
#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.Elimination.Layer.Jet.bump_before
end Jet
end Layer
end Elimination
end Probe

end
end TasakaFour.EvenRows.Graph.EdgeOrder
