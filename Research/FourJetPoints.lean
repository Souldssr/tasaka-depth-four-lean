import FourJetAdjust

/-! Any finite list of six-term samples can be covered by the zeros of one invariant factor that is a unit at the origin. -/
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

def fourPts (t p x y : ℂ) : List Spot :=
  [(t,x-p,y-p),(t,x-p,-y-p),(t,x+p,y+p),(t,x+p,-y+p)]
def eightPts (b c p x y : ℂ) := fourPts (b-c) p x y ++ fourPts (b+c) p x y
def pts (b c d : ℂ) :=
  eightPts b 0 0 c d ++ eightPts c 0 0 b d ++ eightPts b 0 b c d ++
  eightPts c 0 b c d ++ eightPts b c 0 b d ++ eightPts b c 0 c d
def covers (ps : List Spot) := ps.flatMap (fun q => pts q.1 q.2.1 q.2.2)

theorem count_pts (ps : List Spot) : (covers ps).length = 48*ps.length := by
  induction ps with
  | nil => rfl
  | cons a ps ih =>
    change (pts a.1 a.2.1 a.2.2 ++ covers ps).length = _
    rw [List.length_append,ih,List.length_cons,show (pts a.1 a.2.1 a.2.2).length = 48 by rfl]
    omega

def Off (g : Tri) (ps : List Spot) : Prop := ∀ p ∈ ps, atPt g p = 0

theorem off_append {ps qs : List Spot} : Off g (ps++qs) ↔ Off g ps ∧ Off g qs := by
  simp only [Off,List.mem_append,or_imp,forall_and]

theorem off_four {t p x y : ℂ} (h : Off g (fourPts t p x y)) : four g t p x y = 0 := by
  simp only [Off,fourPts,List.mem_cons,List.not_mem_nil,or_false,or_imp,forall_and,
    forall_eq,atPt] at h
  rw [four,h.1,h.2.1,h.2.2.1,h.2.2.2]
  ring

theorem off_eight {b c p x y : ℂ} (h : Off g (eightPts b c p x y)) :
    eight g b c p x y = 0 := by
  obtain ⟨a,d⟩ := off_append.mp h
  rw [eight,off_four a,off_four d,mul_zero,mul_zero,add_zero]

theorem off_sample {ps : List Spot} (h : Off (dress g) (covers ps)) :
    ∀ p ∈ ps, balance (lead (dress g)) p.1 p.2.1 p.2.2 = 0 := by
  intro p v
  have w : Off (dress g) (pts p.1 p.2.1 p.2.2) :=
    fun q u => h q (List.mem_flatMap.mpr ⟨p,v,u⟩)
  unfold pts at w
  simp only [off_append] at w
  obtain ⟨⟨⟨⟨⟨a,b⟩,c⟩,d⟩,e⟩,f⟩ := w
  apply mul_left_cancel₀ (by norm_num : (8:ℂ) ≠ 0)
  rw [← test_eq,test,off_eight a,off_eight b,off_eight c,off_eight d,off_eight e,off_eight f]
  ring

def nonAxial (ps : List Spot) := ps.filter (fun p => decide (p.1 ≠ 0))

def screen (ps : List Spot) : Tri :=
  fun t x y => barrier t x y * lines (nonAxial ps) 1 t x y

theorem screen_grade (ps : List Spot) :
    Grade (3+(nonAxial ps).length) (screen ps) := grade_mul barrier_grade (lines_grade _ _)

theorem nonzero_lines {ps : List Spot} (h : ∀ p ∈ ps, p.1 ≠ 0) : lines ps 1 0 1 0 ≠ 0 := by
  refine lines_miss (p:=(0,1,0)) (ps:=ps) ?_
  intro p u
  simp [atPt,line,h p u]

theorem screen_unit (ps : List Spot) : screen ps 0 1 0 ≠ 0 := by
  apply mul_ne_zero (by norm_num [barrier])
  exact nonzero_lines (fun p u => of_decide_eq_true (List.mem_filter.mp u).2)

theorem screen_off (ps : List Spot) (g : Tri) :
    Off (dress (fun t x y => screen ps t x y * g t x y)) ps := by
  intro p u
  by_cases a : p.1=0
  · simp [atPt,dress,shell,fence,a]
  have w : p ∈ nonAxial ps := List.mem_filter.mpr ⟨u,decide_eq_true a⟩
  have v : lines (nonAxial ps) 1 p.1 p.2.1 p.2.2 = 0 := lines_hit w _
  simp [atPt,dress,screen,v]

theorem screen_ridge (ps : List Spot) (g : Tri) (x y : ℂ) :
    screen ps (x+y) x y * g (x+y) x y = 0 := by simp [screen,barrier_zero]

#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.Elimination.Layer.Jet.count_pts
#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.Elimination.Layer.Jet.off_sample
#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.Elimination.Layer.Jet.screen_grade
#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.Elimination.Layer.Jet.screen_unit
#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.Elimination.Layer.Jet.screen_off
#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.Elimination.Layer.Jet.screen_ridge
end Jet
end Layer
end Elimination
end Probe

end
end TasakaFour.EvenRows.Graph.EdgeOrder
