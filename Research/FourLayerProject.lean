import FourLayerPlain
import FourLayerInvert

/-! Every higher layer drops out of all four equations. No separate
six-term relation is assumed for the projection onto the first layers. -/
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

variable {s : ℕ}

def signal (n s : ℕ) (z : ℂ) (g : Tri) := 5*extract (2*n+s) (test (dress g) 1 z)

theorem kill_deep (a : 1 ≤ n) (p : Span (n+3) 4 g) (l : 8 ≤ s) (z : ℂ) :
    signal n s z g = 0 := by
  have v (t x : ℂ) := (dressed_head p t x).1
  have u (t b x : ℂ) : Cap (2*(n+3-4)+9) (fun y => four (dress g) t b x y) := by
    have y : Cap 1 (fun d : ℂ => -d) := by simpa using Cap.id.times (-1)
    have c := Cap.const 1 b
    exact (((cap_comp (v t (x-b)) (Cap.id.sub c)).add
      (cap_comp (v t (x-b)) (y.sub c))).add
      (cap_comp (v t (x+b)) (Cap.id.add c))).add (cap_comp (v t (x+b)) (y.add c))
  have b (i j q x : ℂ) : Cap (2*(n+3-4)+9) (fun y => eight (dress g) i j q x y) :=
    ((u (i-j) q x).times (i+j)).add ((u (i+j) q x).times (i-j))
  have w : Cap (2*(n+3-4)+9) (test (dress g) 1 z) :=
    (((((b 1 0 0 z).add (b z 0 0 1)).sub (b 1 0 1 z)).add (b z 0 1 z)).add
      (b 1 z 0 1)).sub (b 1 z 0 z)
  rw [signal,w.zeroAbove (by omega),mul_zero]

theorem plain_signal (n s : ℕ) (z : ℂ) (a : FourCoeffs) :
    signal n s z (plain n a) = lineRead n (a 0) (a 1) (a 2) (a 3) z s := by
  have e : test (dress (plain n a)) 1 z = fun d =>
      a 0 * probe 0 z n d + a 1 * probe 1 z n d + a 2 * probe 2 z n d + a 3 * probe 3 z n d := by
    funext d
    rw [plain,test_sum,Fin.sum_univ_four]
    change probe 0 z n d * a 0 + probe 1 z n d * a 1 + probe 2 z n d * a 2 +
      probe 3 z n d * a 3 = _
    ring
  rw [signal,e]
  simp only [read_plus,read_mul,lineRead,scan]
  ring

def minus (g f : Tri) : Tri := fun t x y => g t x y - f t x y

theorem transfer (h : Residue g) (f : Tri) (n s : ℕ) (z : ℂ) :
    signal n s z (minus g f) = -signal n s z f := by
  have c (t b x y : ℂ) : four (dress (minus g f)) t b x y =
      four (dress g) t b x y - four (dress f) t b x y := by
    simp only [four,dress,minus]
    ring
  have v (i j b x y : ℂ) : eight (dress (minus g f)) i j b x y =
      eight (dress g) i j b x y - eight (dress f) i j b x y := by
    simp only [eight,c]
    ring
  have w : test (dress (minus g f)) 1 z = -test (dress f) 1 z := by
    funext d
    have e := test_eq (dress g) 1 z d
    rw [h.sum,mul_zero] at e
    simp only [test,v,Pi.neg_apply] at e ⊢
    linear_combination e
  rw [signal,signal,w,map_neg,mul_neg]

theorem project (a : 1 ≤ n) (p : Grade (n+3) g) (h : Residue g) (u : FourCoeffs)
    (e : Before (n+3) 4 (minus g (plain n u))) :
    u 0 = 0 ∧ u 1 = 0 ∧ u 2 = 0 ∧ u 3 = 0 := by
  have v : Grade (n+3) (minus g (plain n u)) := p.sub (plain_grade n u)
  have w (z : ℂ) (s : ℕ) (l : 8 ≤ s) : lineRead n (u 0) (u 1) (u 2) (u 3) z s = 0 := by
    have b := kill_deep a (filtered v e) l z
    rw [transfer h,plain_signal,neg_eq_zero] at b
    exact b
  exact invert n _ _ _ _ (w _ _ (by decide)) (w _ _ (by decide)) (w _ _ (by decide))
    (w _ _ (by decide))

#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.Elimination.Layer.kill_deep
#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.Elimination.Layer.plain_signal
#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.Elimination.Layer.transfer
#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.Elimination.Layer.project
end Layer
end Elimination
end Probe

end
end TasakaFour.EvenRows.Graph.EdgeOrder
