import FourJetExpansion
import FourJetMatrix

/-! Apply the sixteen readings to a general invariant series. Only
layers i+j < 8 can contribute, independently of k. -/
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

def readMode (n l i j : ℕ) : ℂ := (scale:ℂ) * extract (2*n+order l)
  (test (source 0 (modes (n+9) i j)) 1 (point l))

def reading (n l : ℕ) (A : Coeff) : ℂ :=
  ∑ i ∈ range (n+9+1), ∑ j ∈ range ((n+9-i)/3+1), readMode n l i j*A i j

theorem distribute (F : ℕ → Tri) (N : ℕ) (c d : ℂ) :
    test (dress (fun t x y => ∑ i ∈ range N, F i t x y)) 1 c d =
      ∑ i ∈ range N, test (dress (F i)) 1 c d := by
  have a (t b x y : ℂ) :
      four (dress (fun t x y => ∑ i ∈ range N, F i t x y)) t b x y =
        ∑ i ∈ range N, four (dress (F i)) t b x y := by
    simp only [four,dress,mul_sum,sum_add_distrib]
  simp only [test,eight,a,mul_sum,sum_add_distrib,sum_sub_distrib]

theorem mode_test (d : Mode) (a c y : ℂ) :
    test (dress (mono d a)) 1 c y = a*test (source 0 d) 1 c y := by
  have e (t p x z : ℂ) : four (dress (mono d a)) t p x z = a*four (source 0 d) t p x z := by
    have j (t x y : ℂ) : dress (mono d a) t x y = a * source 0 d t x y := by
      change shell t x y * (wave 0 d t x y * a) = a * (shell t x y * wave 0 d t x y)
      ring
    simp only [four,j,mul_add]
  simp only [test,eight,e]
  ring

theorem zero_reading {A : Coeff} (h : Residue (series (n+9) A)) (l : ℕ) :
    reading n l A = 0 := by
  let k := n+9
  let c := (point l : ℂ)
  have u : (∑ i ∈ range (k+1), ∑ j ∈ range ((k-i)/3+1),
      fun d => A i j * test (source 0 (modes k i j)) 1 c d) = 0 := by
    funext d
    have z := test_eq (dress (series k A)) 1 c d
    rw [h.sum,mul_zero] at z
    have w (i : ℕ) := distribute (fun j => mono (modes k i j) (A i j)) ((k-i)/3+1) c d
    have r := distribute (fun i t x y => ∑ j ∈ range ((k-i)/3+1),
      mono (modes k i j) (A i j) t x y) (k+1) c d
    simp only [w,mode_test] at r
    simp only [Finset.sum_apply]
    exact r.symm.trans z
  have e := congrArg (extract (2*n+order l)) u
  simp only [map_sum,read_mul,map_zero] at e
  unfold reading readMode
  rw [← mul_zero (scale:ℂ),← e]
  simp only [mul_sum]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  dsimp only [k,c]
  ring

theorem vanishing {l : ℕ} (b : i+3*j ≤ n+9) (a : 8 ≤ i+j) :
    readMode n l i j = 0 := by
  let z := (point l:ℂ)
  let G : Tri := source 0 (modes (n+9) i j)
  have v (t x : ℂ) : Cap (2*n+11) (G t x) := by
    have r := (shell_head t x).1.mul (hMode (modes (n+9) i j) 1 t x).1
    simp only [mul_one] at r
    exact r.mono (by simp only [modes]; omega)
  have u (t b x : ℂ) : Cap (2*n+11) (fun y => four G t b x y) := by
    have y : Cap 1 (fun d : ℂ => -d) := by simpa using Cap.id.times (-1)
    have c := Cap.const 1 b
    exact (((cap_comp (v t (x-b)) (Cap.id.sub c)).add
      (cap_comp (v t (x-b)) (y.sub c))).add
      (cap_comp (v t (x+b)) (Cap.id.add c))).add (cap_comp (v t (x+b)) (y.add c))
  have b (i j q x : ℂ) : Cap (2*n+11) (fun y => eight G i j q x y) :=
    ((u (i-j) q x).times (i+j)).add ((u (i+j) q x).times (i-j))
  have w : Cap (2*n+11) (test G 1 z) :=
    (((((b 1 0 0 z).add (b z 0 0 1)).sub (b 1 0 1 z)).add (b z 0 1 z)).add
      (b 1 z 0 1)).sub (b 1 z 0 z)
  have := limits l
  unfold readMode
  rw [w.zeroAbove (show 2*n+11 < 2*n+order l by omega),mul_zero]

#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.Elimination.Layer.Jet.zero_reading
#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.Elimination.Layer.Jet.vanishing
end Jet
end Layer
end Elimination
end Probe

end
end TasakaFour.EvenRows.Graph.EdgeOrder
