import FourJetSlope

/-! Each jet column satisfies the same degree bound on all six summands.
No equation is assumed for the individual columns. -/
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

def mode (i j n : ℕ) : Mode := ⟨i,9-(i+3*j)+n,j⟩

def col (i j n : ℕ) : Tri := source 0 (mode i j n)

theorem term (i j : ℕ) (h : i+3*j ≤ 9) (t x u w : ℂ) (s : u^2=1) :
    Slope (fun n d => col i j n t x (u*d+w)) := by
  let U : ℂ → ℂ := fun d => x^2-x*(u*d+w)+(u*d+w)^2
  have l : Cap 1 (fun d : ℂ => u*d+w) := (Cap.id.times u).add (Cap.const 1 w)
  have q : Cap 2 U := cap_comp (hU x).1 l
  have v : Cap 1 (fun d => U d - d^2) := by
    have b := (Cap.const 1 (x^2-x*w+w^2)).add (Cap.id.times (2*u*w-x*u))
    convert b using 1
    funext d
    unfold U
    linear_combination d^2*s
  have a : Cap 27 (fun d => col i j 0 t x (u*d+w)) := by
    apply cap_comp _ l
    have b := (shell_head t x).1.mul (hMode (mode i j 0) 1 t x).1
    simp only [mul_one] at b
    exact b.mono (by simp only [mode]; omega)
  have e : (fun n d => col i j n t x (u*d+w)) =
      fun n d => col i j 0 t x (u*d+w)*U d^n := by
    funext n d
    simp only [col,mode,source,wave,U,add_zero,pow_add]
    ring
  rw [e]
  exact Slope_power a q v

theorem slope_four (i j : ℕ) (h : i+3*j ≤ 9) (t b x : ℂ) :
    Slope (fun n d => four (col i j n) t b x d) := by
  have a (x w : ℂ) : Slope (fun n d => col i j n t x (d+w)) ∧
      Slope (fun n d => col i j n t x (-d+w)) := by
    simpa only [one_mul,neg_one_mul] using And.intro (term i j h t x 1 w (by norm_num))
      (term i j h t x (-1) w (by norm_num))
  simp only [four,sub_eq_add_neg _ b]
  exact (((a _ _).1.add (a _ _).2).add (a _ _).1).add (a _ _).2

theorem slope_eight (i j : ℕ) (h : i+3*j ≤ 9) (t z b x : ℂ) :
    Slope (fun n d => eight (col i j n) t z b x d) :=
  ((slope_four i j h _ _ _).times _).add ((slope_four i j h _ _ _).times _)

def probe (i j : ℕ) (c : ℂ) : Family := fun n => test (col i j n) 1 c

theorem slope_probe (i j : ℕ) (h : i+3*j ≤ 9) (c : ℂ) : Slope (probe i j c) := by
  have p := slope_eight i j h
  exact (((((p 1 0 0 c).add (p c 0 0 1)).sub (p 1 0 1 c)).add (p c 0 1 c)).add
    (p 1 c 0 1)).sub (p 1 c 0 c)

theorem even_test (f : Tri) (b c d : ℂ) : test f b c (-d) = test f b c d := by
  have u (t p x : ℂ) : four f t p x (-d) = four f t p x d := by
    simp only [four,neg_neg]
    ring
  simp only [test,eight,u]

#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.Elimination.Layer.Jet.term
#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.Elimination.Layer.Jet.slope_probe
#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.Elimination.Layer.Jet.even_test
end Jet
end Layer
end Elimination
end Probe

end
end TasakaFour.EvenRows.Graph.EdgeOrder
