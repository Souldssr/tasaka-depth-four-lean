import FourLayerDiff

/-! The slope condition is stable under every shift in the six-term equation. -/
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

theorem cap_comp {F G : ℂ → ℂ} (p : Cap r F) (v : Cap 1 G) :
    Cap r (fun t => F (G t)) := by
  obtain ⟨P,a,b⟩ := p
  obtain ⟨Q,d,e⟩ := v
  refine ⟨P.comp Q,natDegree_comp_le.trans ?_,?_⟩
  · simpa only [mul_one] using Nat.mul_le_mul a d
  intro t
  simp only [eval_comp,b,e]

def col (i n : ℕ) : Tri := source 0 ⟨i,3-i+n,0⟩

theorem slope_term (i : ℕ) (t x u w : ℂ) (s : u^2=1) :
    slope (fun n d => col i n t x (u*d+w)) := by
  let U : ℂ → ℂ := fun d => x^2-x*(u*d+w)+(u*d+w)^2
  have l : Cap 1 (fun d => u*d+w) := (Cap.id.times u).add (Cap.const 1 w)
  have q : Cap 2 U := cap_comp (hU x).1 l
  have v : Cap 1 (fun d => U d - d^2) := by
    have b := (Cap.const 1 (x^2-x*w+w^2)).add (Cap.id.times (2*u*w-x*u))
    convert b using 1
    funext d
    unfold U
    linear_combination d^2*s
  let H := fun d => t^(2*i)*(shell t x (u*d+w)*U d^(3-i))
  have a : Cap 15 H := (((cap_comp (shell_head t x).1 l).mul
    (pow_cap q (3-i))).mono (by omega)).times (t^(2*i))
  have e : (fun n d => col i n t x (u*d+w)) = fun n d => H d * U d^n := by
    funext n d
    simp only [col,source,wave,H,shell,disc,fence,U,pow_zero,one_mul,mul_one,pow_add,← pow_mul]
    ring
  rw [e]
  exact slope_power a q v

theorem slope_four (i : ℕ) (t b x : ℂ) :
    slope (fun n d => four (col i n) t b x d) := by
  have a (x w : ℂ) : slope (fun n d => col i n t x (d+w)) ∧
      slope (fun n d => col i n t x (-d+w)) := by
    simpa only [one_mul,neg_one_mul] using And.intro (slope_term i t x 1 w (by norm_num))
      (slope_term i t x (-1) w (by norm_num))
  simp only [four,sub_eq_add_neg _ b]
  exact (((a _ _).1.add (a _ _).2).add (a _ _).1).add (a _ _).2

theorem slope_eight (i : ℕ) (t z b x : ℂ) :
    slope (fun n d => eight (col i n) t z b x d) :=
  ((slope_four i _ _ _).times _).add ((slope_four i _ _ _).times _)

def probe (i : ℕ) (c : ℂ) : Family := fun n => test (col i n) 1 c

theorem slope_probe (i : ℕ) (c : ℂ) : slope (probe i c) := by
  have p := slope_eight i
  exact (((((p 1 0 0 c).add (p c 0 0 1)).sub (p 1 0 1 c)).add (p c 0 1 c)).add
    (p 1 c 0 1)).sub (p 1 c 0 c)

#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.Elimination.Layer.slope_probe
end Layer
end Elimination
end Probe

end
end TasakaFour.EvenRows.Graph.EdgeOrder
