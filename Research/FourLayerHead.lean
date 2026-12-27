import FourReflectCriterion

/-! Keep an upper bound together with the coefficient at that bound.
This permits cancellation at exceptional values of the parameters. -/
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

def Head (r : ℕ) (F : ℂ → ℂ) (z : ℂ) := Cap r F ∧ extract r F = z

variable {F G : ℂ → ℂ} {z w : ℂ}

theorem Head.add (p : Head r F z) (s : Head r G w) :
    Head r (fun x => F x + G x) (z+w) :=
  ⟨p.1.add s.1,by rw [read_plus,p.2,s.2]⟩

theorem Head.mul (p : Head r F z) (s : Head q G w) :
    Head (r+q) (fun x => F x * G x) (z*w) := by
  refine ⟨p.1.mul s.1,?_⟩
  obtain ⟨A,i,a⟩ := p.1
  obtain ⟨B,j,b⟩ := s.1
  have e : (fun x => F x * G x) = fun x => (A*B).eval x :=
    funext fun x => by simp only [a,b,eval_mul]
  rw [e,← p.2,← s.2,funext a,funext b,extract_eval,extract_eval,extract_eval,
    coeff_mul_add_eq_of_natDegree_le i j]

theorem Head.const (z : ℂ) : Head 0 (fun _ => z) z :=
  ⟨Cap.const _ _,extract_zero (cn1 z)⟩

theorem Head.pow (p : Head r F z) (m : ℕ) : Head (m*r) (fun x => F x^m) (z^m) := by
  induction m with
  | zero => simpa only [zero_mul,pow_zero] using Head.const 1
  | succ m ih =>
    simp only [Nat.succ_mul,pow_succ]
    exact ih.mul p

theorem Head.loose (p : Head r F z) (l : r < m) : Head m F 0 :=
  ⟨p.1.mono l.le,p.1.zeroAbove l⟩

theorem of_bar (b : Bar r F) : Head r F 1 := by
  obtain ⟨P,p,l,e⟩ := b
  exact ⟨⟨P,l.le,e⟩,by rw [funext e,extract_eval,← l]; exact p⟩

theorem hU (x : ℂ) : Head 2 (fun y => x^2-x*y+y^2) 1 := by
  have a : Head 1 (fun y => y) 1 := by simpa only [sub_zero] using of_bar (bar 0)
  have u := ((Cap.const 1 (x^2)).sub (Cap.id.times x))
  have b : Head 2 (fun y => x^2-x*y) 0 := ⟨u.mono (by decide),u.zeroAbove (by decide)⟩
  simpa only [one_pow,zero_add] using b.add (a.pow 2)

theorem hV (x : ℂ) : Head 4 (fun y => (x*y*(x-y))^2) (x^2) := by
  have b := (Head.const (x^2)).mul ((of_bar ((bar 0).mul (bar x))).pow 2)
  rw [show (fun y => (x*y*(x-y))^2) = (fun y => x^2*((y-0)*(y-x))^2) by funext y; ring]
  simpa only [one_pow,mul_one] using b

theorem hMode (d : Mode) (c t x : ℂ) :
    Head (2*d.u+4*d.v) (fun y => wave 0 d t x y * c)
      (t^(2*d.t)*x^(2*d.v)*c) := by
  have p := (((Head.const ((t^2)^d.t)).mul ((hU x).pow d.u)).mul
    ((hV x).pow d.v)).mul (Head.const c)
  simpa only [wave,pow_zero,one_mul,one_pow,mul_one,← pow_mul,zero_add,add_zero,
    mul_comm d.u 2,mul_comm d.v 4] using p

#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.Elimination.Layer.Head.mul
#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.Elimination.Layer.hMode
end Layer
end Elimination
end Probe

end
end TasakaFour.EvenRows.Graph.EdgeOrder
