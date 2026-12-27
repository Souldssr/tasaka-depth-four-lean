import FourReflectGap

/-! Track total degree when restricting to lines and taking one
coefficient in a second variable. -/
namespace TasakaFour.EvenRows.Graph.EdgeOrder
noncomputable section
open Finset BrownThree Polynomial
variable {f g : Tri}

namespace Probe
namespace Elimination
open Drift
variable {q r m j : ℕ}

variable {a b : ℂ → ℂ}

theorem Cap.mono (p : Cap r a) (t : r ≤ m) : Cap m a := by
  obtain ⟨s,l,e⟩ := p
  exact ⟨s,l.trans t,e⟩

theorem Cap.const (r : ℕ) (z : ℂ) : Cap r (fun _ => z) :=
  ⟨C z,by simp,fun _ => eval_C.symm⟩

theorem Cap.id : Cap 1 (fun x => x) :=
  ⟨Polynomial.X,by simp,fun _ => eval_X.symm⟩

theorem Cap.mul (p : Cap r a) (l : Cap m b) : Cap (r+m) (fun x => a x * b x) := by
  obtain ⟨s,i,e⟩ := p
  obtain ⟨t,k,w⟩ := l
  exact ⟨s*t,natDegree_mul_le.trans (Nat.add_le_add i k),
    fun u => by simp only [e,w,eval_mul]⟩

theorem Cap.times (p : Cap r a) (z : ℂ) : Cap r (fun x => z * a x) := by
  simpa only [Nat.zero_add] using (Cap.const 0 z).mul p

theorem Cap.sub (p : Cap r a) (l : Cap r b) : Cap r (fun u => a u - b u) := by
  obtain ⟨s,i,e⟩ := p
  obtain ⟨t,k,w⟩ := l
  exact ⟨s-t,(natDegree_sub_le _ _).trans (max_le i k),
    fun u => by simp only [e,w,eval_sub]⟩

theorem read_mul (j : ℕ) (c : ℂ) (p : ℂ → ℂ) :
    extract j (fun u => c*p u) = c*extract j p := map_smul (extract j) c p

theorem read_plus (j : ℕ) (a b : ℂ → ℂ) :
    extract j (fun x => a x + b x) = extract j a + extract j b := map_add (extract j) a b

theorem read_minus (j : ℕ) (a b : ℂ → ℂ) :
    extract j (fun x => a x - b x) = extract j a - extract j b := map_sub (extract j) a b

theorem read_pow (j : ℕ) (z : ℂ) :
    extract j (fun u => u^j*z) = z := by
  simpa only [Nat.add_zero,extract_zero (cn1 z)] using extract_shift (cn1 z) j 0

theorem layer {p : Four} (h : Poly p) (v : ℂ → D) (a : ∀ i, Cap 1 (fun t => v t i))
    (r : ℕ) : Cap r (fun t => extract r (fun z => p (fun i => z*v t i))) := by
  induction h generalizing r with
  | cn c => exact Cap.const _ _
  | add _ _ i j =>
    simp only [read_plus]
    exact (i r).add (j r)
  | @mulVar w h i ih =>
    have p (t : ℂ) : Poly1 (fun z => w (fun k => z*v t k)) := by
      apply h.line (u:=fun z k => z*v t k)
      intro k
      exact ⟨Polynomial.X*C (v t k),fun z => by rw [eval_mul,eval_X,eval_C]⟩
    have e (t z : ℂ) : w (fun k => z*v t k)*(z*v t i) =
        v t i*(z^1*w (fun k => z*v t k)) := by ring
    simp only [e,read_mul]
    cases r with
    | zero =>
      simp only [fun t => extract_low (p t) (by decide : 0 < 1),mul_zero]
      exact Cap.const _ _
    | succ j =>
      have q (t : ℂ) := extract_shift (p t) 1 j
      simp only [Nat.one_add] at q
      simp only [q]
      simpa only [Nat.one_add] using (a i).mul (ih j)

theorem line (p : Poly3 f) (h : Scale r f) {x y z : ℂ → ℂ}
    (i : Cap 1 x) (j : Cap 1 y) (k : Cap 1 z) :
    Cap r (fun t => f (x t) (y t) (z t)) := by
  let v (t : ℂ) : D := ![x t,y t,z t,0]
  have e : ∀ l, Cap 1 (fun t => v t l) := by
    intro l
    fin_cases l
    · exact i
    · exact j
    · exact k
    exact Cap.const 1 0
  have s := layer (p _ _ _ (.var 0) (.var 1) (.var 2)) v e r
  change Cap r (fun t => extract r (fun u => f (u*x t) (u*y t) (u*z t))) at s
  unfold Scale at h
  simpa only [h,read_pow] using s

#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.Elimination.layer
#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.Elimination.line
end Elimination
end Probe

end
end TasakaFour.EvenRows.Graph.EdgeOrder
