import FourWallReduction

/-! The coefficients of (1+X)^q G(X), divided by the binomial
coefficients of row q+r, are values of one polynomial of degree at
most r. We use the identity before division, including the endpoints. -/
namespace TasakaFour.EvenRows.Graph.EdgeOrder
noncomputable section
open Finset BrownThree Polynomial
variable {f g : Tri}

namespace Probe
namespace Elimination
open Drift
variable {q r m j : ℕ}

def Row (n r : ℕ) (p : ℂ[X]) : Prop :=
  ∃ a : ℂ[X], a.natDegree ≤ r ∧ ∀ i : ℕ, p.coeff i = (n.choose i : ℂ) * a.eval (i:ℂ)

theorem lift_choose (n i : ℕ) :
    (n.choose i : ℂ) * ((n:ℂ)+1) = ((n+1).choose i : ℂ)*((n:ℂ)+1-i) := by
  by_cases e : i ≤ n+1
  · have p := congrArg (Nat.cast : ℕ → ℂ) (Nat.choose_mul_succ_eq n i)
    rw [Nat.cast_mul,Nat.cast_mul,Nat.cast_sub e,Nat.cast_add,Nat.cast_one] at p
    exact p
  rw [Nat.choose_eq_zero_of_lt (by omega : n < i),
    Nat.choose_eq_zero_of_lt (by omega : n+1 < i)]
  simp

theorem Row.raise {n : ℕ} {p : ℂ[X]} (h : Row n r p) : Row (n+1) (r+1) p := by
  obtain ⟨a,d,e⟩ := h
  let z : ℂ := n+1
  have hz : z ≠ 0 := by unfold z; exact_mod_cast Nat.succ_ne_zero n
  refine ⟨a*(C z-Polynomial.X)*C z⁻¹,?_,?_⟩
  · have t : (C z-Polynomial.X).natDegree ≤ 1 := (natDegree_sub_le _ _).trans (by simp)
    have u := (natDegree_mul_le (p:=a) (q:=C z-Polynomial.X)).trans (Nat.add_le_add d t)
    exact natDegree_mul_le.trans (by rw [natDegree_C,Nat.add_zero]; exact u)
  intro i
  rw [e,eval_mul,eval_mul,eval_sub,eval_X,eval_C,eval_C]
  have v : (n.choose i:ℂ)*z = ((n+1).choose i:ℂ)*(z-i) := lift_choose n i
  field_simp
  linear_combination (a.eval (i:ℂ)) * v

theorem Row.add {n : ℕ} {a b : ℂ[X]} (h : Row n r a) (k : Row n r b) :
    Row n r (a+b) := by
  obtain ⟨p,d,e⟩ := h
  obtain ⟨s,l,t⟩ := k
  refine ⟨p+s,(natDegree_add_le _ _).trans (max_le d l),?_⟩
  intro i
  rw [coeff_add,e,t,eval_add,mul_add]

theorem shifted (q r : ℕ) (a : ℂ[X]) (h : a.natDegree ≤ r) :
    Row (q+r) r ((1+Polynomial.X)^q*a) := by
  induction r generalizing q a with
  | zero =>
    let z := a.coeff 0
    have i : a = C z := eq_C_of_natDegree_eq_zero (by omega)
    rw [i]
    refine ⟨C z,by simp,?_⟩
    intro j
    rw [coeff_mul_C,coeff_one_add_X_pow,eval_C,Nat.add_zero]
  | succ r ih =>
    let b := a.divX
    let c := C (a.coeff 0) - b
    have hb : b.natDegree ≤ r := by
      rw [show b = a.divX from rfl,natDegree_divX_eq_natDegree_tsub_one]
      omega
    have hc : c.natDegree ≤ r :=
      (natDegree_sub_le _ _).trans (max_le (by simp) hb)
    have u := ih (q+1) b hb
    obtain ⟨z,d,e⟩ := u
    have v : Row (q+r.succ) r.succ ((1+Polynomial.X)^(q+1)*b) := by
      rw [show q+r.succ=q+1+r by omega]
      exact ⟨z,by omega,e⟩
    have w := (ih q c hc).raise
    rw [show (1+Polynomial.X)^q*a = (1+Polynomial.X)^(q+1)*b + (1+Polynomial.X)^q*c by
      rw [pow_succ]
      calc
        _ = (1+Polynomial.X)^q*(a.divX*Polynomial.X+C (a.coeff 0)) := by rw [divX_mul_X_add]
        _ = _ := by unfold c b; ring]
    exact v.add w

#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.Elimination.Row.raise
#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.Elimination.shifted
end Elimination
end Probe

end
end TasakaFour.EvenRows.Graph.EdgeOrder
