import FourReflectPascal

/-! A gap in the even powers suffices. Only the two middle blocks
are interpolated. There is no bound on the degree of the last block. -/
namespace TasakaFour.EvenRows.Graph.EdgeOrder
noncomputable section
open Finset BrownThree Polynomial
variable {f g : Tri}

namespace Probe
namespace Elimination
open Drift
variable {q r m j : ℕ}

def Cap (r : ℕ) (a : ℂ → ℂ) : Prop :=
  ∃ p : ℂ[X], p.natDegree ≤ r ∧ ∀ u, a u = p.eval u

variable {a b c d : ℂ → ℂ}

theorem Cap.poly (p : Cap r a) : Poly1 a := by
  obtain ⟨s,_,e⟩ := p
  exact ⟨s,e⟩

theorem Cap.zeroAbove (p : Cap r a) (v : r < j) : extract j a = 0 := by
  obtain ⟨s,l,e⟩ := p
  rw [funext e,extract_eval,coeff_eq_zero_of_natDegree_lt (l.trans_lt v)]

theorem Cap.flip (p : Cap r a) : Cap r (fun u => a (-u)) := by
  obtain ⟨s,l,e⟩ := p
  refine ⟨s.comp (-Polynomial.X),natDegree_comp_le.trans ?_,?_⟩
  · simpa using l
  intro u
  simp only [eval_comp,eval_neg,eval_X,e]

theorem Cap.add (p : Cap r a) (l : Cap r b) : Cap r (fun u => a u + b u) := by
  obtain ⟨s,i,e⟩ := p
  obtain ⟨t,k,w⟩ := l
  exact ⟨s+t,(natDegree_add_le _ _).trans (max_le i k),fun u => by simp only [e,w,eval_add]⟩

theorem scaled (q : ℕ) (p : Cap r a) :
    ∃ z : ℂ[X], z.natDegree ≤ r ∧ ∀ i : ℕ,
      extract i (fun u => (1+u)^q*a u) = ((q+r).choose i:ℂ)*z.eval (i:ℂ) := by
  obtain ⟨s,l,e⟩ := p
  obtain ⟨z,h,v⟩ := shifted q r s l
  have t : (fun u => (1+u)^q*a u) = fun u => ((1+Polynomial.X)^q*s).eval u := by
    funext u
    rw [e,eval_mul,eval_pow,eval_add,eval_one,eval_X]
  exact ⟨z,h,fun i => by rw [t,extract_eval,v]⟩

theorem middle (p : Cap r b) (t : Cap r c) (q : ℕ) :
    ∃ z : ℂ[X], z.natDegree ≤ r ∧ ∀ i : ℕ, Even i →
      extract i (fun u => (1+u)^q*b u + (1-u)^q*c u) =
        ((q+r).choose i:ℂ)*z.eval (i:ℂ) := by
  obtain ⟨z,h,e⟩ := scaled q (p.add t.flip)
  refine ⟨z,h,?_⟩
  intro i l
  let B : ℂ → ℂ := fun u => (1+u)^q*b u
  let A : ℂ → ℂ := fun u => (1+u)^q*c (-u)
  have v : Poly1 A := by
    obtain ⟨s,hs⟩ := t.flip.poly
    exact ⟨(1+Polynomial.X)^q*s,fun u => by
      rw [eval_mul,eval_pow,eval_add,eval_one,eval_X,← hs]⟩
  have y := e i
  rw [← y,show (fun u => (1+u)^q*(b u+c (-u))) = B+A by
    funext u; exact mul_add _ _ _,map_add]
  have w : (fun u => (1+u)^q*b u + (1-u)^q*c u) = B + (fun u => A (-u)) := by
    funext u
    simp only [B,A,Pi.add_apply,neg_neg,sub_eq_add_neg]
  rw [w,map_add,opposite_read v,l.neg_one_pow,mul_one]

theorem interpolate {z : ℂ[X]} (h : z.natDegree ≤ r) (g : 3*r+3 < q)
    (e : ∀ i : ℕ, Even i → r+1 < i → i < q → ((q+1+r).choose i : ℂ)*z.eval (i:ℂ) = 0) :
    z = 0 := by
  let k (j : Fin (r+1)) := 2*(r/2+1+r%2+j.val)
  have inj : Function.Injective (fun j => (k j : ℂ)) := by
    intro u v eq
    change (k u:ℂ) = (k v:ℂ) at eq
    have w : k u = k v := by exact_mod_cast eq
    unfold k at w
    exact Fin.ext (by omega)
  apply eq_zero_of_natDegree_lt_card_of_eval_eq_zero z inj _ (by simp; omega)
  intro j
  have ev : Even (k j) := by unfold k; exact even_two_mul _
  have l : k j < q := by unfold k; omega
  have x := e (k j) ev (by unfold k; omega) l
  exact (mul_eq_zero.mp x).resolve_left (by
    exact_mod_cast (Nat.choose_pos (by omega : k j ≤ q+1+r)).ne')

theorem gap (pa : Cap (r+1) a) (pb : Cap r b) (pc : Cap r c) (pd : Poly1 d)
    (even : ∀ u, a (-u) = a u) (g : 3*r+3 < q)
    (e : ∀ u, a u = ((1+u)^(q+1)*b u + (1-u)^(q+1)*c u) + u^q*d u) :
    ∀ u, a u = 0 := by
  obtain ⟨z,h,v⟩ := middle pb pc (q+1)
  have s (i : ℕ) (l : Even i) (u : i < q) :
      extract i a = ((q+1+r).choose i:ℂ)*z.eval (i:ℂ) := by
    have w : a = (fun t => (1+t)^(q+1)*b t + (1-t)^(q+1)*c t) +
        (fun t => t^q*d t) := funext e
    rw [w,map_add,extract_low pd u,add_zero,v i l]
  have zero := interpolate h g fun i l t u => (s i l u).symm.trans (pa.zeroAbove t)
  apply extract_ext pa.poly
  intro i
  by_cases t : r+1 < i
  · exact pa.zeroAbove t
  rcases Nat.even_or_odd i with l|l
  · rw [s i l (by omega),zero,eval_zero,mul_zero]
  have w := opposite_read pa.poly i
  rw [funext even,l.neg_one_pow] at w
  linear_combination w / 2

#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.Elimination.middle
#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.Elimination.interpolate
#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.Elimination.gap
end Elimination
end Probe

end
end TasakaFour.EvenRows.Graph.EdgeOrder
