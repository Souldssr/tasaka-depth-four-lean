import FourLayerDiff

/-! A scalar sequence with vanishing eighth difference is determined
by eight values. Compare with a polynomial in the compressed degree. -/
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

theorem propagate {a b : ℕ → ℂ} (h : ∀ n, diff a i n = diff b i n)
    (e : ∀ j < i, a j = b j) : ∀ n, a n = b n := by
  induction i generalizing a b with
  | zero => exact h
  | succ i ih =>
    have u (f : ℕ → ℂ) (k n : ℕ) :
        diff (fun l => f (l+1) - f l) k n = diff f (k+1) n := by
      induction k generalizing n with
      | zero => rfl
      | succ k t =>
        change _ - _ = _
        rw [t,t]
        rfl
    have q : ∀ n, a (n+1)-a n = b (n+1)-b n :=
      ih (a:=fun j => a (j+1)-a j) (b:=fun j => b (j+1)-b j)
        (fun n => by rw [u,u,h]) (fun j l => by rw [e _ (by omega),e _ (by omega)])
    intro n
    induction n with
    | zero => exact e _ (by omega)
    | succ n t => exact sub_left_inj.mp (by simpa only [t] using q n : a (n+1)-b n=b (n+1)-b n)

theorem lower_diff {F : ℂ → ℂ} (p : Cap (r+1) F) :
    Cap r (fun t => F (t+1) - F t) := by
  have u : Cap (r+1) (fun t => F (t+1) - F t) := by
    obtain ⟨P,d,e⟩ := p
    have a : Cap (r+1) (fun t => F (t+1)) :=
      ⟨taylor 1 P,by simpa using d,fun t => by simp only [e,taylor_eval]⟩
    exact a.sub ⟨P,d,e⟩
  have b (i : ℕ) (l : r < i) : extract i (fun t => F (t+1) - F t) = 0 := by
    rw [read_minus,shifted_read p.poly (fun j h => p.zeroAbove (by omega)),
      p.zeroAbove (show r+1 < i+1 by omega),mul_zero,zero_mul,add_zero,sub_self]
  obtain ⟨Q,a,e⟩ := u
  refine ⟨Q,?_,e⟩
  by_contra! g
  have w := b _ g
  rw [funext e,extract_eval] at w
  exact leadingCoeff_ne_zero.mpr (by intro h; rw [h,natDegree_zero] at g; omega : Q ≠ 0) w

theorem diff_poly {F : ℂ → ℂ} (p : Cap r F) (n : ℕ) :
    diff (fun i => F i) (r+1) n = 0 := by
  induction r generalizing F with
  | zero =>
    obtain ⟨P,d,e⟩ := p
    have a := eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero d)
    simp only [diff,e,show ∀ x : ℂ, P.eval x = P.coeff 0 from fun x => by
      conv_lhs => rw [a]
      rw [eval_C],sub_self]
  | succ r ih =>
    have z (k n : ℕ) :
        diff (fun i : ℕ => F ((i:ℂ)+1) - F i) k n =
          diff (fun i => F i) (k+1) n := by
      induction k generalizing n with
      | zero => simp only [diff,Nat.cast_succ]
      | succ k t =>
        change _ - _ = _
        rw [t,t]
        rfl
    rw [← z]
    exact ih (lower_diff p)

#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.Elimination.Layer.propagate
#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.Elimination.Layer.lower_diff
#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.Elimination.Layer.diff_poly
end Layer
end Elimination
end Probe

end
end TasakaFour.EvenRows.Graph.EdgeOrder
