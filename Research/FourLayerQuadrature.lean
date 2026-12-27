import FourLayerDiff

/-! Integer weights extract a coefficient from any complex polynomial of
degree at most 29. Their action is checked on all thirty monomials. -/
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

def zsum (f : ℕ → ℤ) : ℕ → ℤ
  | 0 => 0
  | i+1 => zsum f i + f i

def every (f : ℕ → Bool) : ℕ → Bool
  | 0 => true
  | i+1 => every f i && f i

theorem get_every {f : ℕ → Bool} (p : every f n = true) (a : i < n) : f i = true := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [every,Bool.and_eq_true] at p
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ a) with e|e
    · exact e.symm ▸ p.2
    exact ih p.1 e

theorem zsum_eq (f : ℕ → ℤ) (n : ℕ) :
    (zsum f n : ℂ) = ∑ i ∈ range n, (f i : ℂ) := by
  induction n with
  | zero => simp [zsum]
  | succ n ih => rw [zsum,Int.cast_add,ih,sum_range_succ]

def denom : ℤ := 8841761993739701954543616000000

def valid (w : ℕ → ℤ) (s : ℕ) : Bool :=
  every (fun j => zsum (fun i => w i * (i:ℤ)^j) 30 ==
    (if j = s then denom else 0)) 30

theorem weighted_read {F : ℂ → ℂ} {w : ℕ → ℤ} {s : ℕ} (a : valid w s = true)
    (l : s < 30) (p : Cap 29 F) :
    (denom:ℂ) * extract s F = ∑ i ∈ range 30, (w i:ℂ) * F i := by
  obtain ⟨P,d,e⟩ := p
  have u (j : ℕ) (b : j < 30) :
      (∑ i ∈ range 30, (w i:ℂ)*(i:ℂ)^j) = if j = s then (denom:ℂ) else 0 := by
    unfold valid at a
    have h := get_every a b
    have v : zsum (fun i => w i*(i:ℤ)^j) 30 = if j = s then denom else 0 :=
      eq_of_beq h
    have k := congrArg (Int.cast (R:=ℂ)) v
    simpa only [zsum_eq,Int.cast_mul,Int.cast_pow,Int.cast_natCast,apply_ite,Int.cast_zero] using k
  have b : P.natDegree < 30 := by omega
  rw [funext e,extract_eval]
  simp only [eval_eq_sum_range' b,mul_sum]
  rw [sum_comm]
  have y (j : ℕ) (a : j ∈ range 30) :
      (∑ i ∈ range 30, (w i:ℂ)*(P.coeff j*(i:ℂ)^j)) =
      (if j = s then (denom:ℂ) else 0) * P.coeff j := by
    rw [← u j (mem_range.mp a),sum_mul]
    apply sum_congr rfl
    intro i _
    ring
  rw [sum_congr rfl y,sum_eq_single_of_mem s (mem_range.mpr l),ite_eq_left rfl]
  intro j _ ne
  rw [ite_eq_right ne,zero_mul]

#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.Elimination.Layer.weighted_read
end Layer
end Elimination
end Probe

end
end TasakaFour.EvenRows.Graph.EdgeOrder
