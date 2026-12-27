import FourCost

/-! # Counting after recording the edge differences -/
namespace TasakaFour.Column

def cutoff (n : ℕ) := (3*n-1)/8
def prefixPart (n : ℕ) := n-cutoff n-1
def endPart (n : ℕ) := 3*n/7-2
def excess (n : ℕ) := 3*cutoff n-n

set_option maxHeartbeats 1800000 in
private theorem polynomial_bound {n : ℕ} (hn : 35 ≤ n) :
    4*(prefixPart n)^3+6*(prefixPart n)^2+18+
    12*(endPart n+2)^3+36*(excess n+2)^3 + 6*n+16 ≤ 2*n^3+3*n^2 := by
  obtain ⟨t,rfl⟩ : ∃ t, n=t+35 := ⟨n-35,by omega⟩
  obtain ⟨u,hu,hl,hp⟩ : ∃ u : ℕ, u ≤ 7 ∧
      8*prefixPart (t+35) = 5*t+168+u ∧
      8*(excess (t+35)+2)+3*u = t+48 := by
    exact ⟨(3*(t+35)-1)%8,by unfold prefixPart excess cutoff; omega⟩
  have he : 7*(endPart (t+35)+2) ≤ 3*(t+35) := by unfold endPart; omega
  interval_cases u <;>
    nlinarith only [congrArg (fun x : ℕ => x^2) hl,congrArg (fun x : ℕ => x^3) hl,
      congrArg (fun x : ℕ => x^3) hp,congrArg (fun x : ℕ => x^2) hp,hp,
      Nat.pow_le_pow_left he 3,Nat.zero_le t,Nat.zero_le (t^2),Nat.zero_le (t^3)]

theorem edge_cost {n : ℕ} (hn : 35 ≤ n) :
    2*countOOS (prefixPart n) + (endPart n+3).choose 3 + 3*(excess n+3).choose 3 ≤
      countOOS n := by
  have u (r : ℕ) : 6*((r+3).choose 3) ≤ (r+2)^3 := by
    rw [quad_count]
    nlinarith
  have a := (oos_bounds n).1
  have b := (oos_bounds (prefixPart n)).2
  have c := u (endPart n)
  have d := u (excess n)
  have e := polynomial_bound hn
  omega

theorem parameters {n : ℕ} (hn : 35 ≤ n) :
    n+excess n=3*cutoff n ∧ 3*excess n < cutoff n ∧
    n-prefixPart n=cutoff n+1 ∧ endPart n+2 = 3*n/7 := by
  unfold excess prefixPart cutoff endPart
  omega

#print axioms TasakaFour.Column.edge_cost
end TasakaFour.Column
