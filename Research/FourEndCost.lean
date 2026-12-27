import FourLayerEnds

/-!
# Adding the first nonzero last-face coordinates

In a symmetric layer it suffices to read (0,l,n-D-l,D), with l+1 ≤
(n+3)/7 and ceil((3n+2)/7) ≤ D ≤ n+1-floor(3n/7).
The entire rectangle fits in the remaining dimension even when we
use the earlier upper bounds on the other tests.
-/
namespace TasakaFour.Column
noncomputable section
open LinearMap Module
variable {n : ℕ}

def startD (n : ℕ) := (3*n+8)/7
def spanD (n : ℕ) := n+2-3*n/7-startD n
def spanL (n : ℕ) := (n+3)/7
abbrev EndIndex (n : ℕ) := Fin (spanL n) × Fin (spanD n)

set_option maxHeartbeats 2200000 in
private theorem polynomial (hn : 48 ≤ n) :
    4*(prefixPart n)^3+6*(prefixPart n)^2+18+
    12*(endPart n+2)^3+36*(excess n+2)^3 + 6*n+16 + 72*(spanL n*spanD n) ≤
      2*n^3+3*n^2 + 12*prefixPart n := by
  by_cases h : n < 64
  · interval_cases n <;> decide
  obtain ⟨t,rfl⟩ : ∃ t, n=t+64 := ⟨n-64,by omega⟩
  obtain ⟨u,hu,hl,hp⟩ : ∃ u : ℕ, u ≤ 7 ∧
      8*prefixPart (t+64) = 5*t+313+u ∧
      8*(excess (t+64)+2)+3*u = t+77 := by
    exact ⟨(3*(t+64)-1)%8,by unfold prefixPart excess cutoff; omega⟩
  have he : 7*(endPart (t+64)+2) ≤ 3*(t+64) := by unfold endPart; omega
  have hd : 7*spanD (t+64) ≤ t+64+18 := by unfold spanD startD; omega
  have hw : 7*spanL (t+64) ≤ t+64+3 := by unfold spanL; omega
  interval_cases u <;>
    nlinarith only [congrArg (fun x : ℕ => x^2) hl,congrArg (fun x : ℕ => x^3) hl,
      congrArg (fun x : ℕ => x^3) hp,congrArg (fun x : ℕ => x^2) hp,hp,hl,
      Nat.pow_le_pow_left he 3,Nat.mul_le_mul hw hd,Nat.zero_le t,Nat.zero_le (t^2),Nat.zero_le (t^3)]

theorem end_cost (hn : 48 ≤ n) :
    2*countOOS (prefixPart n) + (endPart n+3).choose 3 + 3*(excess n+3).choose 3 +
    spanL n * spanD n ≤ countOOS n := by
  have u (r : ℕ) : 6*((r+3).choose 3) ≤ (r+2)^3 := by
    rw [quad_count]
    nlinarith
  have a := (oos_bounds n).1
  have b := (oos_bounds (prefixPart n)).2
  have c := u (endPart n)
  have d := u (excess n)
  have e := polynomial hn
  omega

theorem end_fits (hn : 48 ≤ n) : Fintype.card (EndIndex n) ≤ need n := by
  have h₁ : finrank ℚ (range (screening n)) ≤
      2*countOOS (prefixPart n) + (endPart n+3).choose 3 :=
    (Submodule.finrank_le (range (screening n))).trans_eq
      (dim_target (prefixPart n) (endPart n))
  obtain ⟨ep,hp,_⟩ := parameters (n:=n) (by omega)
  have h₂ := bounded_dim ep hp
  rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_fin]
  unfold need used lowDim
  have := end_cost hn
  omega

#print axioms TasakaFour.Column.end_fits

end
end TasakaFour.Column
