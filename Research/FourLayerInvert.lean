import FourLayerTableA
import FourLayerTableB

/-! Eliminate the four pure T,U modes nearest the origin. The signed
cofactor combination leaves a polynomial strictly positive for k=n+3. -/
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

def lineRead (n : ℕ) (A B C D : ℂ) (u : ℂ) (s : ℕ) :=
  (5*scan (probe 0 u) s n)*A + (5*scan (probe 1 u) s n)*B +
  (5*scan (probe 2 u) s n)*C + (5*scan (probe 3 u) s n)*D

def obstruct {R : Type} [CommRing R] (k : R) :=
  10*k^6 + 45*k^5 + 678*k^4 + 5647*k^3 + 41432*k^2 + 134252*k + 122064

set_option maxRecDepth 8000 in
theorem obstruct_ne (n : ℕ) : obstruct (n:ℂ) ≠ 0 := by
  unfold obstruct
  have e (a b c d e f z : ℕ) (l : 0 < z) :
      (a:ℂ)*n^6 + b*n^5 + c*n^4 + d*n^3 + e*n^2 + f*n + z ≠ 0 := by
    exact_mod_cast (show a*n^6+b*n^5+c*n^4+d*n^3+e*n^2+f*n+z ≠ 0 by omega)
  simpa only [Nat.cast_ofNat] using e 10 45 678 5647 41432 134252 122064 (by decide)

set_option maxHeartbeats 2400000 in
theorem invert (n : ℕ) (A B C D : ℂ)
    (h0 : lineRead n A B C D 2 12 = 0)
    (h1 : lineRead n A B C D 2 10 = 0)
    (h2 : lineRead n A B C D 2 8 = 0)
    (h3 : lineRead n A B C D 3 8 = 0) :
    A = 0 ∧ B = 0 ∧ C = 0 ∧ D = 0 := by
  rw [lineRead,curve00,curve01,curve02,curve03] at h0
  rw [lineRead,curve10,curve11,curve12,curve13] at h1
  rw [lineRead,curve20,curve21,curve22,curve23] at h2
  rw [lineRead,curve30,curve31,curve32,curve33] at h3
  norm_num [p00,p01,p02,p03,p10,p11,p12,p13,p20,p21,p22,p23,p30,p31,p32,p33,
    horner] at h0 h1 h2 h3
  have e (q : ℕ) (l : 0 < q) : (2:ℂ)*n+q ≠ 0 := by
    exact_mod_cast (show 2*n+q ≠ 0 by omega)
  have v := obstruct_ne (n+3)
  rw [Nat.cast_add,Nat.cast_ofNat] at v
  have a : A = 0 := by
    apply mul_left_cancel₀ (mul_ne_zero (mul_ne_zero (mul_ne_zero
      (mul_ne_zero (by norm_num : (4800:ℂ) ≠ 0) (e 13 (by decide))) (e 11 (by decide)))
        (pow_ne_zero 2 (e 9 (by decide)))) v)
    simp only [obstruct,Nat.cast_ofNat]
    linear_combination
      (169557300 + 189718650*(n:ℂ) + 89935250*(n:ℂ)^2 + 24027875*(n:ℂ)^3 + 4071325*(n:ℂ)^4 + 455850*(n:ℂ)^5 + 31500*(n:ℂ)^6 + 1000*(n:ℂ)^7)*h0 +
      (-4864860 - 4395330*(n:ℂ) - 1619130*(n:ℂ)^2 - 306300*(n:ℂ)^3 - 29880*(n:ℂ)^4 - 1200*(n:ℂ)^5)*h1 +
      (-1976832 - 1102848*(n:ℂ) - 202752*(n:ℂ)^2 - 12288*(n:ℂ)^3)*h2 +
      (33462 + 18668*(n:ℂ) + 3432*(n:ℂ)^2 + 208*(n:ℂ)^3)*h3
  have b : B = 0 := by
    apply mul_left_cancel₀ (mul_ne_zero (by norm_num : (5760:ℂ) ≠ 0) (e 13 (by decide)))
    rw [a] at h0
    simp only [Nat.cast_ofNat]
    linear_combination h0
  have c : C = 0 := by
    apply mul_left_cancel₀ (mul_ne_zero (by norm_num : (57600:ℂ) ≠ 0) (e 11 (by decide)))
    rw [a,b] at h1
    simp only [Nat.cast_ofNat]
    linear_combination h1
  have d : D = 0 := by
    apply mul_left_cancel₀ (mul_ne_zero (by norm_num : (524160:ℂ) ≠ 0) (e 9 (by decide)))
    rw [a,b,c] at h2
    simp only [Nat.cast_ofNat]
    linear_combination h2
  exact ⟨a,b,c,d⟩

#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.Elimination.Layer.obstruct_ne
#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.Elimination.Layer.invert
end Layer
end Elimination
end Probe

end
end TasakaFour.EvenRows.Graph.EdgeOrder
