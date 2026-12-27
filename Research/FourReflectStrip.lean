import FourReflectDelta

/-! Recover a common V-power from the even y-coefficients at x=1.
After stripping delta^(2*i), the next reading is exactly the value
of the quotient at y=0. -/
namespace TasakaFour.EvenRows.Graph.EdgeOrder
noncomputable section
open Finset BrownThree Polynomial
variable {f g : Tri}

namespace Probe
namespace Elimination
open Drift
variable {q r m j : ℕ}

variable {a b i k : ℕ}

def HasT (a : ℕ) (g : Tri) : Prop := DivBy g (fun t _ _ => t^(2*a))
def HasV (a : ℕ) (g : Tri) : Prop := DivBy g (fun _ x y => delta x y^(2*a))

theorem zeroV (a : ℕ) : HasV a 0 :=
  ⟨(grade_delta a).poly,0,fun _ _ _ _ _ _ => Poly.cn 0,fun t x y => by simp⟩

theorem zeroT (a : ℕ) : HasT a 0 :=
  ⟨(grade_power a).poly,0,fun _ _ _ _ _ _ => Poly.cn 0,fun t x y => by simp⟩

theorem readV (p : Poly3 g) (e : ∀ t x y, f t x y = delta x y^(2*i)*g t x y) (t : ℂ) :
    extract (2*i) (f t 1) = g t 1 0 := by
  have u : Poly3 (fun t x y => (x-y)^(2*i)*g t x y) :=
    fun _ _ _ l r s => ((r.sub s).pow _).mul (p _ _ _ l r s)
  have w : Poly1 (fun y => (1-y)^(2*i)*g t 1 y) := on_line u (cn1 t) (cn1 1) var1
  have z : f t 1 = (fun y => y^(2*i)*((1-y)^(2*i)*g t 1 y)) := by
    funext y
    rw [e,delta,one_mul,mul_pow,mul_assoc]
  rw [z]
  simpa only [Nat.add_zero,extract_zero w,sub_zero,one_pow,one_mul] using extract_shift w (2*i) 0

theorem throughV (p : Grade k g) (e : ∀ t x y, f t x y = delta x y^(2*i)*g t x y)
    (a : i ≤ b) (h : ∀ j < b, 3*j ≤ k+3*i → ∀ t, extract (2*j) (f t 1) = 0) : HasV b f := by
  induction k using Nat.strong_induction_on generalizing g i with
  | h k ih =>
    rcases a.eq_or_lt with rfl|l
    · exact ⟨(grade_delta _).poly,g,p.poly,e⟩
    have z (t : ℂ) : g t 1 0 = 0 := (readV p.poly e t).symm.trans (h i l (by omega) t)
    have v (t x : ℂ) : g t x 0 = 0 := by
      apply cancel_off (on_line p.poly (cn1 t) var1 (cn1 0)) _ x
      intro c hc
      have w := p.scale c (t/c) 1 0
      rwa [mul_div_cancel₀ _ hc,mul_one,mul_zero,z,mul_zero] at w
    rcases p.divide gradeV (by norm_num [delta]) (dropV p.toInvariant v) with d|⟨_,m,s,w⟩
    · have y : f = 0 := by
        funext t x y
        rw [e,d]
        simp
      rw [y]
      exact zeroV _
    refine ih (k-3) (by omega) (i:=i+1) s ?_ (by omega) ?_
    · intro t x y
      rw [e,w,show 2*(i+1)=2*i+2 by omega,pow_add,mul_assoc]
    exact fun j m d => h j m (by omega)

theorem lowV (p : Grade k g) (h : ∀ j < b, 3*j ≤ k → ∀ t, extract (2*j) (g t 1) = 0) :
    HasV b g := throughV p (i:=0) (by simp) (Nat.zero_le b) (by simpa using h)

#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.Elimination.readV
#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.Elimination.lowV
end Elimination
end Probe

end
end TasakaFour.EvenRows.Graph.EdgeOrder
