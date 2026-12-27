import FourLayerMixed

/-! Comparing with the point on V=0 having the same T and U on any
open rectangle already detects every mixed reading. -/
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

theorem interval_eq {a b : ℝ} (l : a < b) {s t : ℂ → ℂ} (p : Poly1 s) (q : Poly1 t)
    (e : ∀ x : ℝ, x ∈ Set.Ioo a b → s x = t x) : s = t := by
  have d : Poly1 (fun x => s x - t x) := by
    obtain ⟨P,v⟩ := p
    obtain ⟨Q,w⟩ := q
    exact ⟨P-Q,fun x => by simp only [v,w,eval_sub]⟩
  have h : Set.Infinite ((fun r : ℝ => (r:ℂ)) '' Set.Ioo a b) :=
    (Set.Ioo_infinite l).image Complex.ofReal_injective.injOn
  funext x
  apply sub_eq_zero.mp
  apply d.zeros h _ x
  rintro _ ⟨y,hy,rfl⟩
  exact sub_eq_zero.mpr (e y hy)

theorem poly_row (p : Poly3 g) (i : ℕ) : Poly1 (row g i) := by
  have z : Regular (fun t y _ _ => g t 1 y) := p _ _ _ (.var 0) (.cn 1) (.var 1)
  exact on_line (z.read (extract (2*i))) var1 (cn1 0) (cn1 0)

theorem level_row (p : Grade k g) (l : i ≤ k) {r : ℂ} (u : r ≠ 0) :
    extract (2*i) (fun t => g t r 0) = (r^2)^(k-i) * entry g i 0 := by
  have e := read_dilate (2*i) (on_line p.poly var1 (cn1 r) (cn1 0)) r
  have w (t : ℂ) : g (r*t) r 0 = r^(2*k)*g t 1 0 := by
    simpa only [mul_one,mul_zero] using p.scale r t 1 0
  simp only [w,read_mul] at e
  apply mul_left_cancel₀ (pow_ne_zero (2*i) u)
  rw [← e,entry,Nat.mul_zero,extract_zero (poly_row p.poly _),← mul_assoc,← pow_mul,
    ← pow_add,show 2*i+2*(k-i)=2*k by omega]
  rfl

def radius (y : ℝ) := Real.sqrt (1-y+y^2)

theorem radius_eq (y : ℝ) :
    (radius y : ℂ)^2 = 1-(y:ℂ)+(y:ℂ)^2 ∧ (radius y : ℂ) ≠ 0 := by
  have n : 0 < 1-y+y^2 := by nlinarith [sq_nonneg (y-1/2)]
  exact ⟨by exact_mod_cast (Real.sq_sqrt n.le),
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr n).ne'⟩

theorem level_test (p : Grade k g) {a b c d : ℝ} (l : a < b) (v : c < d)
    (w : ∀ t ∈ Set.Ioo a b, ∀ y ∈ Set.Ioo c d, g t 1 y = g t (radius y) 0) :
    MixedTest k g := by
  intro i j s
  have h : i ≤ k := by have := s.2.1; omega
  have z : row g i = basic (k-i) (entry g i 0) 0 1 := by
    apply interval_eq v (poly_row p.poly _) (on_line (gradeBasic _ _).poly (cn1 0) (cn1 1) var1)
    intro y hy
    have u := interval_eq l (on_line p.poly var1 (cn1 1) (cn1 y))
      (on_line p.poly var1 (cn1 (radius y)) (cn1 0)) (fun t ht => w t ht y hy)
    rw [row,u,level_row p h (radius_eq y).2,(radius_eq y).1]
    simp [basic]
  rw [Mixed,entry,z,sub_self]

#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.Elimination.Layer.interval_eq
#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.Elimination.Layer.level_row
#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.Elimination.Layer.radius_eq
#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.Elimination.Layer.level_test
end Layer
end Elimination
end Probe

end
end TasakaFour.EvenRows.Graph.EdgeOrder
