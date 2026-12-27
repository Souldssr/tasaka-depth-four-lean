import FourReflectLeading

/-! Exact degree contributed on a y-line by the nine linear
factors of the shell, with multiplicities at 0 and x. -/
namespace TasakaFour.EvenRows.Graph.EdgeOrder
noncomputable section
open Finset BrownThree Polynomial
variable {f g : Tri}

namespace Probe
namespace Elimination
open Drift
variable {q r m j : ℕ}

def Bar (n : ℕ) (F : ℂ → ℂ) : Prop :=
  ∃ P : ℂ[X], P.Monic ∧ P.natDegree = n ∧ ∀ y, F y = P.eval y

theorem bar (x : ℂ) : Bar 1 (fun y => y-x) :=
  ⟨Polynomial.X-C x,monic_X_sub_C _,natDegree_X_sub_C _,fun y => by simp⟩

theorem Bar.mul {F G : ℂ → ℂ} (h : Bar r F) (l : Bar q G) :
    Bar (r+q) (fun y => F y * G y) := by
  obtain ⟨P,b,e,z⟩ := h
  obtain ⟨Q,c,v,w⟩ := l
  exact ⟨P*Q,b.mul c,by rw [natDegree_mul b.ne_zero c.ne_zero,e,v],
    fun y => by simp only [eval_mul,z,w]⟩

theorem Bar.pow {F : ℂ → ℂ} (h : Bar r F) (n : ℕ) : Bar (n*r) (fun y => F y^n) := by
  obtain ⟨P,b,e,z⟩ := h
  exact ⟨P^n,b.pow n,by rw [b.natDegree_pow,e],fun y => by simp only [eval_pow,z]⟩

theorem Bar.lower {F G : ℂ → ℂ} (h : Bar r F) (p : Poly1 G)
    (v : Top f j) {x y t : ℂ} (z : f t x y ≠ 0)
    (e : ∀ a, f t x a = F a * G a) : r ≤ j := by
  obtain ⟨P,b,k,u⟩ := h
  obtain ⟨Q,w⟩ := p
  have m (a : ℂ) : f t x a = (P*Q).eval a := by rw [e,u,w,eval_mul]
  have n : Q ≠ 0 := by
    rintro rfl
    exact z (by rw [m,mul_zero,eval_zero])
  have l : (P*Q).natDegree ≤ j := by
    by_contra! a
    have d := v.2 t x _ a
    rw [funext m,extract_eval] at d
    exact (leadingCoeff_ne_zero.mpr (mul_ne_zero b.ne_zero n)) d
  rw [natDegree_mul b.ne_zero n,k] at l
  omega

theorem ninth {a : ℕ} (p : Poly3 g)
    (e : ∀ t x y, f t x y = delta x y^(2*a)*g t x y)
    (v : Top (dress f) j) (w : dress f ≠ 0) : 4*a+9 ≤ j := by
  obtain ⟨t,x,y,z⟩ : ∃ t x y, dress f t x y ≠ 0 := by
    by_contra! r
    exact w (funext fun t => funext fun x => funext fun y => r t x y)
  have u := (bar 0).mul (bar x)
  have d := ((u.mul (bar (-x))).mul (bar (2*x))).mul (bar (x/2))
  have l := ((bar t).mul (bar (-t))).mul ((bar (x+t)).mul (bar (x-t)))
  have b := (u.pow (2*a)).mul (d.mul l)
  have i := mul1 ((-2)*x^(2*a+1)*t*(t^2-x^2)) (on_line p (cn1 t) (cn1 x) var1)
  rw [show 4*a+9 = 2*a*(1+1)+(1+1+1+1+1+(1+1+(1+1))) by omega]
  apply b.lower i v z
  intro c
  have h : (c-0)*(c-x) = -(c*(x-c)) := by ring
  rw [dress,e,h,show (-(c*(x-c)))^(2*a) = (c*(x-c))^(2*a) by rw [pow_mul,neg_sq,← pow_mul]]
  simp only [delta,show x*c*(x-c) = x*(c*(x-c)) by ring,mul_pow,pow_succ]
  unfold shell disc fence
  ring

#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.Elimination.ninth
end Elimination
end Probe

end
end TasakaFour.EvenRows.Graph.EdgeOrder
