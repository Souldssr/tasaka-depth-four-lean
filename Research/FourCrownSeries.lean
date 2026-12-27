import FourCrownMod

/-! The scaling parameter separates independent complex coefficients at
different powers of the quadratic. There is no bound on the series length. -/
namespace TasakaFour.EvenRows.Graph.EdgeOrder
noncomputable section
open Finset BrownThree
variable {f g : Tri}

namespace Probe

variable {s n k : ℕ}

def Mode.degree (r : Mode) : ℕ := r.t + r.u + 3*r.v

def series (r : Fin s → Mode) (a : Fin n → Fin s → ℂ) : Tri := fun t x y =>
  ∑ i, expansion i.val r (a i) t x y

theorem wave_scale (m : ℕ) (r : Mode) (t x y l : ℂ) :
    wave m r (l*t) (l*x) (l*y) = wave m r t x y * l^(2*(m+r.degree)) := by
  have q : (l*t)^2+(l*x)^2+(l*y)^2+(l*x-l*y)^2 =
      (t^2+x^2+y^2+(x-y)^2)*l^2 := by ring
  have u : (l*x)^2-l*x*(l*y)+(l*y)^2 = (x^2-x*y+y^2)*l^2 := by ring
  have v : (l*x*(l*y)*(l*x-l*y))^2 = (x*y*(x-y))^2*l^6 := by ring
  have w : (l*t)^2 = t^2*l^2 := by ring
  unfold wave
  rw [q,v,u,w,Mode.degree]
  simp only [mul_pow,← pow_mul]
  ring

theorem test_linear (g : Fin n → Tri) (a : Fin n → ℂ) (b c d : ℂ) :
    test (dress (fun t x y => ∑ i, g i t x y * a i)) b c d =
      ∑ i, test (dress (g i)) b c d * a i := by
  let f : Tri := fun t x y => ∑ i, g i t x y * a i
  have v (t x y : ℂ) : dress f t x y = ∑ i, dress (g i) t x y * a i := by
    simp only [dress,f,mul_sum,mul_assoc]
  have z (i j p x y : ℂ) : eight (dress f) i j p x y =
      ∑ l, eight (dress (g l)) i j p x y * a l := by
    have w (t : ℂ) : four (dress f) t p x y =
        ∑ l, four (dress (g l)) t p x y * a l := by
      simp only [four,v,add_mul,sum_add_distrib]
    simp only [eight,w,add_mul,mul_sum,sum_add_distrib,mul_assoc]
  change test (dress f) b c d = _
  simp only [test,z,add_mul,sub_mul,sum_add_distrib,sum_sub_distrib]

open Polynomial in
theorem unique (a : Fin n → ℂ) (k : ℕ)
    (h : ∀ u : ℂ, ∑ i, a i * u^(2*(i.val+k)) = 0) : a = 0 := by
  have e : (∑ j, C (a j) * Polynomial.X^(2*(j.val+k)) : ℂ[X]) = 0 := by
    apply Polynomial.funext
    intro x
    simpa only [eval_finsetSum,eval_mul,eval_C,eval_pow,eval_X,eval_zero] using h x
  funext i
  have he := congrArg (fun p : ℂ[X] => p.coeff (2*(i.val+k))) e
  have test (j : Fin n) : 2*(i.val+k) = 2*(j.val+k) ↔ i = j := by
    rw [← Fin.val_inj]
    omega
  simpa only [finsetSum_coeff,coeff_C_mul_X_pow,test,coeff_zero,sum_ite_eq,mem_univ,
    ite_true,Pi.zero_apply] using he

theorem series_zero {r : Fin s → Mode} (deg : ∀ j, (r j).degree = k)
    (inj : ∀ (m : ℕ) (v : Fin s → ℂ),
      (∀ b c d, test (dress (expansion m r v)) b c d = 0) → v = 0)
    (a : Fin n → Fin s → ℂ) (h : Residue (series r a)) : a = 0 := by
  funext i
  apply inj i.val (a i)
  intro b c d
  let G (j : Fin n) := expansion j.val r (a j)
  have z (u : ℂ) : test (dress (zoom (series r a) u)) b c d = 0 := by
    rw [test_eq]
    by_cases e : u = 0
    · have hz : zoom (series r a) u = fun _ _ _ => 0 := by
        funext t x y
        simp only [zoom,e,zero_mul,h.origin]
      rw [hz]
      simp [balance,lead,around,dress]
    rw [(h.zoomed u e).sum,mul_zero]
  have sep (u : ℂ) : zoom (series r a) u =
      fun t x y => ∑ j, G j t x y * u^(2*(j.val+k)) := by
    funext t x y
    simp only [zoom,series,G,expansion,wave_scale,deg,sum_mul]
    apply sum_congr rfl
    intro l _
    apply sum_congr rfl
    intro j _
    ring
  have y := unique (fun j => test (dress (G j)) b c d) k (fun u => by
    have e := z u
    rw [sep,test_linear] at e
    exact e)
  exact congrFun y i

#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.series_zero
end Probe

end
end TasakaFour.EvenRows.Graph.EdgeOrder
