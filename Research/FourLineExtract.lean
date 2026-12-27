import FourTripleSpecial

/-! # Linear coefficient readings on lines and a constancy criterion -/
namespace TasakaFour.EvenRows
noncomputable section
open Finset BrownThree
namespace Graph
variable {n : ℕ} {u : Quad n} {v : Rows n}
variable {K : ℕ → Bi}
namespace EdgeOrder
abbrev Box := ℂ → ℂ → ℂ → ℂ → ℂ
variable {F G : Box} {f g : Tri} {i j k m : ℕ}
open Polynomial

def sample : ℂ[X] →ₗ[ℂ] (ℂ → ℂ) where
  toFun p t := p.eval t
  map_add' _ _ := by funext t; exact eval_add
  map_smul' _ _ := by funext t; exact eval_smul _ _ _

theorem sample_sec : ∃ h : (ℂ → ℂ) →ₗ[ℂ] ℂ[X], h ∘ₗ sample = LinearMap.id := by
  apply LinearMap.exists_leftInverse_of_injective
  apply LinearMap.ker_eq_bot.mpr
  intro p q e
  exact Polynomial.funext (fun t => congrFun e t)

def extract (k : ℕ) : (ℂ → ℂ) →ₗ[ℂ] ℂ where
  toFun f := (sample_sec.choose f).coeff k
  map_add' _ _ := by rw [map_add,coeff_add]
  map_smul' _ _ := by rw [map_smul,coeff_smul]; rfl

theorem extract_eval (k : ℕ) (p : ℂ[X]) :
    extract k (fun t => p.eval t) = p.coeff k := by
  change ((sample_sec.choose ∘ₗ sample) p).coeff k = _
  rw [sample_sec.choose_spec]
  rfl

variable {h : ℂ → ℂ}
theorem extract_zero (p : Poly1 h) : extract 0 h = h 0 := by
  obtain ⟨q,hq⟩ := p
  rw [funext hq,extract_eval,coeff_zero_eq_eval_zero]

theorem extract_shift (p : Poly1 h) (k i : ℕ) :
    extract (k+i) (fun t => t^k*h t) = extract i h := by
  obtain ⟨q,hq⟩ := p
  have e : (fun t => t^k*h t) = fun t => (q * Polynomial.X^k).eval t := by
    funext t
    rw [hq,eval_mul,eval_pow,eval_X,mul_comm]
  rw [e,extract_eval,add_comm,coeff_mul_X_pow,funext hq,extract_eval]

theorem extract_low (p : Poly1 h) (e : i<k) :
    extract i (fun t => t^k*h t) = 0 := by
  obtain ⟨q,hq⟩ := p
  have a : (fun t => t^k*h t) = fun t => (q * Polynomial.X^k).eval t := by
    funext t
    rw [hq,eval_mul,eval_pow,eval_X,mul_comm]
  rw [a,extract_eval,coeff_mul_X_pow',ite_eq_right (by omega)]

theorem slope_zero (p : Poly1 h) (e : ∀ x, extract 1 (fun t => h (x+t)) = 0)
    (x : ℂ) : h x = h 0 := by
  obtain ⟨q,hq⟩ := p
  have z : derivative q = 0 := by
    apply Polynomial.funext
    intro a
    have b := e a
    have c : (fun t => h (a+t)) = fun t => (q.comp (Polynomial.X+C a)).eval t := by
      funext t
      rw [hq,eval_comp,eval_add,eval_X,eval_C,add_comm]
    rw [c,extract_eval] at b
    have d := coeff_derivative (q.comp (Polynomial.X+C a)) 0
    rw [derivative_comp,derivative_X_add_C,one_mul,coeff_zero_eq_eval_zero,eval_comp,
      eval_add,eval_X,eval_C,zero_add,zero_add,b,zero_mul] at d
    exact d.trans eval_zero.symm
  rw [hq,hq,eq_C_of_natDegree_eq_zero (derivative_eq_zero.mp z),eval_C,eval_C]

#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.slope_zero
end EdgeOrder
end Graph
end
end TasakaFour.EvenRows
