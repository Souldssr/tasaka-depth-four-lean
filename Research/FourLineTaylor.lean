import FourLineDegree

/-! # The two highest coefficients of a polynomial under a reflection -/
namespace TasakaFour.EvenRows
noncomputable section
open Finset BrownThree
namespace Graph
variable {n : ℕ} {u : Quad n} {v : Rows n}
variable {K : ℕ → Bi}
namespace EdgeOrder
variable {F G : Box} {f g : Tri} {i j k m : ℕ}
open Polynomial
variable {l : ℂ → ℂ}

theorem opposite_read (p : Poly1 l) (k : ℕ) :
    extract k (fun a => l (-a)) = extract k l * (-1)^k := by
  obtain ⟨q,h⟩ := p
  have e : (fun a => l (-a)) = fun a => (q.comp (C (-1)*Polynomial.X)).eval a := by
    funext a
    rw [h,eval_comp,eval_mul,eval_C,eval_X,neg_one_mul]
  rw [e,extract_eval,comp_C_mul_X_coeff,funext h,extract_eval]

theorem shifted_read (p : Poly1 l) (v : ∀ i, m+1 < i → extract i l = 0) (x : ℂ) :
    extract m (fun a => l (a+x)) =
      extract m l + ((m:ℂ)+1) * extract (m+1) l * x := by
  obtain ⟨q,h⟩ := p
  have e : (fun a => l (a+x)) = fun a => (taylor x q).eval a := by
    funext a
    rw [h,taylor_eval]
  have w : hasseDeriv m q = C (q.coeff m) +
      C (((m:ℂ)+1)*q.coeff (m+1))*Polynomial.X := by
    ext i
    rw [hasseDeriv_coeff]
    match i with
    | 0 => simp
    | 1 => simp [show 1+m=m+1 by omega,Nat.choose_succ_self_right]
    | i+2 =>
      have z := v (i+2+m) (by omega)
      rw [funext h,extract_eval] at z
      simp [z,coeff_mul_X,coeff_one]
  rw [e,extract_eval,taylor_coeff,w,eval_add,eval_C,eval_mul,eval_C,eval_X,
    funext h,extract_eval,extract_eval]

theorem reflected_read (p : Poly1 l) (v : ∀ i, m+1 < i → extract i l = 0) (x : ℂ) :
    extract m (fun a => l (x-a)) =
      (extract m l + ((m:ℂ)+1) * extract (m+1) l * x) * (-1)^m := by
  have r : Poly1 (fun a => l (a+x)) := by
    obtain ⟨q,h⟩ := p
    exact ⟨taylor x q,fun a => by simp only [h,taylor_eval]⟩
  have j := opposite_read r m
  simp only [show ∀ a : ℂ, -a+x=x-a from fun a => by ring] at j
  rw [j,shifted_read p v]

#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.reflected_read
end EdgeOrder
end Graph
end
end TasakaFour.EvenRows
