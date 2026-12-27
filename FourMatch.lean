import FourOdd
import FourStatement

/-! # Matching the original tuple space and the period equation -/
namespace TasakaSpec
noncomputable section
open TasakaFour hiding X
open MvPolynomial Finset
variable {N n : ℕ}

def index (N : ℕ) : OddQuad N ≃ S N where
  toFun u := ⟨![⟨u.a, by have := u.total; omega⟩, ⟨u.b, by have := u.total; omega⟩,
               ⟨u.c, by have := u.total; omega⟩, ⟨u.d, by have := u.total; omega⟩],
    by
      constructor
      · intro i
        fin_cases i
        · exact ⟨u.lower.1,u.odd.1⟩
        · exact ⟨u.lower.2.1,u.odd.2.1⟩
        · exact ⟨u.lower.2.2.1,u.odd.2.2.1⟩
        · exact ⟨u.lower.2.2.2,u.odd.2.2.2⟩
      · rw [Fin.sum_univ_four]
        exact u.total⟩
  invFun v := ⟨(v.val 0).val,(v.val 1).val,(v.val 2).val,(v.val 3).val,
    ⟨(v.property.1 0).1,(v.property.1 1).1,(v.property.1 2).1,(v.property.1 3).1⟩,
    ⟨(v.property.1 0).2,(v.property.1 1).2,(v.property.1 2).2,(v.property.1 3).2⟩,
    by simpa only [Fin.sum_univ_four] using v.property.2⟩
  left_inv _ := rfl
  right_inv v := by
    apply Subtype.ext
    funext i
    fin_cases i <;> rfl

theorem powers_inj : Function.Injective (@powers N) := by
  intro u v h
  apply Subtype.ext
  funext i
  apply Fin.ext
  have e : (u.val i).val - 1 = (v.val i).val - 1 := DFunLike.congr_fun h i
  have := (u.property.1 i).1
  have := (v.property.1 i).1
  omega

theorem recover (c : S N → ℚ) : coeffs (∑ u, monomial (powers u) (c u)) = c := by
  funext v
  simp only [coeffs,coeff_sum,coeff_monomial,powers_inj.eq_iff,sum_ite_eq',mem_univ,ite_true]

theorem reconstruct {P : Poly} (h : P ∈ W N) :
    P = ∑ u : S N, monomial (powers u) (coeffs P u) := by
  obtain ⟨c,rfl⟩ := h.1
  rw [recover]

theorem evaluate {P : Poly} (h : P ∈ W N) (x y z w : ℂ) :
    aeval ![x,y,z,w] P = oddForm (coeffs P ∘ index N) x y z w := by
  conv => lhs; rw [reconstruct h]
  rw [map_sum,← (index N).sum_comp,oddForm]
  apply sum_congr rfl
  intro u _
  rw [aeval_monomial,Finsupp.prod_fintype _ _ (by intro; rw [pow_zero]),
    Fin.prod_univ_four,mul_assoc,mul_assoc]
  rfl

theorem period {P : Poly} (h : P ∈ W N) : OddPeriod (coeffs P ∘ index N) := by
  intro x y z w
  have e := congrArg (aeval ![x,y,z,w]) h.2
  rw [map_sub,aeval_bind₁,aeval_bind₁] at e
  have sub (i : Fin 4) (a : ℂ) (g : (![x,y,z,w] : Fin 4 → ℂ) i = a) :
      (fun j => aeval ![x,y,z,w] ((![X 1 - X 0, X i, X 2, X 3] : Fin 4 → Poly) j)) =
        ![y-x,a,z,w] := by
    funext j
    fin_cases j
    · change aeval ![x,y,z,w] (X 1 - X 0 : Poly) = y-x
      rw [map_sub,aeval_X,aeval_X]
      rfl
    · exact (aeval_X _ i).trans g
    · exact aeval_X _ 2
    · exact aeval_X _ 3
  rw [sub 1 y rfl,sub 0 x rfl,evaluate h,evaluate h,evaluate h] at e
  exact e

theorem coeffs_ext {P Q : Poly} (p : P ∈ W N) (q : Q ∈ W N)
    (e : coeffs P ∘ index N = coeffs Q ∘ index N) : P = Q := by
  have h : (coeffs P : S N → ℚ) = coeffs Q := by
    funext i
    obtain ⟨u,rfl⟩ := (index N).surjective i
    exact congrFun e u
  exact (reconstruct p).trans (by rw [h,← reconstruct q])

end
end TasakaSpec
