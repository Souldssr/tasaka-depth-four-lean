import BrownOriginal
import BrownGenerating

/- Brown, Depth-graded motivic multiple zeta values, §11, (11.2).
   M is the sum of the three positive parts. The actual weight is 2*M+3.
   The outermost exponent is 2*m₃ in Brown's ordering. -/
namespace BrownThree
noncomputable section
open MvPolynomial
variable {M n : ℕ}

@[ext] structure Parts (M : ℕ) where
  a : ℕ
  b : ℕ
  c : ℕ
  pos : 0 < a ∧ 0 < b ∧ 0 < c
  total : a+b+c=M
  deriving DecidableEq

instance (M : ℕ) : Fintype (Parts M) :=
  Fintype.ofInjective (fun u : Parts M => (⟨u.a,u.b,u.c,u.total⟩ : Idx M)) (by
    intro u v h
    exact Parts.ext (congrArg Idx.a h) (congrArg Idx.b h) (congrArg Idx.c h))

def positiveIndex (n : ℕ) : Idx n ≃ Parts (n+3) where
  toFun u := ⟨u.a+1,u.b+1,u.c+1,by omega,by have := u.total; omega⟩
  invFun v := ⟨v.a-1,v.b-1,v.c-1,by have := v.pos; have := v.total; omega⟩
  left_inv u := by rfl
  right_inv v := by have := v.pos; apply Parts.ext <;> dsimp <;> omega

def stepTwo {R : Type} [CommRing R] (m₂ m₁ : ℕ) (x y : R) : R :=
  (x^(2*m₂) - (x-y)^(2*m₂)) * y^(2*m₁) + (y-x)^(2*m₂) * x^(2*m₁)

/-- The nested polynomial x₁^(2*m₃) ◦ (x₂^(2*m₂) ◦ x₃^(2*m₁)).
    No intermediate projection and no binomial coefficients occur here. -/
def nested112 (u : Parts M) : Form3 :=
  (X 0^(2*u.c) - (X 0-X 1)^(2*u.c)) * stepTwo u.b u.a (X 1) (X 2) +
  ((X 1-X 0)^(2*u.c) - (X 1-X 2)^(2*u.c)) * stepTwo u.b u.a (X 0) (X 2) +
  (X 2-X 1)^(2*u.c) * stepTwo u.b u.a (X 0) (X 1)

def exponents (v : Parts M) : Fin 3 →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm ![2*v.a,2*v.b,2*v.c]

def brown112 (M : ℕ) : Matrix (Parts M) (Parts M) ℚ := Matrix.of fun u v =>
  (nested112 u).coeff (exponents v)

theorem stepTwo_eval (j i : ℕ) (x y : ℂ) :
    stepTwo (j+1) (i+1) x y = two j i x y := by
  change (powE j x - powE j (x-y)) * powE i y + powE j (y-x) * powE i x = _
  rw [powE_swap j x y,two]
  ring

theorem nested_eval (u : Idx n) :
    asTri (nested112 (positiveIndex n u)) = row (mirror n u) := by
  funext x y z
  simp [asTri,nested112,positiveIndex,stepTwo]
  change (powE u.c x - powE u.c (x-y)) * stepTwo (u.b+1) (u.a+1) y z +
    (powE u.c (y-x) - powE u.c (y-z)) * stepTwo (u.b+1) (u.a+1) x z +
    powE u.c (z-y) * stepTwo (u.b+1) (u.a+1) x y = three u.c u.b u.a x y z
  rw [powE_swap _ x y,powE_swap _ y z,stepTwo_eval,stepTwo_eval,stepTwo_eval,three,insertOne]
  ring

theorem brown112_entry (u v : Idx n) :
    brown112 (n+3) (positiveIndex n u) (positiveIndex n v) =
      brownC n (mirror n u) v := by
  apply read_coeff (nested112 (positiveIndex n u)) (brownC n (mirror n u)) _ v
  rw [nested_eval]
  funext x y z
  exact projected_row _ _ _ _

theorem brown112_eq (n : ℕ) :
    (brown112 (n+3)).submatrix ((mirror n).trans (positiveIndex n)) (positiveIndex n) =
      brownC n := by
  ext u v
  exact brown112_entry (mirror n u) v

theorem brown112_rank (n : ℕ) : (brown112 (n+3)).rank = (brownC n).rank := by
  rw [← brown112_eq,Matrix.rank_submatrix]

theorem brown112_weight (M : ℕ) : (brown112 M).rank = (C₃ (2*M+3)).rank := by
  by_cases h : 3 ≤ M
  · obtain ⟨n,rfl⟩ : ∃ n, M = n+3 := ⟨M-3,by omega⟩
    rw [brown112_rank,show 2*(n+3)+3=2*n+9 by omega,C₃_rank]
  · have hi : IsEmpty (Parts M) := by
      constructor
      intro u
      have := u.pos
      have := u.total
      omega
    rw [C₃_empty _ (by omega)]
    exact Nat.eq_zero_of_le_zero ((brown112 M).rank_le_card_width.trans_eq Fintype.card_eq_zero)

end
end BrownThree

namespace BrownThree
noncomputable section
open PowerSeries

theorem brown112_series :
    X^3 * evenSeq (fun M => (brown112 M).rank) = rankSeries := by
  apply PowerSeries.ext
  intro N
  rw [rankSeries,coeff_mk,coeff_X_pow_mul',evenSeq_coeff]
  by_cases h : 3 ≤ N
  · rw [ite_eq_left h]
    by_cases e : (N-3)%2 = 0
    · rw [ite_eq_left e,brown112_weight,show 2*((N-3)/2)+3=N by omega]
    · rw [ite_eq_right e,C₃_empty N (by omega),Nat.cast_zero]
  · rw [ite_eq_right h,C₃_empty N (by omega),Nat.cast_zero]

end
end BrownThree
