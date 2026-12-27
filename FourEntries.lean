import FourMatch
import FourChord

/-!
# The matrix from the literal Ihara formula

We extract all seven terms over ℚ. In each pair, the variables not
involved in the insertion determine the Kronecker factors. Equality of
the total weights then identifies the second exponent in the pair.
-/
namespace TasakaSpec
noncomputable section
open TasakaFour hiding X
open MvPolynomial
variable {n N : ℕ}

def label (n : ℕ) := (oddIndex n).trans (index (2*n+12))

def deg (u : Quad n) : Exp :=
  Finsupp.equivFunOnFinite.symm ![2*(u.a+1),2*(u.b+1),2*(u.c+1),2*(u.d+1)]

theorem powers_label (u : Quad n) : powers (label n u) = deg u := by
  rw [ext₄]
  change 2*u.a+3-1 = 2*(u.a+1) ∧ 2*u.b+3-1 = 2*(u.b+1) ∧
    2*u.c+3-1 = 2*(u.c+1) ∧ 2*u.d+3-1 = 2*(u.d+1)
  omega

private theorem deg_inj : Function.Injective (@deg n) := by
  intro u v e
  rw [← powers_label,← powers_label] at e
  exact (label n).injective (powers_inj e)

def rest (u : Quad n) (i j k : Fin 4) : Poly :=
  X i^(2*(u.b+1)) * (X j^(2*(u.c+1)) * X k^(2*(u.d+1)))

def base (u : Quad n) (i j k : Fin 4) : Exp :=
  Finsupp.single i (2*(u.b+1)) +
    (Finsupp.single j (2*(u.c+1)) + Finsupp.single k (2*(u.d+1)))

theorem rest_eq (u : Quad n) (i j k : Fin 4) :
    rest u i j k = monomial (base u i j k) 1 := by
  simp only [rest,base,X_pow_eq_monomial,monomial_mul_monomial,one_mul]

theorem ihara_expand (u : Quad n) : ihara (label n u) =
    X 0^(2*(u.a+1)) * rest u 1 2 3 +
    (((X 1-X 0)^(2*(u.a+1)) * rest u 0 2 3 - (X 0-X 1)^(2*(u.a+1)) * rest u 1 2 3) +
     ((X 2-X 1)^(2*(u.a+1)) * rest u 0 1 3 - (X 1-X 2)^(2*(u.a+1)) * rest u 0 2 3) +
     ((X 3-X 2)^(2*(u.a+1)) * rest u 0 1 2 - (X 2-X 3)^(2*(u.a+1)) * rest u 0 1 3)) := by
  rw [ihara,Fin.sum_univ_three]
  simp only [tail,powers_label]
  rfl

private theorem diagonal (u v : Quad n) :
    (X 0^(2*(u.a+1)) * rest u 1 2 3).coeff (deg v) = if u = v then 1 else 0 := by
  have e : Finsupp.single 0 (2*(u.a+1)) + base u 1 2 3 = deg u := by
    rw [ext₄]
    norm_num [deg,base,Finsupp.single_apply]
  rw [rest_eq,X_pow_eq_monomial,monomial_mul_monomial,one_mul,e,coeff_monomial]
  simp only [deg_inj.eq_iff]

private theorem pair10 (u v : Quad n) :
    ((X 1-X 0)^(2*(u.a+1)) * rest u 0 2 3).coeff (deg v) =
      if v.c = u.c ∧ v.d = u.d then ((2*(u.a+1)).choose (2*(v.b+1)) : ℚ) else 0 := by
  rw [rest_eq]
  apply chord 1 0 _ _ _ _ (even_two_mul _) (show Even (2*(v.b+1)) from even_two_mul _)
  intro t ht
  have := u.total
  have := v.total
  rw [ext₄]
  norm_num [deg,base,Finsupp.single_apply]
  omega

private theorem pair01 (u v : Quad n) :
    ((X 0-X 1)^(2*(u.a+1)) * rest u 1 2 3).coeff (deg v) =
      if v.c = u.c ∧ v.d = u.d then ((2*(u.a+1)).choose (2*(v.a+1)) : ℚ) else 0 := by
  rw [rest_eq]
  apply chord 0 1 _ _ _ _ (even_two_mul _) (show Even (2*(v.a+1)) from even_two_mul _)
  intro t ht
  have := u.total
  have := v.total
  rw [ext₄]
  norm_num [deg,base,Finsupp.single_apply]
  omega

private theorem pair21 (u v : Quad n) :
    ((X 2-X 1)^(2*(u.a+1)) * rest u 0 1 3).coeff (deg v) =
      if v.a = u.b ∧ v.d = u.d then ((2*(u.a+1)).choose (2*(v.c+1)) : ℚ) else 0 := by
  rw [rest_eq]
  apply chord 2 1 _ _ _ _ (even_two_mul _) (show Even (2*(v.c+1)) from even_two_mul _)
  intro t ht
  have := u.total
  have := v.total
  rw [ext₄]
  norm_num [deg,base,Finsupp.single_apply]
  omega

private theorem pair12 (u v : Quad n) :
    ((X 1-X 2)^(2*(u.a+1)) * rest u 0 2 3).coeff (deg v) =
      if v.a = u.b ∧ v.d = u.d then ((2*(u.a+1)).choose (2*(v.b+1)) : ℚ) else 0 := by
  rw [rest_eq]
  apply chord 1 2 _ _ _ _ (even_two_mul _) (show Even (2*(v.b+1)) from even_two_mul _)
  intro t ht
  have := u.total
  have := v.total
  rw [ext₄]
  norm_num [deg,base,Finsupp.single_apply]
  omega

private theorem pair32 (u v : Quad n) :
    ((X 3-X 2)^(2*(u.a+1)) * rest u 0 1 2).coeff (deg v) =
      if v.a = u.b ∧ v.b = u.c then ((2*(u.a+1)).choose (2*(v.d+1)) : ℚ) else 0 := by
  rw [rest_eq]
  apply chord 3 2 _ _ _ _ (even_two_mul _) (show Even (2*(v.d+1)) from even_two_mul _)
  intro t ht
  have := u.total
  have := v.total
  rw [ext₄]
  norm_num [deg,base,Finsupp.single_apply]
  omega

private theorem pair23 (u v : Quad n) :
    ((X 2-X 3)^(2*(u.a+1)) * rest u 0 1 3).coeff (deg v) =
      if v.a = u.b ∧ v.b = u.c then ((2*(u.a+1)).choose (2*(v.c+1)) : ℚ) else 0 := by
  rw [rest_eq]
  apply chord 2 3 _ _ _ _ (even_two_mul _) (show Even (2*(v.c+1)) from even_two_mul _)
  intro t ht
  have := u.total
  have := v.total
  rw [ext₄]
  norm_num [deg,base,Finsupp.single_apply]
  omega

private theorem sub_ite (P : Prop) [Decidable P] (a b : ℚ) :
    (if P then a else 0) - (if P then b else 0) = if P then a-b else 0 := by
  split <;> simp

theorem compressed_entry (u v : Quad n) :
    E (2*n+12) (label n u) (label n v) = Z n u v := by
  rw [E,Matrix.of_apply,ihara_expand,powers_label]
  have ca (a b : Poly) (d : Exp) : (a+b).coeff d = a.coeff d + b.coeff d := rfl
  have cs (a b : Poly) (d : Exp) : (a-b).coeff d = a.coeff d - b.coeff d := rfl
  simp only [ca,cs,diagonal,pair10,pair01,pair21,pair12,pair32,pair23,
    sub_ite,Z,Matrix.of_apply,BrownThree.beta,add_assoc]

theorem entry (u v : OddQuad N) : E N (index N u) (index N v) = E₄ N u v := by
  obtain ⟨n,rfl⟩ := u.weight
  obtain ⟨a,rfl⟩ := (oddIndex n).surjective u
  obtain ⟨b,rfl⟩ := (oddIndex n).surjective v
  rw [E₄_eq]
  exact compressed_entry a b

#print axioms TasakaSpec.entry
end
end TasakaSpec
