import BrownCoefficients
import BrownWeights

/- Read the defining Ihara-action coefficients first, with no binomial
   formula in the definitions, then prove equality to each signed factor. -/
namespace BrownThree
noncomputable section
open MvPolynomial Finset
variable {N n : ℕ}

def literalPowers (v : OddTriple N) : Fin 3 →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm ![v.a-1,v.b-1,v.c-1]

/-- Insert the last two entries and retain the first monomial. -/
def literalTwo (u : OddTriple N) : Form3 :=
  X 0^(u.a-1) * (X 1^(u.b-1) * X 2^(u.c-1) +
    ((X 2-X 1)^(u.b-1) * X 1^(u.c-1) - (X 1-X 2)^(u.b-1) * X 2^(u.c-1)))

/-- The insertion x^(m₁-1) ◦ (x^(m₂-1) y^(m₃-1)) at odd indices. -/
def literalThree (u : OddTriple N) : Form3 :=
  X 0^(u.a-1) * (X 1^(u.b-1) * X 2^(u.c-1)) +
    ((X 1-X 0)^(u.a-1) * (X 0^(u.b-1) * X 2^(u.c-1)) -
     (X 0-X 1)^(u.a-1) * (X 1^(u.b-1) * X 2^(u.c-1))) +
    ((X 2-X 1)^(u.a-1) * (X 0^(u.b-1) * X 1^(u.c-1)) -
     (X 1-X 2)^(u.a-1) * (X 0^(u.b-1) * X 2^(u.c-1)))

def fromCoeffs (F : OddTriple N → Form3) : Matrix (OddTriple N) (OddTriple N) ℚ :=
  Matrix.of fun u v => (F u).coeff (literalPowers v)

def coefficientMatrix (N : ℕ) : Matrix (OddTriple N) (OddTriple N) ℚ :=
  fromCoeffs literalTwo * fromCoeffs literalThree

theorem literalPowers_eq (v : Idx n) : literalPowers (oddIndex n v) = powers3 v := by
  simp only [literalPowers,oddIndex,Equiv.coe_fn_mk,powers3,
    show ∀ i : ℕ, 2*i+3-1=2*(i+1) by intro i; omega]

theorem literalTwo_eval (u : Idx n) : asTri (literalTwo (oddIndex n u)) = pairRow u := by
  funext x y z
  simp [asTri,literalTwo,oddIndex,show ∀ i : ℕ, 2*i+3-1=2*(i+1) by intro i; omega]
  change powE u.a x * (powE u.b y * powE u.c z +
    (powE u.b (z-y) * powE u.c y - powE u.b (y-z) * powE u.c z)) = _
  rw [powE_swap _ y z,pairRow,two,mul_sub]

theorem literalThree_eval (u : Idx n) :
    asTri (literalThree (oddIndex n u)) = insertOne u.a (mon2 u.b u.c) := by
  funext x y z
  simp [asTri,literalThree,oddIndex,show ∀ i : ℕ, 2*i+3-1=2*(i+1) by intro i; omega]
  change powE u.a x * mon2 u.b u.c y z +
    (powE u.a (y-x) * mon2 u.b u.c x z - powE u.a (x-y) * mon2 u.b u.c y z) +
    (powE u.a (z-y) * mon2 u.b u.c x y - powE u.a (y-z) * mon2 u.b u.c x z) = _
  rw [powE_swap _ x y,powE_swap _ y z,insertOne,mul_sub,mul_sub]

theorem pos_pairRow (u : Idx n) : pos3 (pairRow u) = encode n (U n u) := by
  funext x y z
  have flip (a b : ℂ) : two u.b u.c a (-b) = two u.b u.c (-a) b := by
    simpa only [neg_neg] using two_neg u.b u.c (-a) b
  have e : pos3 (pairRow u) x y z = powE u.a x * pos2 (two u.b u.c) y z := by
    have z0 : two u.b u.c (-y) 0 = two u.b u.c y 0 := by
      simpa only [neg_zero] using two_neg u.b u.c y 0
    simp only [pos3,trim,evenSum,pairRow,powE_zero,powE_neg,zero_mul,neg_neg,flip,
      neg_zero,z0,pos2]
    ring
  rw [e,u_expand,mul_sum,encode,combine_eval]
  apply sum_congr rfl
  intro v _
  by_cases h : v.a=u.a
  · rw [mon2,mon,h]
    ring
  · have ne : u ≠ v := fun t => h (congrArg Idx.a t.symm)
    simp [U,ne,h]

theorem pos_insert_mono (u : Idx n) :
    pos3 (insertOne u.a (mon2 u.b u.c)) = encode n (W n u) := by
  have e (x y z : ℂ) : evenSum (insertOne u.a (mon2 u.b u.c)) x y z =
      4 * evenInsert u.a (mon2 u.b u.c) x y z := by
    have t (a b : ℂ) : powE u.a (-a+b) = powE u.a (a-b) := by
      rw [show -a+b= -(a-b) by ring,powE_neg]
    simp only [evenSum,insertOne,mon2,evenInsert,evenShift,sub_neg_eq_add]
    simp only [t,powE_neg,
      show ∀ a b : ℂ, -a-b= -(a+b) by intros; ring]
    ring
  funext x y z
  change pos3 _ x y z = ∑ v, (W n u v : ℂ)*mon v x y z
  rw [← w_expand]
  simp only [pos3,trim,e,reduced]
  ring

theorem literal_entries (u v : OddTriple N) :
    (literalTwo u).coeff (literalPowers v) = E₂ N u v ∧
    (literalThree u).coeff (literalPowers v) = E₃ N u v := by
  obtain ⟨n,rfl⟩ : ∃ n, N = 2*n+9 := by
    have := u.total
    have := u.lower
    have := u.odd
    exact ⟨(N-9)/2,by omega⟩
  obtain ⟨a,rfl⟩ := (oddIndex n).surjective u
  obtain ⟨b,rfl⟩ := (oddIndex n).surjective v
  rw [literalPowers_eq,E₂_eq,E₃_eq]
  exact ⟨read_coeff _ _ (by rw [literalTwo_eval,pos_pairRow]) b,
    read_coeff _ _ (by rw [literalThree_eval,pos_insert_mono]) b⟩

theorem coefficientMatrix_eq (N : ℕ) : coefficientMatrix N = C₃ N := by
  have a : fromCoeffs literalTwo = E₂ N := Matrix.ext fun u v => (literal_entries u v).1
  have b : fromCoeffs literalThree = E₃ N := Matrix.ext fun u v => (literal_entries u v).2
  rw [coefficientMatrix,a,b,C₃]

end
end BrownThree
