import BrownTranslate

/- Connect the function-level projection to literal MvPolynomial coefficients.
   On an arbitrary polynomial the four signs retain equal parities. All
   strictly positive even triples are retained with coefficient unchanged. -/
namespace BrownThree
noncomputable section
open MvPolynomial Finset
variable {n : ℕ}

def asTri (f : Form3) : Tri := fun x y z => aeval ![x,y,z] f

theorem asTri_mono (d : Fin 3 →₀ ℕ) (r : ℚ) (x y z : ℂ) :
    asTri (monomial d r) x y z = (r:ℂ) * (x^(d 0) * (y^(d 1)*z^(d 2))) := by
  rw [asTri,aeval_monomial,Finsupp.prod_fintype _ _ (by intro; rw [pow_zero]),
    Fin.prod_univ_three,mul_assoc]
  rfl

theorem asTri_inj : Function.Injective asTri := by
  have e (f : Form3) (u : Fin 3 → ℚ) :
      (aeval u f : ℂ) = asTri f (u 0) (u 1) (u 2) := by
    rw [← support_sum_monomial_coeff f,asTri,map_sum,map_sum,Rat.cast_sum]
    apply sum_congr rfl
    intro d _
    rw [aeval_eq_eval,eval_monomial,Finsupp.prod_fintype _ _ (by intro; rw [pow_zero]),
      Fin.prod_univ_three]
    simp only [Rat.cast_mul,Rat.cast_pow]
    rw [aeval_monomial,Finsupp.prod_fintype _ _ (by intro; rw [pow_zero]),
      Fin.prod_univ_three]
    rfl
  intro f g h
  apply form_ext
  intro u
  rw [e,e,h]

theorem asTri_form (r : Coeff n) : asTri (asForm r) = encode n r := by
  funext x y z
  rw [asTri,asForm,map_sum,encode,combine_eval]
  apply sum_congr rfl
  intro u _
  exact asTri_mono (powers3 u) (r u) x y z

private def parity (a b c : ℕ) : ℚ :=
  (1 + (-1:ℚ)^a * (-1:ℚ)^b + (-1:ℚ)^a * (-1:ℚ)^c + (-1:ℚ)^b * (-1:ℚ)^c) / 4

private def retain (d : Fin 3 →₀ ℕ) : ℚ :=
  if d 0 = 0 ∨ d 1 = 0 ∨ d 2 = 0 then 0 else parity (d 0) (d 1) (d 2)

private theorem retain_even (u : Idx n) : retain (powers3 u) = 1 := by
  rw [retain,ite_eq_right (by
    have a := powers3_pos u 0
    have b := powers3_pos u 1
    have c := powers3_pos u 2
    omega)]
  change parity (2*(u.a+1)) (2*(u.b+1)) (2*(u.c+1)) = 1
  norm_num [parity,pow_mul]

private theorem pos3_term (d : Fin 3 →₀ ℕ) (r : ℚ) (x y z : ℂ) :
    pos3 (asTri (monomial d r)) x y z = asTri (monomial d (r*retain d)) x y z := by
  have e (a b c : ℂ) : evenSum (asTri (monomial d r)) a b c =
      4 * ((r:ℂ) * (parity (d 0) (d 1) (d 2) : ℂ)) * (a^(d 0)*(b^(d 1)*c^(d 2))) := by
    simp only [evenSum,asTri_mono,parity,Rat.cast_div,Rat.cast_add,Rat.cast_mul,
      Rat.cast_neg,Rat.cast_pow,Rat.cast_one,Rat.cast_ofNat,neg_pow a,neg_pow b,neg_pow c]
    ring
  rw [pos3,trim,asTri_mono,Rat.cast_mul,retain]
  simp only [e]
  split
  · rename_i h
    rcases h with h|h|h <;> simp only [h,pow_zero,Rat.cast_zero] <;> ring
  · rename_i h
    push Not at h
    simp only [zero_pow h.1,zero_pow h.2.1,zero_pow h.2.2,zero_mul,mul_zero]
    ring

private def projected (f : Form3) : Form3 :=
  ∑ d ∈ f.support, monomial d (f.coeff d * retain d)

private theorem projected_eval (f : Form3) : asTri (projected f) = pos3 (asTri f) := by
  funext x y z
  calc
    _ = ∑ d ∈ f.support, pos3 (asTri (monomial d (f.coeff d))) x y z := by
      simp only [pos3_term,projected,asTri,map_sum]
    _ = _ := by
      conv => rhs; rw [← support_sum_monomial_coeff f]
      simp only [pos3,trim,evenSum,asTri,map_sum,← sum_add_distrib,← sum_sub_distrib,
        div_eq_mul_inv,← sum_mul]

theorem read_coeff (f : Form3) (r : Coeff n) (h : pos3 (asTri f) = encode n r)
    (v : Idx n) : f.coeff (powers3 v) = r v := by
  have e : projected f = asForm r := by
    apply asTri_inj
    rw [projected_eval,asTri_form,h]
  rw [← asForm_coeff r v,← e,projected,coeff_sum]
  simp only [coeff_monomial,sum_ite_eq',retain_even,mul_one,mem_support_iff]
  split <;> simp_all only [not_not]

end
end BrownThree
