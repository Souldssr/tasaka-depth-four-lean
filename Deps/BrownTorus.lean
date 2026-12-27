import BrownSign

/- The four-variable vanishing lemma, using finite averages rather than an integral. -/
namespace BrownThree
noncomputable section
open scoped ComplexConjugate
open Polynomial

private def phi (n : ℕ) : ℂ := ((n:ℂ)+Complex.I)/((n:ℂ)-Complex.I)

private theorem den_ne (n : ℕ) : (n:ℂ)-Complex.I ≠ 0 := by
  intro h
  have := congrArg Complex.im h
  norm_num at this

private theorem infinite_circle : Set.Infinite {z : ℂ | ‖z‖ = 1} := by
  have inj : Function.Injective phi := by
    intro m n h
    have he := (div_eq_div_iff (den_ne m) (den_ne n)).mp h
    have hh : ((m:ℂ)-n)*Complex.I = 0 := by linear_combination -he/2
    exact Nat.cast_injective (R := ℂ)
      (sub_eq_zero.mp ((mul_eq_zero.mp hh).resolve_right Complex.I_ne_zero))
  apply (Set.infinite_range_of_injective inj).mono
  rintro _ ⟨n,rfl⟩
  change ‖phi n‖ = 1
  have hc : (n:ℂ)+Complex.I = conj ((n:ℂ)-Complex.I) := by simp
  rw [phi,norm_div,hc,Complex.norm_conj,div_self (norm_ne_zero_iff.mpr (den_ne n))]

theorem Poly.unit_ext {f : Four} (hf : Poly f) (h : ∀ x, OnUnit x → f x = 0) :
    ∀ x, f x = 0 := by
  have extend (i : Fin 4) (x : D)
      (hg : ∀ z : ℂ, ‖z‖ = 1 → f (Function.update x i z) = 0) : f x = 0 := by
    have hline : Poly1 (fun z => f (Function.update x i z)) := by
      apply hf.line (u := fun z => Function.update x i z)
      intro j
      by_cases he : j = i
      · subst j
        exact ⟨X, fun z => by simp⟩
      · exact ⟨C (x j), fun z => by simp [he]⟩
    simpa using hline.zeros infinite_circle hg (x i)
  have partialZero (n : ℕ) (x : D) (hx : ∀ i : Fin 4, n ≤ i.val → ‖x i‖ = 1) :
      f x = 0 := by
    induction n generalizing x with
    | zero => exact h x fun i => hx i (Nat.zero_le _)
    | succ n ih =>
      by_cases h4 : n < 4
      · apply extend ⟨n,h4⟩
        intro z hz
        apply ih
        intro i hi
        by_cases he : i = (⟨n,h4⟩ : Fin 4)
        · subst i
          simpa using hz
        · rw [Function.update_of_ne he]
          exact hx i (Nat.lt_of_le_of_ne hi (fun eq => he (Fin.ext eq.symm)))
      · exact ih x (by intro i hi; omega)
  exact fun x => partialZero 4 x (by intro i hi; omega)

private theorem neg_if_ne {x : D} {q r : ℂ} (hx : OnUnit x)
    (hr : r = discr x * q) (hn : r ≠ 0) :
    (r * conj (coordProd x ^ 2 * q)).re < 0 := by
  rw [hr] at hn
  have hd : discr x ≠ 0 := left_ne_zero_of_mul hn
  have hq : q ≠ 0 := right_ne_zero_of_mul hn
  have eq : r * conj (coordProd x ^ 2 * q) =
      discr x * conj (coordProd x ^ 2) * (q * conj q) := by
    rw [hr,map_mul]
    ring
  rw [eq,Complex.mul_conj,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero]
  exact mul_neg_of_neg_of_pos (negative hx hd) (Complex.normSq_pos.mpr hq)

theorem four_vanish {f : Four} (hf : Poly f) (he : IsEven4 f)
    (hz : ∀ a b c d : ℂ, a+b+c+d=0 → f ![a,b,c,d]=0)
    {p q r s : Four} (hp : Omits 0 p) (hq : Omits 1 q) (hr : Omits 2 r) (hs : Omits 3 s)
    (hdec : ∀ x, f x = p x + q x + r x + s x) :
    ∀ x, f x = 0 := by
  obtain ⟨g,pg,eg⟩ := eight_factors hf he hz
  let a : Four := fun x => f x * conj (coordProd x ^ 2 * g x)
  have ha : MeanZero a := by
    have comb := (((hp.meanZero pg).add (hq.meanZero pg)).add (hr.meanZero pg)).add
      (hs.meanZero pg)
    simpa only [a, hdec, add_mul] using comb
  have hle : ∀ x, OnUnit x → (a x).re ≤ 0 := by
    intro x hx
    by_cases h0 : f x = 0
    · simp [a, h0]
    · exact le_of_lt (neg_if_ne hx (eg x) h0)
  apply hf.unit_ext
  intro x hx
  by_contra hn
  exact (ne_of_lt (neg_if_ne hx (eg x) hn)) (ha.vanish hle x hx)

end
end BrownThree
