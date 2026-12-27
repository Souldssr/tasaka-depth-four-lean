import FourMixedSign

/-!
# Vanishing for mixed parities on the sum-zero hyperplane

Products with one copy of the four coordinates are orthogonal
to the polynomials omitting a coordinate. We adapt the finite
averages in BrownAverage to this exponent.
-/
namespace TasakaFour.Mixed
noncomputable section
open BrownThree
open scoped ComplexConjugate

theorem omitProduct {q r : Four} (hq : Poly q) {i : Fin 4} (hr : Omits i r)
    (g : Four) (n : ℕ)
    (hg : ∀ z x, g (dilate i z*x) = z^n * g x) :
    MeanZero (fun x => r x * conj (coordProd x * (g x*q x))) := by
  induction hq generalizing g n with
  | cn c =>
    obtain ⟨z,hz,pz⟩ := sign_root (1+n) (by omega)
    have hd : OnUnit (dilate i z) := by
      intro j
      by_cases h : i=j <;> simp [dilate,h,hz]
    apply MeanZero.of_flip hd
    intro x
    have eq : coordProd (dilate i z*x)*(g (dilate i z*x)*c) =
        -(coordProd x*(g x*c)) := by
      rw [dilate_prod,hg]
      calc
        _ = z^(1+n)*(coordProd x*(g x*c)) := by rw [pow_add]; ring
        _ = _ := by rw [pz,neg_one_mul]
    dsimp only
    rw [hr, eq, map_neg, mul_neg]
  | @add a b _ _ ha hb =>
    have h := (ha g n hg).add (hb g n hg)
    simpa only [mul_add, map_add] using h
  | @mulVar a _ j ih =>
    let b : ℕ := if i=j then 1 else 0
    have hj (z : ℂ) (x : D) : (dilate i z*x) j = z^b*x j := by
      by_cases h : i=j <;> simp [dilate,h,b]
    have haux (z : ℂ) (x : D) :
        g (dilate i z*x)*(dilate i z*x) j = z^(n+b)*(g x*x j) := by
      rw [hg, hj, pow_add]
      ring
    convert ih (fun x => g x*x j) (n+b) haux using 1
    funext x
    dsimp only
    rw [mul_comm (a x) (x j),mul_assoc (g x) (x j) (a x)]

theorem omitMean {r q : Four} {i : Fin 4} (hr : Omits i r) (hq : Poly q) :
    MeanZero (fun x => r x * conj (coordProd x * q x)) := by
  simpa only [one_mul] using omitProduct hq hr (fun _ => 1) 0 (by simp)


private theorem neg {x : D} {q r : ℂ} (hx : OnUnit x)
    (hr : r = quart x * q) (hn : r ≠ 0) :
    ((-r) * conj (coordProd x * q)).re < 0 := by
  rw [hr] at hn
  have hd : quart x ≠ 0 := left_ne_zero_of_mul hn
  have hq : q ≠ 0 := right_ne_zero_of_mul hn
  have eq : -r * conj (coordProd x * q) =
      -(quart x * conj (coordProd x) * (q * conj q)) := by
    rw [hr,map_mul]
    ring
  rw [eq,Complex.neg_re,Complex.mul_conj,Complex.mul_re,Complex.ofReal_re,
      Complex.ofReal_im,mul_zero,sub_zero]
  exact neg_lt_zero.mpr (mul_pos (positive hx hd) (Complex.normSq_pos.mpr hq))

theorem vanish {f : Four} (hf : Poly f) (he : Paired f)
    (hz : ∀ a b c d : ℂ, a+b+c+d=0 → f ![a,b,c,d]=0)
    {p q r s : Four} (hp : Omits 0 p) (hq : Omits 1 q) (hr : Omits 2 r) (hs : Omits 3 s)
    (hdec : ∀ x, -f x = p x + q x + r x + s x) :
    ∀ x, f x = 0 := by
  obtain ⟨g,pg,eg⟩ := factors hf he hz
  let a : Four := fun x => -f x * conj (coordProd x * g x)
  have ha : MeanZero a := by
    have comb := (((omitMean hp pg).add (omitMean hq pg)).add (omitMean hr pg)).add (omitMean hs pg)
    simpa only [a,hdec,add_mul] using comb
  have hle : ∀ x, OnUnit x → (a x).re ≤ 0 := by
    intro x hx
    by_cases h0 : f x = 0
    · simp [a,h0]
    · exact le_of_lt (neg hx (eg x) h0)
  apply hf.unit_ext
  intro x hx
  by_contra hn
  exact (ne_of_lt (neg hx (eg x) hn)) (ha.vanish hle x hx)

#print axioms TasakaFour.Mixed.vanish
end
end TasakaFour.Mixed
