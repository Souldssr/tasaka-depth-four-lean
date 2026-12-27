import BrownFactor

/- A finite substitute for Haar integration. A monomial missing one
   coordinate is orthogonal to the conjugate of a multiple of T².
   Composing pairwise averages suffices for any finite sum of such terms. -/
namespace BrownThree
noncomputable section
open scoped ComplexConjugate

def OnUnit (x : D) : Prop := ∀ i, ‖x i‖ = 1

theorem OnUnit.mul {x y : D} (hx : OnUnit x) (hy : OnUnit y) : OnUnit (x*y) := by
  intro i
  simp only [Pi.mul_apply, norm_mul, hx i, hy i, one_mul]

def shift (u : D) (f : Four) : Four := fun x => f (u*x)

structure Avg (A : Four → Four) : Prop where
  add : ∀ f g, A (f+g) = A f + A g
  zero : A 0 = 0
  rot : ∀ u f, A (shift u f) = shift u (A f)
  le : ∀ f, (∀ x, OnUnit x → (f x).re ≤ 0) →
    ∀ x, OnUnit x → (A f x).re ≤ (f x).re

theorem Avg.comp {A B : Four → Four} (ha : Avg A) (hb : Avg B) : Avg (A ∘ B) where
  add f g := by simp only [Function.comp_apply,hb.add,ha.add]
  zero := by simp only [Function.comp_apply,hb.zero,ha.zero]
  rot u f := by simp only [Function.comp_apply,hb.rot,ha.rot]
  le f hf x hx :=
    le_trans (ha.le (B f) (fun y hy => le_trans (hb.le f hf y hy) (hf y hy)) x hx)
      (hb.le f hf x hx)

theorem Avg.pair {u : D} (hu : OnUnit u) : Avg (fun f => f + shift u f) where
  add f g := by
    funext x
    simp only [Pi.add_apply,shift]
    ring
  zero := by funext x; simp [shift]
  rot v f := by
    funext x
    simp only [Pi.add_apply,shift,mul_left_comm v u]
  le f hf x hx := by
    simpa only [Pi.add_apply,shift,Complex.add_re,add_le_iff_nonpos_right] using
      (hf (u*x) (hu.mul hx) : (f (u*x)).re ≤ 0)

def MeanZero (f : Four) : Prop :=
  ∀ A, Avg A → ∃ B, Avg B ∧ B (A f) = 0

theorem MeanZero.add {f g : Four} (hf : MeanZero f) (hg : MeanZero g) :
    MeanZero (fun x => f x + g x) := by
  intro A hA
  obtain ⟨B,hB,eB⟩ := hf A hA
  obtain ⟨C,hC,eC⟩ := hg (B ∘ A) (hB.comp hA)
  refine ⟨C ∘ B, hC.comp hB, ?_⟩
  change C (B (A (f+g))) = 0
  rw [hA.add, hB.add, eB, zero_add]
  exact eC

theorem MeanZero.of_flip {f : Four} {u : D} (hu : OnUnit u)
    (h : ∀ x, f (u*x) = - f x) : MeanZero f := by
  intro A ha
  refine ⟨_, Avg.pair hu, ?_⟩
  have hz : f + shift u f = 0 := by funext x; simp [shift,h]
  rw [← ha.rot, ← ha.add, hz, ha.zero]

theorem MeanZero.vanish {f : Four} (hf : MeanZero f)
    (hle : ∀ x, OnUnit x → (f x).re ≤ 0) (x : D) (hx : OnUnit x) : (f x).re = 0 := by
  have hi : Avg id := ⟨fun _ _ => rfl, rfl, fun _ _ => rfl, fun _ _ _ _ => le_rfl⟩
  obtain ⟨B,hB,eq⟩ := hf id hi
  change B f = 0 at eq
  have h := hB.le f hle x hx
  rw [eq, Pi.zero_apply, Complex.zero_re] at h
  exact le_antisymm (hle x hx) h

def dilate (i : Fin 4) (z : ℂ) : D := fun j => if i = j then z else 1

theorem dilate_prod (i : Fin 4) (z : ℂ) (x : D) :
    coordProd (dilate i z * x) = z * coordProd x := by
  fin_cases i <;> simp [dilate, coordProd] <;> ring

def Omits (i : Fin 4) (r : Four) : Prop :=
  ∀ z x, r (dilate i z * x) = r x

theorem sign_root (n : ℕ) (hn : 0 < n) : ∃ z : ℂ, ‖z‖ = 1 ∧ z^n = -1 := by
  have ne : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  refine ⟨Complex.exp ((Real.pi * Complex.I) / (n : ℂ)), ?_, ?_⟩
  · simp [Complex.norm_exp,Complex.div_natCast_re]
  · rw [← Complex.exp_nat_mul, mul_div_cancel₀ _ ne, Complex.exp_pi_mul_I]

theorem orthogonal {q r : Four} (hq : Poly q) {i : Fin 4} (hr : Omits i r)
    (g : Four) (n : ℕ)
    (hg : ∀ z x, g (dilate i z*x) = z^n * g x) :
    MeanZero (fun x => r x * conj (coordProd x ^ 2 * (g x*q x))) := by
  induction hq generalizing g n with
  | cn c =>
    obtain ⟨z,hz,pz⟩ := sign_root (2+n) (by omega)
    have hd : OnUnit (dilate i z) := by
      intro j
      by_cases h : i=j <;> simp [dilate,h,hz]
    apply MeanZero.of_flip hd
    intro x
    have eq : coordProd (dilate i z*x)^2*(g (dilate i z*x)*c) =
        -(coordProd x ^ 2*(g x*c)) := by
      rw [dilate_prod,hg]
      calc
        _ = z^(2+n)*(coordProd x ^2*(g x*c)) := by rw [pow_add]; ring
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

theorem Omits.meanZero {r q : Four} {i : Fin 4} (hr : Omits i r) (hq : Poly q) :
    MeanZero (fun x => r x * conj (coordProd x ^ 2 * q x)) := by
  simpa only [one_mul] using orthogonal hq hr (fun _ => 1) 0 (by simp)

end
end BrownThree
