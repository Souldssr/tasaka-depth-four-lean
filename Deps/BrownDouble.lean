import BrownProjection

/- The depth-two reduction for slices of the unshuffle coproduct. -/
namespace BrownThree
noncomputable section
open Polynomial

abbrev Bi := ℂ → ℂ → ℂ

def sym2 (f : Bi) (x y : ℂ) : ℂ := f x y + f y x

def pos2 (f : Bi) : Bi := fun x y =>
  (f x y + f (-x) y)/2 - f 0 y - f x 0 + f 0 0

structure Double (f : Bi) : Prop where
  polynomial : ∀ x y : Four, Poly x → Poly y → Poly (fun a => f (x a) (y a))
  neg : ∀ x y, f (-x) (-y) = f x y
  symEven : ∀ x y, sym2 f (-x) y = sym2 f x y
  symZero : ∀ y, sym2 f 0 y = 0
  dual : ∀ x y, f x y + f (y-x) y = sym2 f x (y-x)

variable {f g : Bi}

theorem Double.add (hf : Double f) (hg : Double g) :
    Double (fun x y => f x y + g x y) := by
  constructor
  · exact fun x y hx hy => (hf.polynomial x y hx hy).add (hg.polynomial x y hx hy)
  · intro x y
    rw [hf.neg, hg.neg]
  · intro x y
    linear_combination (norm := (simp only [sym2]; ring)) hf.symEven x y + hg.symEven x y
  · intro y
    linear_combination (norm := (simp only [sym2]; ring)) hf.symZero y + hg.symZero y
  · intro x y
    linear_combination (norm := (simp only [sym2]; ring)) hf.dual x y + hg.dual x y

theorem Double.scale (hf : Double f) (t : ℂ) :
    Double (fun x y => t * f x y) := by
  constructor
  · exact fun x y hx hy => (Poly.cn t).mul (hf.polynomial x y hx hy)
  · intro x y
    rw [hf.neg]
  · intro x y
    linear_combination (norm := (simp only [sym2]; ring)) t * hf.symEven x y
  · intro y
    linear_combination (norm := (simp only [sym2]; ring)) t * hf.symZero y
  · intro x y
    linear_combination (norm := (simp only [sym2]; ring)) t * hf.dual x y

private theorem Double.skew (hf : Double f) (h : ∀ x y, pos2 f x y = 0)
    (x y : ℂ) : sym2 f x y = 0 := by
  have hx := h x y
  have hy := h y x
  have he := hf.symEven x y
  have hz := hf.symZero x
  have hw := hf.symZero y
  have h0 := hf.symZero 0
  have hn := hf.neg (-y) x
  rw [neg_neg] at hn
  unfold pos2 at hx hy
  unfold sym2 at he hz hw h0 ⊢
  linear_combination hx + hy - he/2 + hz + hw - h0 + hn/2

theorem Double.zero (hf : Double f) (h : ∀ x y, pos2 f x y = 0)
    (x y : ℂ) : f x y = 0 := by
  have sk := hf.skew h
  unfold sym2 at sk
  have h0 (a : ℂ) : f 0 a = 0 := by
    have eq := hf.dual a a
    rw [sub_self,hf.skew h] at eq
    linear_combination eq - sk a a / 2
  have h1 (a : ℂ) : f a 0 = 0 := by linear_combination sk a 0 - h0 a
  have odd (a b : ℂ) : f (-a) b = -f a b := by
    have eq := h a b
    rw [pos2,h0,h1,h0] at eq
    linear_combination 2 * eq
  have per (a b : ℂ) : f (a+b) b = f a b := by
    have eq := hf.dual (a+b) b
    rw [hf.skew h,show b-(a+b) = -a by ring,odd] at eq
    linear_combination eq
  by_cases hy : y=0
  · rw [hy,h1]
  have line : Poly1 (fun t => f (t*y) y) := by
    have hp := hf.polynomial _ _ ((Poly.var 0).mul (.cn y)) (.cn y)
    exact hp.line (u := fun t _ => t) (fun i => ⟨X, fun t => by simp⟩)
  have hh (n : ℕ) : f (n*y) y = 0 := by
    induction n with
    | zero => simp [h0]
    | succ n ih => rw [Nat.cast_succ,add_mul,one_mul,per,ih]
  simpa only [div_mul_cancel₀ x hy] using line.naturals hh (x/y)

def powE (i : ℕ) (x : ℂ) : ℂ := x^(2*(i+1))

@[simp] theorem powE_zero (i : ℕ) : powE i 0 = 0 := zero_pow (by omega)
@[simp] theorem powE_neg (i : ℕ) (x : ℂ) : powE i (-x) = powE i x := by
  simp [powE, pow_mul]

theorem powE_swap (i : ℕ) (x y : ℂ) : powE i (y-x) = powE i (x-y) := by
  rw [← neg_sub, powE_neg]

def two (i j : ℕ) : Bi := fun x y =>
  powE i x * powE j y + powE i (x-y) * (powE j x - powE j y)

theorem sym_two (i j : ℕ) (x y : ℂ) :
    sym2 (two i j) x y = powE i x * powE j y + powE i y * powE j x := by
  unfold sym2 two
  rw [powE_swap i x y]
  ring

theorem double_two (i j : ℕ) : Double (two i j) := by
  constructor
  · intro x y hx hy
    exact ((hx.pow _).mul (hy.pow _)).add (((hx.sub hy).pow _).mul
      ((hx.pow _).sub (hy.pow _)))
  · intro x y
    unfold two
    rw [show -x - -y = -(x-y) by ring]
    simp only [powE_neg]
  · intro x y
    simp [sym_two]
  · intro y
    simp [sym_two]
  · intro x y
    rw [sym_two]
    unfold two
    rw [show y-x-y = -x by ring,powE_neg,powE_swap i x y,powE_swap j x y]
    ring

end
end BrownThree
