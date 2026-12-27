import FourAngle
import FourKernel

/-!
# Verified cosine enclosures

We first divide the angle by 2^14. The quadratic Taylor estimate on
that interval, with a uniform remainder, is followed by 14 applications
of the identity 1 + cos(2x) = 2 cos²(x). The computation uses integers.
-/
namespace TasakaFour.Finite
noncomputable section
open scoped Real

theorem cast_floor (a b : ℕ) : ((a/b : ℕ) : ℝ) * b ≤ a := by
  exact_mod_cast (show a/b*b ≤ a by rw [mul_comm]; exact Nat.mul_div_le a b)

theorem cast_ceil (a b : ℕ) (h : 0 < b) :
    (a : ℝ) ≤ (((a/b : ℕ) : ℝ)+1) * b := by
  exact_mod_cast (show a ≤ (a/b+1)*b by
    rw [mul_comm]
    exact (Nat.lt_mul_div_succ a h).le)

theorem cast_sub_min (a b : ℕ) : (a : ℝ)-b ≤ ((a-b : ℕ) : ℝ) := by
  rcases le_total b a with e|e
  · rw [Nat.cast_sub e]
  · exact le_trans (sub_nonpos.mpr (by exact_mod_cast e)) (by positivity)

theorem cast_sub_le {a b : ℕ} {t : ℝ} (ht : 0 ≤ t) (h : (a : ℝ) - b ≤ t) :
    ((a-b : ℕ) : ℝ) ≤ t := by
  rcases le_total b a with e|e
  · rwa [Nat.cast_sub e]
  · simpa only [Nat.sub_eq_zero_of_le e,Nat.cast_zero] using ht

def precision : ℕ := 100000000000000000000
def seed : ℕ := 319579330809508

def initialLo (k : ℕ) := 2*precision - (((seed+1)*k)^2 / (2*precision) + 1)
def initialHi (k : ℕ) := 2*precision+10000 - ((seed*k)^2 / (2*precision))

def grow (a : ℕ) := 2*(a-precision)^2 / precision

def trackLo (k : ℕ) : ℕ → ℕ
  | 0 => initialLo k
  | n+1 => grow (trackLo k n)
def trackHi (k : ℕ) : ℕ → ℕ
  | 0 => initialHi k
  | n+1 => grow (trackHi k n) + 1

def argument (k n : ℕ) := step*k/16384 * (2:ℝ)^n

theorem precision_pos : (0 : ℝ) < precision := by norm_num [precision]

private theorem remainder {x : ℝ} (hx : 0 ≤ x) (h : x ≤ 1/5000) :
    Real.cos x ≤ 1 - x^2/2 + 1/10000000000000000 := by
  have hx' : 0 ≤ x/2 := by linarith
  have hn : 0 ≤ x/2 - (x/2)^3/6 := by
    have he := pow_le_pow_left₀ hx h 2
    nlinarith only [hx,mul_le_mul_of_nonneg_left he hx]
  have a := pow_le_pow_left₀ hn (Real.sin_ge_sub_cube hx') 2
  rw [Real.sin_sq_eq_half_sub, mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)] at a
  linarith only [a,pow_le_pow_left₀ hx h 4,show 0 ≤ x^6 by positivity]

private theorem initial_bounds {k : ℕ} (hk : k ≤ 60) :
    (initialLo k : ℝ) ≤ precision * (1 + Real.cos (argument k 0)) ∧
    (precision : ℝ) * (1 + Real.cos (argument k 0)) ≤ initialHi k := by
  let x := argument k 0
  have a : (seed : ℝ) ≤ precision * (step/16384) := by
    norm_num only [precision,seed,Nat.cast_ofNat,step]
    linarith [Real.pi_gt_d20]
  have b : (precision : ℝ) * (step/16384) ≤ seed + 1 := by
    norm_num only [precision,seed,Nat.cast_ofNat,step]
    linarith [Real.pi_lt_d20]
  have xa : (seed : ℝ)*k ≤ precision*x := by
    unfold x argument
    linarith only [mul_le_mul_of_nonneg_right a (Nat.cast_nonneg (α:=ℝ) k)]
  have xb : (precision:ℝ)*x ≤ ((seed:ℝ)+1)*k := by
    unfold x argument
    linarith only [mul_le_mul_of_nonneg_right b (Nat.cast_nonneg (α:=ℝ) k)]
  have hx : 0 ≤ x := by unfold x argument step; positivity
  have hs : x ≤ 1/5000 := by
    have e : (k:ℝ) ≤ 60 := by exact_mod_cast hk
    norm_num only [seed,precision,Nat.cast_ofNat] at xb
    linarith
  have ha := pow_le_pow_left₀ (by positivity) xa 2
  have hb := pow_le_pow_left₀ (by positivity) xb 2
  have hu := cast_floor ((seed*k)^2) (2*precision)
  have hl := cast_ceil (((seed+1)*k)^2) (2*precision) (by decide)
  have p := precision_pos
  have rem := remainder hx hs
  change _ ≤ (precision:ℝ)*(1+Real.cos x) ∧ (precision:ℝ)*(1+Real.cos x) ≤ _
  constructor
  · unfold initialLo
    apply cast_sub_le (mul_nonneg p.le (by linarith [Real.neg_one_le_cos x]))
    push_cast at hl ⊢
    apply (mul_le_mul_iff_left₀ p).mp
    linarith only [hl,hb,mul_le_mul_of_nonneg_left (Real.one_sub_sq_div_two_le_cos (x:=x))
      (sq_nonneg (precision:ℝ))]
  · unfold initialHi
    refine le_trans ?_ (cast_sub_min _ _)
    push_cast at hu ⊢
    apply (mul_le_mul_iff_left₀ p).mp
    have hrem := mul_le_mul_of_nonneg_left rem (sq_nonneg (precision:ℝ))
    norm_num only [precision,Nat.cast_ofNat] at ha hu hrem ⊢
    linarith only [ha,hu,hrem]

private theorem lift_bounds {a b : ℕ} {x : ℝ} (hx : 0 ≤ Real.cos x)
    (l : (a : ℝ) ≤ precision * (1 + Real.cos x))
    (u : (precision : ℝ) * (1 + Real.cos x) ≤ b) :
    (grow a : ℝ) ≤ precision * (1 + Real.cos (2*x)) ∧
    (precision : ℝ) * (1 + Real.cos (2*x)) ≤ grow b + 1 := by
  have p := precision_pos
  have lo := cast_sub_le (a:=a) (b:=precision) (mul_nonneg p.le hx) (by linarith only [l])
  have hi : (precision:ℝ)*Real.cos x ≤ ((b-precision : ℕ):ℝ) :=
    le_trans (by linarith only [u]) (cast_sub_min b precision)
  have c := cast_floor (2*(a-precision)^2) precision
  have d := cast_ceil (2*(b-precision)^2) precision (by decide)
  unfold grow
  rw [Real.cos_two_mul]
  push_cast at c d ⊢
  constructor <;> apply (mul_le_mul_iff_left₀ p).mp
  · linarith only [c,pow_le_pow_left₀ (Nat.cast_nonneg (α:=ℝ) (a-precision)) lo 2]
  · linarith only [d,pow_le_pow_left₀ (mul_nonneg p.le hx) hi 2]

private theorem track {k n : ℕ} (hk : k ≤ 60) (hn : n ≤ 14) :
    (trackLo k n : ℝ) ≤ precision * (1 + Real.cos (argument k n)) ∧
    (precision : ℝ) * (1 + Real.cos (argument k n)) ≤ trackHi k n := by
  induction n with
  | zero => exact initial_bounds hk
  | succ n ih =>
    have a : 0 ≤ argument k n := by unfold argument step; positivity
    have b : argument k n ≤ π/2 := by
      have s : step*k ≤ π := (mul_le_mul_of_nonneg_left
        (show (k:ℝ) ≤ 60 by exact_mod_cast hk) step_pos.le).trans_eq step_mul
      have t : (2:ℝ)^n ≤ 8192 := by
        exact (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (show n ≤ 13 by omega)).trans
          (by norm_num)
      have h := step_pos
      unfold argument
      linarith only [s,mul_le_mul_of_nonneg_left t (show 0 ≤ step*k by positivity)]
    have eq : argument k (n+1) = 2 * argument k n := by
      rw [argument,argument,pow_succ]
      ring
    rw [eq,trackLo,trackHi,Nat.cast_add,Nat.cast_one]
    exact lift_bounds (Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos],b⟩)
      (ih (by omega)).1 (ih (by omega)).2

def trigTest (k : ℕ) : Bool :=
  decide (cosLo k * precision ≤ trackLo k 14 * trig) &&
  decide (trackHi k 14 * trig ≤ (cosGuess k+10) * precision)

set_option maxRecDepth 8192 in
private theorem trig_checked : forallN trigTest 61 = true := by decide +kernel

theorem cos_enclosure {k : ℕ} (hk : k ≤ 60) :
    (cosLo k : ℝ) ≤ trig * (1 + co k) ∧ (trig : ℝ) * (1 + co k) ≤ cosHi k := by
  have e := forallN_spec trig_checked (i:=k) (by omega)
  simp only [trigTest,Bool.and_eq_true,decide_eq_true_eq] at e
  have a : (cosLo k : ℝ) * precision ≤ (trackLo k 14 : ℝ) * trig := by exact_mod_cast e.1
  have b : (trackHi k 14 : ℝ) * trig ≤ ((cosGuess k : ℝ)+10)*precision := by exact_mod_cast e.2
  have d : argument k 14 = step*k := by unfold argument; ring
  have ⟨l,u⟩ := track (n:=14) hk (by decide)
  rw [d] at l u
  have p := precision_pos
  have t : 0 ≤ (trig:ℝ) := by positivity
  rw [cosHi,Nat.cast_min,Nat.cast_mul,Nat.cast_add]
  norm_num only [Nat.cast_ofNat]
  unfold co
  refine ⟨?_,le_min ?_ ?_⟩
  · apply (mul_le_mul_iff_left₀ p).mp
    linarith only [a,mul_le_mul_of_nonneg_right l t]
  · linarith only [mul_le_mul_of_nonneg_left (Real.cos_le_one (step*k)) t]
  · apply (mul_le_mul_iff_left₀ p).mp
    linarith only [b,mul_le_mul_of_nonneg_right u t]

#print axioms TasakaFour.Finite.cos_enclosure
end
end TasakaFour.Finite
