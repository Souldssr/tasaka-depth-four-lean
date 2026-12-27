import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Push
import Mathlib.Tactic.GCongr
import Mathlib.Data.Fin.VecNotation

/- Polynomial functions on four complex variables.
   The inductive description lets us keep all composition lemmas independent
   of monomial ordering. -/
namespace BrownThree
noncomputable section
open Polynomial
abbrev D := Fin 4 → ℂ
abbrev Four := D → ℂ
abbrev Tri := ℂ → ℂ → ℂ → ℂ

inductive Poly : Four → Prop where
  | cn (c : ℂ) : Poly (fun _ => c)
  | add {f g : Four} : Poly f → Poly g → Poly (fun x => f x + g x)
  | mulVar {f : Four} : Poly f → (i : Fin 4) → Poly (fun x => f x * x i)

theorem Poly.var (i : Fin 4) : Poly (fun x => x i) := by
  simpa only [one_mul] using (Poly.cn 1).mulVar i

theorem Poly.mul {f g : Four} (hf : Poly f) (hg : Poly g) :
    Poly (fun x => f x * g x) := by
  induction hg with
  | cn c =>
    induction hf with
    | cn a => exact Poly.cn (a*c)
    | add _ _ hi hj => simpa only [add_mul] using hi.add hj
    | mulVar _ i hi =>
      convert hi.mulVar i using 1
      funext x
      ring
  | add _ _ hi hj => simpa only [mul_add] using hi.add hj
  | mulVar _ i hi => simpa only [mul_assoc] using hi.mulVar i

theorem Poly.neg {f : Four} (hf : Poly f) : Poly (fun x => -f x) := by
  simpa only [neg_one_mul] using (Poly.cn (-1)).mul hf

theorem Poly.sub {f g : Four} (hf : Poly f) (hg : Poly g) :
    Poly (fun x => f x - g x) := by
  simpa only [sub_eq_add_neg] using hf.add hg.neg

theorem Poly.pow {f : Four} (hf : Poly f) (n : ℕ) :
    Poly (fun x => f x ^ n) := by
  induction n with
  | zero => simpa only [pow_zero] using Poly.cn 1
  | succ n ih => simpa only [pow_succ] using ih.mul hf

theorem Poly.comp {f : Four} (hf : Poly f) {v : D → D}
    (hv : ∀ i, Poly (fun x => v x i)) : Poly (fun x => f (v x)) := by
  induction hf with
  | cn a => exact Poly.cn a
  | add _ _ hi hj => exact hi.add hj
  | mulVar _ i hi => exact hi.mul (hv i)

def Poly3 (f : Tri) : Prop := ∀ x y z : Four, Poly x → Poly y → Poly z →
  Poly (fun a => f (x a) (y a) (z a))

def Poly1 (f : ℂ → ℂ) : Prop := ∃ p : ℂ[X], ∀ t, f t = p.eval t

theorem Poly.line {f : Four} (hf : Poly f) {u : ℂ → D}
    (hu : ∀ i, Poly1 (fun t => u t i)) : Poly1 (fun t => f (u t)) := by
  induction hf with
  | cn c => exact ⟨C c, fun t => (eval_C (x := t)).symm⟩
  | add _ _ hi hj =>
    obtain ⟨p, hp⟩ := hi
    obtain ⟨q, hq⟩ := hj
    exact ⟨p+q, fun t => by rw [eval_add, ← hp, ← hq]⟩
  | mulVar _ i hi =>
    obtain ⟨p, hp⟩ := hi
    obtain ⟨q, hq⟩ := hu i
    exact ⟨p*q, fun t => by rw [eval_mul, ← hp, ← hq]⟩

theorem Poly.cancel {f g : Four} (hf : Poly f) (hg : Poly g) (a : D) (ha : f a ≠ 0)
    (h : ∀ x, f x * g x = 0) (b : D) : g b = 0 := by
  let u : ℂ → D := fun s i => a i + s * (b i - a i)
  have hu : ∀ i, Poly1 (fun s => u s i) := fun i =>
    ⟨C (a i) + X * C (b i - a i), fun t => by simp [u]⟩
  obtain ⟨p, hp⟩ := hf.line hu
  obtain ⟨q, hq⟩ := hg.line hu
  have h0 : p*q = 0 := Polynomial.funext fun t => by
    rw [eval_mul, eval_zero, ← hp, ← hq, h]
  have hn : p ≠ 0 := by
    intro he
    apply ha
    have hh := hp 0
    have hz : u 0 = a := by funext i; simp [u]
    change f (u 0) = _ at hh
    rwa [hz, he, eval_zero] at hh
  have he := (mul_eq_zero.mp h0).resolve_left hn
  have ho : u 1 = b := by funext i; simp [u]
  have hh := hq 1
  change g (u 1) = _ at hh
  rwa [ho, he, eval_zero] at hh

theorem Poly1.zeros {f : ℂ → ℂ} (hf : Poly1 f) {s : Set ℂ} (hs : s.Infinite)
    (h : ∀ x ∈ s, f x = 0) (t : ℂ) : f t = 0 := by
  obtain ⟨p, hp⟩ := hf
  have h0 : p = 0 := p.eq_zero_of_infinite_isRoot (hs.mono (by
    intro x hx
    show p.eval x = 0
    exact (hp x).symm.trans (h x hx)))
  rw [hp, h0, eval_zero]

theorem Poly1.naturals {f : ℂ → ℂ} (hf : Poly1 f) (h : ∀ n : ℕ, f n = 0)
    (t : ℂ) : f t = 0 := by
  apply hf.zeros (Set.infinite_range_of_injective (Nat.cast_injective (R := ℂ))) _ t
  rintro _ ⟨n, rfl⟩
  exact h n

end
end BrownThree
