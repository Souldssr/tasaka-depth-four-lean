import BrownPoly

/- Homogeneous rational polynomial functions. The grading is an explicit index.
   Keeping functions in the statements makes changes of variables transparent. -/
namespace BrownThree
noncomputable section
open Finset
abbrev Q3 := ℚ → ℚ → ℚ → ℚ

inductive H (d : ℕ) : Q3 → Prop where
  | zero : H d (fun _ _ _ => 0)
  | atom (a b c : ℕ) (t : ℚ) (h : a+b+c=d) :
      H d (fun x y z => t * (x^a * (y^b * z^c)))
  | add {f g : Q3} : H d f → H d g → H d (fun x y z => f x y z + g x y z)

namespace H
variable {d e : ℕ} {f g : Q3}

theorem scale (hf : H d f) (r : ℚ) : H d (fun x y z => r * f x y z) := by
  induction hf with
  | zero => simpa only [mul_zero] using H.zero (d := d)
  | atom a b c t h => simpa only [mul_assoc] using H.atom a b c (r*t) h
  | add _ _ ha hb => simp only [mul_add]; exact ha.add hb

theorem neg (hf : H d f) : H d (fun x y z => -f x y z) := by
  simpa only [neg_one_mul] using hf.scale (-1)

theorem sub (hf : H d f) (hg : H d g) : H d (fun x y z => f x y z - g x y z) := by
  simpa only [sub_eq_add_neg] using hf.add hg.neg

theorem mono (a b c : ℕ) (h : a+b+c=d) : H d (fun x y z => x^a * (y^b * z^c)) := by
  simpa only [one_mul] using H.atom a b c 1 h

theorem mul (hf : H d f) (hg : H e g) : H (d+e) (fun x y z => f x y z * g x y z) := by
  induction hf with
  | zero => simp only [zero_mul]; exact H.zero
  | add _ _ ha hb => simp only [add_mul]; exact ha.add hb
  | atom a b c t h =>
    induction hg with
    | zero => simp only [mul_zero]; exact H.zero
    | add _ _ ha hb => simp only [mul_add]; exact ha.add hb
    | atom i j k r u =>
      convert H.atom (a+i) (b+j) (c+k) (t*r) (show a+i+(b+j)+(c+k)=d+e by omega) using 1
      funext x y z
      simp only [pow_add]
      ring

theorem cn (t : ℚ) : H 0 (fun _ _ _ => t) := by simpa using H.atom 0 0 0 t rfl
theorem xx : H 1 (fun x _ _ => x) := by simpa using H.mono 1 0 0 rfl
theorem yy : H 1 (fun _ y _ => y) := by simpa using H.mono 0 1 0 rfl
theorem zz : H 1 (fun _ _ z => z) := by simpa using H.mono 0 0 1 rfl

theorem pow (hf : H 1 f) (n : ℕ) : H n (fun x y z => (f x y z)^n) := by
  induction n with
  | zero => simp only [pow_zero]; exact cn 1
  | succ n ih => simp only [pow_succ]; exact ih.mul hf

theorem comp (hf : H d f) {a b c : Q3} (ha : H 1 a) (hb : H 1 b) (hc : H 1 c) :
    H d (fun x y z => f (a x y z) (b x y z) (c x y z)) := by
  induction hf with
  | zero => exact H.zero
  | add _ _ h k => exact h.add k
  | atom i j k r h =>
    rw [← h,add_assoc]
    exact ((ha.pow i).mul ((hb.pow j).mul (hc.pow k))).scale r

theorem sum {ι : Type} (s : Finset ι) (F : ι → Q3) (h : ∀ i ∈ s, H d (F i)) :
    H d (fun x y z => ∑ i ∈ s, F i x y z) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [sum_empty]; exact H.zero
  | @insert i s hi ih =>
    simp only [sum_insert hi]
    exact (h i (mem_insert_self _ _)).add (ih (fun j hj => h j (mem_insert_of_mem hj)))

theorem homog (hf : H d f) (t x y z : ℚ) :
    f (t*x) (t*y) (t*z) = t^d * f x y z := by
  induction hf with
  | zero => exact (mul_zero _).symm
  | add _ _ h k => dsimp only; rw [h,k,mul_add]
  | atom a b c r e => rw [← e]; simp only [mul_pow,pow_add]; ring

open Polynomial in
theorem line (hf : H d f) (x y z u v w : ℚ) :
    ∃ p : ℚ[X], ∀ t : ℚ, p.eval t = f (x+t*u) (y+t*v) (z+t*w) := by
  induction hf with
  | zero => exact ⟨0,fun _ => eval_zero⟩
  | add _ _ ha hb =>
    obtain ⟨p,hp⟩ := ha
    obtain ⟨q,hq⟩ := hb
    exact ⟨p+q,fun t => by rw [eval_add,hp,hq]⟩
  | atom a b c r _ =>
    exact ⟨C r * ((C x+X*C u)^a * ((C y+X*C v)^b * (C z+X*C w)^c)),fun t => by
      simp only [eval_mul,eval_pow,eval_C,eval_add,eval_X]⟩

open Polynomial in
theorem specialize (hf : H d f) (x y z u v w : ℚ)
    (h : ∀ n : ℕ, f (x+n*u) (y+n*v) (z+n*w) = 0) (t : ℚ) :
    f (x+t*u) (y+t*v) (z+t*w) = 0 := by
  obtain ⟨p,hp⟩ := hf.line x y z u v w
  have pz : p = 0 := by
    apply p.eq_zero_of_infinite_isRoot
    apply (Set.infinite_range_of_injective (Nat.cast_injective (R := ℚ))).mono
    rintro _ ⟨n,rfl⟩
    exact (hp n).trans (h n)
  rw [← hp,pz,eval_zero]

end H

end
end BrownThree
