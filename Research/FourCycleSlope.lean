import FourCycleDivide

/-!
# The first nonzero term under a triangular substitution

The difference in the second variable is a multiple of the first.
Its value after division at (0,1) is the degree times the old endpoint.
-/
namespace TasakaFour.SliceForm
noncomputable section
open Finset BrownThree
variable {n d k : ℕ} {f g h : Binary}

private theorem slope_pow (n : ℕ) :
    ∃ r : Binary, Hom n r ∧ r 0 1 = (n:ℚ)+1 ∧
      ∀ x y, y^(n+1) - (y-x)^(n+1) = x*r x y := by
  induction n with
  | zero =>
    exact ⟨fun _ _ => 1,H.cn 1,by norm_num,by intro x y; ring⟩
  | succ n ih =>
    obtain ⟨r,hr,e,t⟩ := ih
    refine ⟨fun x y => r x y*y+(y-x)^(n+1),
      (hr.mul H.yy).add ((H.yy.sub H.xx).pow _),?_,?_⟩
    · simp [e]
    intro x y
    rw [pow_succ y (n+1),pow_succ (y-x) (n+1)]
    linear_combination y * t x y

theorem Hom.slope (hf : Hom (n+1) f) :
    ∃ r : Binary, Hom n r ∧ r 0 1 = ((n:ℚ)+1)*f 0 1 ∧
      ∀ x y, f x y - f x (y-x) = x*r x y := by
  obtain ⟨r,hr,e,t⟩ := slope_pow n
  obtain ⟨u,hu,q⟩ := split hf
  refine ⟨fun x y => f 0 1*r x y + (u x y-u x (y-x)),
    (hr.scale (f 0 1)).add (hu.sub (hu.comp H.xx (H.yy.sub H.xx) H.zz)),?_,?_⟩
  · simp only [e,sub_zero,sub_self,add_zero,mul_comm]
  intro x y
  rw [q x y,q x (y-x),hf.axis y,hf.axis (y-x)]
  linear_combination f 0 1 * t x y

theorem Hom.even_factor (hf : Hom (n+2) f)
    (e : f 0 1 = 0) (ev : ∀ x y, f (-x) y = f x y) :
    ∃ g : Binary, Hom n g ∧ ∀ x y, f x y = x^2*g x y := by
  obtain ⟨h,hh,u⟩ := hf.factorX e
  have eq : ∀ x y, h x y = -h (-x) y := by
    apply Hom.cancel_eq (f:=fun x _ => x) (h:=fun x y => -h (-x) y)
      H.xx hh (hh.comp H.xx.neg H.yy H.zz).neg (a:=1) (b:=0) one_ne_zero
    intro x y
    rw [← u,← ev x y,u (-x) y]
    ring
  have z : h 0 1=0 := by
    have t := eq 0 1
    rw [neg_zero] at t
    linarith
  obtain ⟨g,hg,v⟩ := hh.factorX z
  exact ⟨g,hg,fun x y => by rw [u,v]; ring⟩

open Polynomial in
theorem Hom.axis_agree (hf : Hom n f) (hg : Hom d g)
    (e : ∀ x, x ≠ 0 → f x 1 = g x 1) : f 0 1 = g 0 1 := by
  obtain ⟨p,hp⟩ := hf.line 0 1 0 1 0 0
  obtain ⟨q,hq⟩ := hg.line 0 1 0 1 0 0
  simp only [zero_add,mul_one,mul_zero,add_zero] at hp hq
  have eq : p - q = 0 := by
    apply Polynomial.eq_zero_of_infinite_isRoot
    apply (Set.infinite_range_of_injective (show Function.Injective
      (fun i : ℕ => (i:ℚ)+1) from fun i j h => by exact_mod_cast add_right_cancel h)).mono
    rintro _ ⟨i,rfl⟩
    change (p-q).eval ((i:ℚ)+1) = 0
    rw [eval_sub,hp,hq,e _ (by positivity),sub_self]
  rw [← hp,← hq,sub_eq_zero.mp eq]

theorem high_axis (hk : k ≤ 3) (hn : 2 ≤ n) (hf : Hom (n+1) f) (hg : Hom d g)
    (e : ∀ x y, (x-y)*(x^k*f x y) + (x+y)*(x^k*f x (y-x)) = x^6*g x y) :
    f 0 1 = 0 := by
  obtain ⟨r,hr,z,t⟩ := hf.slope
  let u : Binary := fun x y => 2*f x y - r x y*(x+y)
  let v : Binary := fun x y => x^(5-k)*g x y
  have hu : Hom (n+1) u := (hf.scale 2).sub (hr.mul (H.xx.add H.yy))
  have hv : Hom (5-k+d) v := (H.xx.pow (5-k)).mul hg
  have a : ∀ x, x ≠ 0 → u x 1 = v x 1 := by
    intro x hx
    apply mul_left_cancel₀ (pow_ne_zero (k+1) hx)
    unfold u v
    have ex : x^(k+1)*x^(5-k)=x^6 := by rw [← pow_add,show k+1+(5-k)=6 by omega]
    rw [← mul_assoc _ _ (g x 1),ex,pow_succ]
    linear_combination e x 1 + x^k*(x+1)*t x 1
  have eq := hu.axis_agree hv a
  have h : (2:ℚ) ≤ n := by exact_mod_cast hn
  simp only [u,v,z,zero_add,mul_one,zero_pow (by omega : 5-k ≠ 0),zero_mul] at eq
  have c : (n:ℚ)+1-2 ≠ 0 := by linarith
  apply (mul_eq_zero.mp (show ((n:ℚ)+1-2)*f 0 1=0 by linear_combination -eq)).resolve_left c

#print axioms TasakaFour.SliceForm.high_axis

end
end TasakaFour.SliceForm
