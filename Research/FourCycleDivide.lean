import FourHighestVanish

/-! # Cancellation and symmetric division for homogeneous binary forms -/
namespace TasakaFour.SliceForm
noncomputable section
open Finset BrownThree
variable {n d k : ℕ} {f g h : Binary}

def third (x y : ℚ) := -x-y
def cube (x y : ℚ) := x*y*(-x-y)

theorem third_hom : Hom 1 third := H.xx.neg.sub H.yy
theorem cube_hom : Hom 3 cube := (H.xx.mul H.yy).mul third_hom

theorem Hom.pow (h : Hom n f) (k : ℕ) :
    Hom (n*k) (fun x y => f x y ^ k) := by
  induction k with
  | zero => simpa only [Nat.mul_zero,pow_zero] using H.cn 1
  | succ k ih =>
    rw [Nat.mul_succ]
    simp only [pow_succ]
    exact H.mul ih h

theorem Hom.axis (hf : Hom n f) (y : ℚ) : f 0 y = y^n * f 0 1 := by
  simpa using hf.homog y 0 1 0

open Polynomial in
theorem Hom.cancel (hf : Hom n f) (hg : Hom d g) {a b : ℚ} (hne : f a b ≠ 0)
    (z : ∀ x y, f x y * g x y = 0) (x y : ℚ) : g x y = 0 := by
  obtain ⟨p,hp⟩ := hf.line a b 0 (x-a) (y-b) 0
  obtain ⟨q,hq⟩ := hg.line a b 0 (x-a) (y-b) 0
  have eq : p*q=0 := by
    apply Polynomial.funext
    intro t
    rw [eval_mul,hp,hq,z,eval_zero]
  have pz : p ≠ 0 := by
    intro e
    have r := hp 0
    rw [e,eval_zero] at r
    exact hne (by simpa using r.symm)
  have r := hq 1
  rw [(mul_eq_zero.mp eq).resolve_left pz,eval_zero] at r
  simpa only [one_mul,add_sub_cancel] using r.symm

theorem Hom.cancel_eq (hf : Hom n f) (hg : Hom d g) (hh : Hom d h)
    {a b : ℚ} (hne : f a b ≠ 0)
    (z : ∀ x y, f x y * g x y = f x y * h x y) : ∀ x y, g x y = h x y := by
  intro x y
  exact sub_eq_zero.mp (Hom.cancel (g:=fun u v => g u v - h u v) hf (hg.sub hh) hne
    (fun u v => by rw [mul_sub,z,sub_self]) x y)

theorem split {F : Q3} (hf : H (n+1) F) :
    ∃ g : Binary, Hom n g ∧ ∀ x y, F x y 0 = F 0 y 0 + x*g x y := by
  induction hf with
  | zero => exact ⟨fun _ _ => 0,H.zero,by simp⟩
  | add _ _ ih jh =>
    obtain ⟨f,hf,ef⟩ := ih
    obtain ⟨g,hg,eg⟩ := jh
    refine ⟨fun x y => f x y + g x y,hf.add hg,?_⟩
    intro x y
    dsimp only
    rw [ef x,eg x]
    ring
  | atom i j k t e =>
    cases k with
    | succ k => exact ⟨fun _ _ => 0,H.zero,by simp⟩
    | zero =>
      cases i with
      | zero => exact ⟨fun _ _ => 0,H.zero,by simp⟩
      | succ i =>
        refine ⟨fun x y => t*(x^i*y^j),?_,?_⟩
        · simpa using H.atom i j 0 t (show i+j+0=n by omega)
        · intro x y
          simp only [pow_succ,zero_pow (Nat.succ_ne_zero _),pow_zero]
          ring

theorem Hom.factorX (hf : Hom (n+1) f) (e : f 0 1=0) :
    ∃ g : Binary, Hom n g ∧ ∀ x y, f x y = x*g x y := by
  obtain ⟨g,hg,p⟩ := split hf
  exact ⟨g,hg,fun x y => by rw [p x y,hf.axis,e,mul_zero,zero_add]⟩

theorem Hom.factorY (hf : Hom (n+1) f) (e : f 1 0=0) :
    ∃ g : Binary, Hom n g ∧ ∀ x y, f x y = y*g x y := by
  have h : Hom (n+1) (fun x y => f y x) := hf.comp H.yy H.xx H.zz
  obtain ⟨g,hg,p⟩ := h.factorX e
  exact ⟨fun x y => g y x,hg.comp H.yy H.xx H.zz,fun x y => p y x⟩

theorem Hom.factorZ (hf : Hom (n+1) f) (e : f 1 (-1)=0) :
    ∃ g : Binary, Hom n g ∧ ∀ x y, f x y = (-x-y)*g x y := by
  have h : Hom (n+1) (fun x y => f y (-x-y)) := hf.comp H.yy third_hom H.zz
  obtain ⟨g,hg,p⟩ := h.factorX (by simpa using e)
  refine ⟨fun x y => g (-x-y) x,hg.comp third_hom H.xx H.zz,fun x y => ?_⟩
  simpa only [show -(-x-y)-x=y by ring] using p (-x-y) x

theorem Hom.factorCycle (hf : Hom (n+3) f) (hc : Cycle f) (e : f 0 1=0) :
    ∃ g : Binary, Hom n g ∧ Cycle g ∧ ∀ x y, f x y = cube x y * g x y := by
  obtain ⟨u,hu,p⟩ := hf.factorX e
  have a : f 1 0 = 0 := by
    rw [hc 1 0,hf.axis,e,mul_zero]
  have b : f 1 (-1) = 0 := by
    have := hc 0 1
    simpa using this.symm.trans e
  obtain ⟨v,hv,q⟩ := hu.factorY (by simpa only [p,one_mul] using a)
  obtain ⟨g,hg,r⟩ := hv.factorZ (by simpa only [p,q,one_mul,neg_one_mul,neg_eq_zero] using b)
  have t (x y : ℚ) : f x y = cube x y * g x y := by rw [p,q,r,cube]; ring
  refine ⟨g,hg,?_,t⟩
  unfold Cycle
  apply Hom.cancel_eq (h:=fun x y => g y (-x-y)) cube_hom hg (hg.comp H.yy third_hom H.zz) (a:=1) (b:=1)
    (by norm_num [cube])
  intro x y
  rw [← t,hc x y,t y]
  unfold cube
  ring

#print axioms TasakaFour.SliceForm.Hom.factorCycle

end
end TasakaFour.SliceForm
