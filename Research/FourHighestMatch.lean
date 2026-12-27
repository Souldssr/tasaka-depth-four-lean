import FourCycleSlope

/-!
# A binary obstruction with a missing endpoint

Given the even projection of (x-y)J, a zero endpoint forces four
successive divisions by xy(-x-y). After these divisions the positivity
and trace lemmas apply in the original variables.
-/
namespace TasakaFour.SliceForm
noncomputable section
open Finset BrownThree
variable {n d k : ℕ} {f g h : Binary}

variable {J p : Binary}

def Symmetric (J : Binary) : Prop := ∀ x y, J x y = J y x

def Match (J p : Binary) : Prop := ∀ x y,
  evenPart (fun u v => (u-v)*J u v) x y = 6*x^4*y^4*p x y

private theorem divide4 (hJ : Hom (n+12) J) (c : Cycle J) (hg : Hom d g)
    (e : ∀ x y, (x-y)*J x y + (x+y)*J x (y-x) = x^6*g x y) :
    ∃ f : Binary, Hom n f ∧ Cycle f ∧ ∀ x y, J x y = (cube x y)^4 * f x y := by
  suffices aux : ∀ i : ℕ, i ≤ 4 → ∃ f : Binary,
      Hom (n+(4-i)*3) f ∧ Cycle f ∧ ∀ x y, J x y = cube x y^i * f x y by
    simpa using aux 4 le_rfl
  intro i
  induction i with
  | zero =>
    intro _
    exact ⟨J,hJ,c,by simp⟩
  | succ i ih =>
    intro hi
    obtain ⟨f,hf,cy,h⟩ := ih (by omega)
    let l := n+(4-(i+1))*3
    have t : Hom (l+3) f := by rw [show l+3=n+(4-i)*3 by unfold l; omega]; exact hf
    let F : Binary := fun x y => (y*(-x-y))^i*f x y
    have hF : Hom (2*i+l+2+1) F := by
      rw [show 2*i+l+2+1=2*i+(l+3) by omega]
      have hy : Hom 2 (fun x y => y*(-x-y)) := H.yy.mul third_hom
      exact (Hom.pow hy i).mul t
    have r (x y : ℚ) : J x y = x^i*F x y := by
      rw [h,cube,mul_assoc x y,mul_pow]
      unfold F
      ring
    have b := high_axis (k:=i) (by omega) (by omega : 2 ≤ 2*i+l+2) hF hg
      (by intro x y; rw [← r,← r,e])
    have u : f 0 1=0 := by
      unfold F at b
      exact (mul_eq_zero.mp b).resolve_left (pow_ne_zero _ (by norm_num))
    obtain ⟨w,hw,cw,rw'⟩ := t.factorCycle cy u
    refine ⟨w,hw,cw,?_⟩
    intro x y
    rw [h,rw',pow_succ,mul_assoc]

theorem Match.divide (M : Match J p) (hp : Hom (n+5) p)
    (hJ : Hom (n+12) J) (c : Cycle J) (sy : Symmetric J) (e : p 0 1=0)
    (ev : ∀ x y, p (-x) y = p x y) :
    ∃ f : Binary, Hom n f ∧ Cycle f ∧ ∀ x y, evenPart (A f) x y = 6*p x y := by
  obtain ⟨u,hu,t⟩ := Hom.even_factor (n:=n+3) hp e ev
  let g : Binary := fun x y => 12*(y^4*u x y)
  have hg : Hom (4+(n+3)) g := ((H.yy.pow 4).mul hu).scale 12
  have eq (x y : ℚ) : (x-y)*J x y + (x+y)*J x (y-x) = x^6*g x y := by
    have a := M x y
    simp only [evenPart,sub_neg_eq_add] at a
    have r : J x (-y) = J x (y-x) := by
      rw [sy x (-y),c (-y) x,neg_neg]
    rw [r,t x y] at a
    unfold g
    linear_combination 2*a
  obtain ⟨f,hf,cy,r⟩ := divide4 hJ c hg eq
  refine ⟨f,hf,cy,?_⟩
  have hw : Hom 8 (fun x y => x^4*y^4) := (H.xx.pow 4).mul (H.yy.pow 4)
  apply Hom.cancel_eq (h:=fun x y => 6*p x y) hw hf.of_A.even (hp.scale 6)
    (a:=1) (b:=1) (by norm_num)
  intro x y
  have a := M x y
  simp only [evenPart,r,cube] at a
  unfold evenPart A
  linear_combination a

theorem Match.vanish (M : Match J p) (hn : n=2*k+1) (hk : 1 ≤ k) (hp : Hom (n+5) p)
    (hJ : Hom (n+12) J) (c : Cycle J) (sy : Symmetric J) (e : p 0 1=0)
    (ev : ∀ x y, p (-x) y = p x y) (tr : ZeroTrace p) : ∀ x y, p x y=0 := by
  obtain ⟨f,hf,cy,r⟩ := M.divide hp hJ c sy e ev
  have z : ZeroTrace (evenPart (A f)) := by
    intro x y
    rw [r,r,r]
    linear_combination 6 * tr x y
  have a := highest_vanish hk hn hf cy z
  intro x y
  have b := r x y
  simp only [evenPart,A,a,mul_zero,add_zero,zero_div] at b
  linarith only [b]

#print axioms TasakaFour.SliceForm.Match.divide
#print axioms TasakaFour.SliceForm.Match.vanish

end
end TasakaFour.SliceForm
