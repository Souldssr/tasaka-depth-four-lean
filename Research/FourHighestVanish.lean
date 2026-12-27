import FourHighestInner

/-!
# A cyclic trace is orthogonal to even period polynomials

In the factorial pairing the transpose of (x,y) ↦ (y,-x-y) is conjugate
to that map by changing the sign of y. Combining this with strict
positivity proves a vanishing theorem, with no dimension estimate.
-/
namespace TasakaFour.SliceForm
noncomputable section
open Finset

open BrownThree
variable {n m : ℕ} {a b : Seq} {f g : Binary}

abbrev Hom (n : ℕ) (f : Binary) := H n (fun x y _ => f x y)
def ZeroTrace (f : Binary) : Prop := ∀ x y,
  f x y + f y (-x-y) + f (-x-y) x = 0

theorem poly_Hom (n : ℕ) (a : Seq) : Hom n (poly n a) := by
  apply H.sum _ (fun i x y _ => a i * (x^i*y^(n-i)))
  intro i hi
  have := mem_range.mp hi
  simpa using H.atom i (n-i) 0 (a i) (show i+(n-i)+0=n by omega)

theorem Hom.exists_poly (h : Hom n f) : ∃ a : Seq, ∀ x y, poly n a x y = f x y :=
  repr h

theorem inner_congr (h : ∀ x y, poly n a x y = poly n b x y) (c : Seq) :
    inner n a c = inner n b c := by
  unfold inner
  apply sum_congr rfl
  intro i hi
  rw [coeff_eq h i (Nat.le_of_lt_succ (mem_range.mp hi))]

theorem inner_combine (n : ℕ) (a b c d : Seq) :
    inner n (fun i => a i + b i + c i) d = inner n a d + inner n b d + inner n c d := by
  simp only [inner,mul_add,add_mul,sum_add_distrib]

theorem trace_zero {a b : Seq} (ha : ZeroTrace (poly n a))
    (hb : ∀ x y, poly n b x y = poly n b (-y) (x-y)) : inner n a b = 0 := by
  have h := poly_Hom n a
  obtain ⟨u,hu⟩ := repr (h.comp H.yy (H.xx.neg.sub H.yy) H.zz)
  obtain ⟨v,hv⟩ := repr (h.comp (H.xx.neg.sub H.yy) H.xx H.zz)
  have l : inner n u b = inner n a b := by
    apply adjoint 0 1 (-1) (-1)
    · intro x y
      rw [hu]
      congr 1 <;> ring
    · intro x y
      conv_lhs => rw [hb]
      congr 1 <;> ring
  have r : inner n v b = inner n a b := by
    apply adjoint (-1) (-1) 1 0
    · intro x y
      rw [hv]
      congr 1 <;> ring
    · intro x y
      conv_lhs => rw [hb,hb (-y) (x-y)]
      congr 1 <;> ring
  have e : inner n (fun i => a i + u i + v i) b = inner n (fun _ => 0) b := by
    apply inner_congr
    intro x y
    have p := ha x y
    rw [← hu x y,← hv x y] at p
    simpa only [poly,add_mul,sum_add_distrib,zero_mul,sum_const_zero] using p
  rw [inner_combine,l,r,show inner n (fun _ => 0) b = 0 by simp [inner]] at e
  linarith only [e]

theorem orthogonal (ha : ZeroTrace (poly n a)) (he : ∀ x y, poly n a x (-y) = poly n a x y)
    (hg : Hom n g) (hc : Cycle g) (hb : ∀ x y, poly n b x y = evenPart g x y) :
    inner n a b = 0 := by
  obtain ⟨u,hu⟩ := hg.exists_poly
  obtain ⟨v,hv⟩ := repr (hg.comp H.xx H.yy.neg H.zz)
  have l : inner n a v = 0 := by
    apply trace_zero ha
    intro x y
    rw [hv,hv,hc x (-y)]
    congr 1
    ring
  have r : inner n a u = inner n a v := by
    apply adjoint 1 0 0 (-1)
    · intro x y
      simpa using (he x y).symm
    · intro x y
      rw [hv,hu]
      congr 1 <;> ring
  have e : inner n b a = inner n (fun i => (u i + v i)/2) a := by
    apply inner_congr
    intro x y
    rw [hb,evenPart,← hu x y,← hv x y,poly,poly,poly,← sum_add_distrib,div_eq_mul_inv,sum_mul]
    apply sum_congr rfl
    intro i _
    ring
  rw [inner_swap,e]
  have eq : inner n (fun i => (u i + v i)/2) a = (inner n u a + inner n v a)/2 := by
    rw [inner,inner,inner,← sum_add_distrib,div_eq_mul_inv,sum_mul]
    apply sum_congr rfl
    intro i _
    ring
  rw [eq,inner_swap n u,inner_swap n v,r,l]
  norm_num

theorem Cycle.sum_cycle (h : Cycle f) : Cycle (B f) := by
  intro x y
  rw [h.traces,h.traces y,show -y-(-x-y)=x by ring]
  ring

theorem Hom.of_A (h : Hom n f) : Hom (n+5) (A f) := by
  rw [Nat.add_comm]
  exact ((H.xx.sub H.yy).mul ((H.xx.add H.yy).pow 4)).mul h

theorem Hom.of_B (h : Hom n f) (hc : Cycle f) : Hom (n+5) (B f) := by
  have e : B f = fun x y => A f x y + A f y (-x-y) + A f (-x-y) x :=
    funext fun x => funext fun y => hc.traces x y
  rw [e]
  exact (h.of_A.add (h.of_A.comp H.yy (H.xx.neg.sub H.yy) H.zz)).add
    (h.of_A.comp (H.xx.neg.sub H.yy) H.xx H.zz)

theorem Hom.even (h : Hom n f) : Hom n (evenPart f) := by
  have e := (h.add (h.comp H.xx H.yy.neg H.zz)).scale (2:ℚ)⁻¹
  simpa only [Hom,evenPart,div_eq_mul_inv,mul_comm (2:ℚ)⁻¹] using e

theorem highest_vanish (hm : 1 ≤ m) (hn : n=2*m+1) (hf : Hom n f) (cy : Cycle f)
    (h : ZeroTrace (evenPart (A f))) : ∀ x y, f x y = 0 := by
  obtain ⟨a,ha⟩ := repr (hf.comp (H.xx.add H.yy) (H.xx.sub H.yy) H.zz)
  obtain ⟨b,hb⟩ := hf.of_A.even.exists_poly
  obtain ⟨c,hc⟩ := (hf.of_B cy).even.exists_poly
  have e : poly (n+5) b = evenPart (A f) := funext fun x => funext fun y => hb x y
  have he : ∀ x y, poly (n+5) b x (-y) = poly (n+5) b x y := by
    intro x y
    rw [hb,hb,evenPart,evenPart,neg_neg,add_comm]
  have z := orthogonal (a:=b) (by rwa [e]) he (hf.of_B cy) cy.sum_cycle hc
  intro x y
  by_contra ne
  exact (highest_positive (a:=a) (H:=f) hm hn cy ha hb hc ⟨x,y,ne⟩).ne' z

#print axioms TasakaFour.SliceForm.orthogonal
#print axioms TasakaFour.SliceForm.highest_vanish

end
end TasakaFour.SliceForm
