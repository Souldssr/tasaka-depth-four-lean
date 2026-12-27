import BrownPoly

/- Rational interpolation for alternating binary forms. Each additional
   test at an integer > 2 supplies a six-element orbit. -/
namespace BrownThree
noncomputable section
open Finset

private theorem joinAt (x : ℚ) (s t : Finset ℚ) (a : ∀ y ∈ s, x < y)
    (b : ∀ y ∈ t, y < x) :
    (insert x (s ∪ t)).card = s.card + t.card + 1 := by
  have e : Disjoint s t := by
    apply disjoint_left.mpr
    intro y hy ht
    exact (a y hy).not_ge (b y ht).le
  have h : x ∉ s ∪ t := by
    rw [mem_union]
    exact not_or.mpr ⟨fun hs => (a x hs).false,fun ht => (b x ht).false⟩
  rw [card_insert_of_notMem h,card_union_of_disjoint e]

private theorem reflect_set (s : Finset ℚ) (P : ℚ → Prop)
    (hr : ∀ x, P x → P (1-x)) (hh : P (1/2))
    (hs : ∀ x ∈ s, 1/2 < x ∧ P x) :
    ∃ t : Finset ℚ, t.card = s.card + s.card + 1 ∧ ∀ x ∈ t, P x := by
  let r : ℚ → ℚ := fun x => 1-x
  have ri : Function.Injective r := by intro x y h; unfold r at h; linarith
  refine ⟨insert (1/2) (s ∪ s.image r),?_,?_⟩
  · rw [joinAt _ _ _ (fun x hx => (hs x hx).1),card_image_of_injective _ ri]
    intro y hy
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
    unfold r
    linarith [(hs x hx).1]
  · intro y hy
    simp only [mem_insert,mem_union,mem_image] at hy
    rcases hy with rfl|hy|⟨x,hx,rfl⟩
    · exact hh
    · exact (hs y hy).2
    · exact hr x (hs x hx).2

theorem six_roots (m : ℕ) (P : ℚ → Prop) (h1 : P 1) (hh : P (1/2))
    (hr : ∀ x, P x → P (1-x)) (hi : ∀ x, 0 < x → P x → P x⁻¹)
    (ht : ∀ j : Fin m, P ((j.val : ℚ)+3)) :
    ∃ t : Finset ℚ, t.card = 6*m+5 ∧ ∀ x ∈ t, P x := by
  let f : Fin m → ℚ := fun j => (j.val : ℚ)+3
  let s := univ.image f
  have fi : Function.Injective f := by
    intro i j e
    apply Fin.ext
    unfold f at e
    exact_mod_cast add_right_cancel e
  have hs : s.card = m := by simp only [s,card_image_of_injective _ fi,card_univ,Fintype.card_fin]
  have ps (x : ℚ) (hx : x ∈ s) : 2 < x ∧ P x := by
    obtain ⟨i,_,rfl⟩ := mem_image.mp hx
    exact ⟨by unfold f; linarith [Nat.cast_nonneg (α := ℚ) i.val],ht i⟩
  let g : ℚ → ℚ := fun x => 1-x⁻¹
  let a := s.image g
  have gi : Function.Injective g := by intro x y e; unfold g at e; apply inv_inj.mp; linarith
  have ha : a.card = m := (card_image_of_injective _ gi).trans hs
  have pa (y : ℚ) (hy : y ∈ a) : 1/2 < y ∧ y < 1 ∧ P y := by
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
    obtain ⟨h,hp⟩ := ps x hx
    have hx' : 0 < x := by linarith
    have u := (inv_lt_inv₀ hx' (show (0:ℚ)<2 by norm_num)).mpr h
    unfold g
    exact ⟨by norm_num at u; linarith,by linarith [inv_pos.mpr hx'],hr _ (hi _ hx' hp)⟩
  let b := a.image Inv.inv
  have hb : b.card = m := (card_image_of_injective _ inv_injective).trans ha
  have pb (y : ℚ) (hy : y ∈ b) : 1 < y ∧ y < 2 ∧ P y := by
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
    obtain ⟨h,t,hp⟩ := pa x hx
    have hx' : 0 < x := by linarith
    have u := (inv_lt_inv₀ hx' (show (0:ℚ)<1/2 by norm_num)).mpr h
    have v := (inv_lt_inv₀ (show (0:ℚ)<1 by norm_num) hx').mpr t
    exact ⟨by simpa using v,by norm_num at u; exact u,hi _ hx' hp⟩
  let c := insert (2:ℚ) (s ∪ b)
  have hc : c.card = m+m+1 := by
    unfold c
    rw [joinAt _ _ _ (fun x hx => (ps x hx).1) (fun x hx => (pb x hx).2.1),hs,hb]
  have pc (x : ℚ) (hx : x ∈ c) : 1 < x ∧ P x := by
    simp only [c,mem_insert,mem_union] at hx
    rcases hx with rfl|h|h
    · exact ⟨by norm_num,by simpa using hi _ (by norm_num) hh⟩
    · exact ⟨by linarith [(ps x h).1],(ps x h).2⟩
    · exact ⟨(pb x h).1,(pb x h).2.2⟩
  let d := insert (1:ℚ) (c ∪ a)
  have hd : d.card = m+m+1+m+1 := by
    unfold d
    rw [joinAt _ _ _ (fun x hx => (pc x hx).1) (fun x hx => (pa x hx).2.1),hc,ha]
  have pd (x : ℚ) (hx : x ∈ d) : 1/2 < x ∧ P x := by
    simp only [d,mem_insert,mem_union] at hx
    rcases hx with rfl|h|h
    · exact ⟨by norm_num,h1⟩
    · exact ⟨by linarith [(pc x h).1],(pc x h).2⟩
    · exact ⟨(pa x h).1,(pa x h).2.2⟩
  obtain ⟨t,ht',pt⟩ := reflect_set d P hr hh pd
  exact ⟨t,by omega,pt⟩

end
end BrownThree
