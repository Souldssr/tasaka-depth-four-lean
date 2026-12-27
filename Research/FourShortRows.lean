import FourHeadThreeEighths

/-! # Detecting a split form by shortened rows in a box -/
namespace TasakaFour.Column.Curvature
noncomputable section
open Finset
variable {n : ℕ} {q : Rows n} {f : Tensor}
open BrownThree Module
variable {s t : ℕ}
open FaceConditions Recovery
variable {P W : Triple.Form} {l : ℕ}
variable {F G : Tensor}
variable {C D d r a k : ℕ} {g : Slice}
variable {m : ℕ}

theorem short_detect (sk : ∀ i j, g i j = -g j i)
    (low : ∀ i j, i+j=r → j < l → g i j = 0 ∧ lowerSum g i j = 0)
    (test : ∀ i j, i+j=r → 2*l ≤ i → i < j → g i j = 0)
    (a b : ℕ) (t : a+b=r) : g a b = 0 := by
  by_cases h : l=0
  · rcases lt_trichotomy a b with u|rfl|u
    · exact test _ _ t (by omega) u
    · exact neg_eq_self.mp (sk a a).symm
    rw [sk,test b a (by omega) (by omega) u,neg_zero]
  by_contra w
  have v : l ≤ b := le_of_not_gt fun z => w (low _ _ t z).1
  have bnd : Band (halves g) r l (l-1) := by
    intro i j e lt nz
    have ne : g i j ≠ 0 := fun z => nz (sub_eq_zero.mp ((halves_eq sk i j).trans z))
    constructor
    · by_contra! z
      exact ne (by rw [sk,(low j i (by omega) z).1,neg_zero])
    by_contra! z
    exact ne (test i j e (by omega) lt)
  have eq : ∀ i j, i+j=r → halves g i j = halves g j i := by
    apply bnd.initial
    intro k hk
    obtain ⟨e,z⟩ := low (r-k) k (by omega) (by omega)
    have j := jump_flip (r-k) k (halves g)
    have f : g k (r-k) = 0 := by rw [sk,e,neg_zero]
    rw [halves_jump sk,z,show r-k+k=r by omega] at j
    simpa only [halves,e,f,zero_div,zero_add,neg_zero] using j
  exact w ((halves_eq sk a b).symm.trans (sub_eq_zero.mpr (eq a b t)))

def headStart (s m d : ℕ) := 2*max d (s-m-d)

def ShortRows (s m : ℕ) (P : Triple.Form) : Prop :=
  ∀ d i j, i+j+(d+1)=s → headStart s m d ≤ i → i < j → P i j (d+1) = 0

theorem Split.short_zero (p : Split P) (wt : ∀ i j k, P i j k ≠ 0 → i+j+k=s)
    (box : ∀ i j k, P i j k ≠ 0 → i < m ∧ j < m ∧ k < m)
    (test : ShortRows s m P) : ∀ i j k, P i j k = 0 := by
  by_contra! live
  obtain ⟨d,a,b,v,t,z,_⟩ := p.size (C:=m) (D:=m) wt
    (fun i j k bad => by by_contra g; have := box _ _ _ g; omega)
    (fun i j k bad => by by_contra g; have := box _ _ _ g; omega) le_rfl live
  apply v
  refine short_detect (g:=level P (d+1)) (l:=max d (s-m-d)) (fun i j => p.skew i j _)
    ?_ (fun i j e h lt => test d _ _ (by omega) h lt) a b rfl
  intro i j e h
  rcases lt_or_ge j d with u|u
  · exact p.first_low z i j u
  have x : P i j (d+1) = 0 := by by_contra g; have := box _ _ _ g; omega
  have y : P d (j+1) i = 0 := by by_contra g; have := box _ _ _ g; omega
  exact ⟨x, by rw [p.first_edge z,y,mul_zero]⟩

#print axioms TasakaFour.Column.Curvature.Split.short_zero
end
end TasakaFour.Column.Curvature
