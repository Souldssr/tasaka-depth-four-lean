import FourCornerRead
import FourCornerShort
import FourRimRead

/-! # A top face with first two slots symmetric is now detected even in a tie -/
namespace TasakaFour.Column.Recovery
noncomputable section
open Finset LinearMap
variable {n : ℕ} {q : Rows n}
open FaceConditions
variable {s m : ℕ} {F : Triple.Form}
variable {A B C D : ℕ}

def topPair (q : Rows n) (D x : ℕ) : Slice := fun i j => values q x D i j

theorem top_pair_eq (hz : Vanishes (Z n) q) (hb : Box n D (values q)) (x a b : ℕ) :
    two (topPair q D x) a b = -jump a x (fun i j => values q i j D b) := by
  have e := move_all (equation_of_column hz) hb a x D b
  have v : jump a D (fun i j => values q x i j b) = 0 := by
    have z (i j : ℕ) (h : D < i ∨ D < j) : values q x i j b = 0 := by
      by_contra ne
      have := hb x i j b ne
      omega
    apply jump_vanish
    intro i j _
    rw [z _ _ (by omega),z _ _ (by omega)]
  rw [v] at e
  unfold two topPair
  linear_combination e

theorem top_pair_iff (hz : Vanishes (Z n) q) (hb : Box n D (values q)) :
    ThirdEven q D ↔ ∀ x a b, two (topPair q D x) a b = 0 := by
  constructor
  · intro h x a b
    rw [top_pair_eq hz hb,neg_eq_zero]
    exact jump_vanish fun i j _ => h i j b
  intro h i j b
  apply jump_detect (fun s t => values q s t D b) (i+j) _ i j rfl
  intro a x _
  have e := h x a b
  rwa [top_pair_eq hz hb,neg_eq_zero] at e

theorem TiedTop.corner_zero (p : TiedTop q D) (z : cornerRead n q = 0) (x i : ℕ) :
    values q x i D D = 0 ∧ values q x D i D = 0 := by
  have v : values q x D i D = 0 := by
    by_contra ne
    obtain ⟨e,a,b⟩ := p.small x i ne
    rcases le_total x i with h|h
    · exact ne (corner_value z e h b)
    exact ne ((p.reflect x i).trans (corner_value z (by omega) h a))
  rw [p.twice,v,mul_zero]
  exact ⟨rfl,rfl⟩

def combinedRead (n : ℕ) := (rimRead n).prod (cornerRead n)

theorem corner_detect (hz : Vanishes (Z n) q) (p : Peaks q A B C D)
    (a : A≤D) (b : B≤D) (l : 3≤D) (even : ThirdEven q D) :
    combinedRead n q ≠ 0 := by
  intro z
  have hb : Box n D (values q) := by
    intro i j k d ne
    have := p.val i j k d ne
    have := (p.caps hz).2
    exact ⟨(unbounded_box q _ _ _ _ ne).1,by omega,by omega,by omega,by omega⟩
  have t : TiedTop q D := ⟨hz,hb,l,even⟩
  have c := t.corner_zero (congrArg Prod.snd z)
  exact Isolated.detect (A:=A) (B:=B) (C:=C) (D:=D)
    ⟨p,hz,a,b,Or.inr (Or.inr ⟨even,c⟩),l⟩ (congrArg Prod.fst z)

#print axioms TasakaFour.Column.Recovery.top_pair_iff
#print axioms TasakaFour.Column.Recovery.corner_detect


end
end TasakaFour.Column.Recovery
