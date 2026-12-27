import FourCornerRank

/-! # The last row failing the binary equation and the first transposition -/
namespace TasakaFour.Column.Recovery
noncomputable section
open Finset LinearMap
variable {n : ℕ} {q : Rows n}
open FaceConditions
variable {s m : ℕ} {F : Triple.Form}
variable {A B C D : ℕ}

theorem jump_edge (f : Slice) (t a : ℕ)
    (h : ∀ i j, t+1 < j → f i j = f j i) :
    jump (a+1) t f = bin (a+1) a * (f (t+1) a - f a (t+1)) := by
  rw [jump,sum_range_succ]
  have z : (∑ i ∈ range a, bin (a+1) i * (f (a+1+t-i) i - f i (a+1+t-i))) = 0 := by
    apply sum_eq_zero
    intro i hi
    have := mem_range.mp hi
    rw [h i _ (by omega),sub_self,mul_zero]
  rw [z,zero_add,show a+1+t-a=t+1 by omega]

theorem jump_cap (f : Slice) (m : ℕ) :
    (∀ a x, m ≤ x → jump a x f = 0) ↔ (∀ i j, m < j → f i j = f j i) := by
  constructor
  · intro h i
    induction i using Nat.strong_induction_on with
    | h i ih =>
      intro j hj
      have e := h (i+1) (j-1) (by omega)
      rw [jump,sum_range_succ] at e
      have z : (∑ u ∈ range i, bin (i+1) u *
          (f (i+1+(j-1)-u) u - f u (i+1+(j-1)-u))) = 0 := by
        apply sum_eq_zero
        intro u hu
        have := mem_range.mp hu
        rw [ih u this _ (by omega),sub_self,mul_zero]
      rw [z,zero_add,show i+1+(j-1)-i=j by omega] at e
      exact (sub_eq_zero.mp ((mul_eq_zero.mp e).resolve_left (adjacent_ne i))).symm
  intro h a x hx
  exact jump_vanish fun i j hi => (h j i (by omega)).symm

def sideDiff (q : Rows n) (D : ℕ) : Triple.Form := fun i j b =>
  third q D i j b - third q D j i b

def pureAbove (q : Rows n) (D m : ℕ) : Prop :=
  ∀ x a b, m ≤ x → two (topPair q D x) a b = 0

section
variable (hz : Vanishes (Z n) q) (hb : Box n D (values q))
include hz hb

theorem pure_iff (m : ℕ) :
    pureAbove q D m ↔ capped m (sideDiff q D) := by
  constructor
  · intro h i j b hj
    apply sub_eq_zero.mpr
    have u : ∀ a x, m ≤ x → jump a x (fun x y => values q x y D b) = 0 := by
      intro a x hx
      have t := h x a b hx
      rwa [top_pair_eq hz hb,neg_eq_zero] at t
    have v := (jump_cap _ m).mp u
    rcases hj with g|g
    · exact (v j i g).symm
    exact v i j g
  intro h x a b hx
  rw [top_pair_eq hz hb,neg_eq_zero]
  exact (jump_cap (fun i j => values q i j D b) m).mpr
    (fun i j hj => sub_eq_zero.mp (h i j b (Or.inr hj))) a x hx

theorem side_at (h : capped (m+1) (sideDiff q D)) (a b : ℕ) :
    two (topPair q D m) (a+1) b = bin (a+1) a * sideDiff q D a (m+1) b := by
  rw [top_pair_eq hz hb,jump_edge (fun i j => values q i j D b) m a
    (fun i j hj => sub_eq_zero.mp (h i j b (Or.inr hj)))]
  unfold sideDiff third
  ring

theorem upper_rows (hd : 3≤D) (hf : ∀ i j k, values q D i j k = 0)
    (x i j : ℕ) (h : D ≤ x+2) : values q x D i j = 0 := by
  have t := top_two (equation_of_column hz) hb (end_zero hz) hd
  rw [t.left _ _ _ _ (by omega),hf]

theorem side_cap (hd : 3≤D) (hf : ∀ i j k, values q D i j k = 0) :
    capped (D-2) (sideDiff q D) := by
  apply (pure_iff hz hb _).mp
  intro x a b hx
  have z : topPair q D x = fun _ _ => 0 :=
    funext fun i => funext fun j => upper_rows hz hb hd hf _ _ _ (by omega)
  rw [z]
  simp [two,jump]

theorem corner_sym (hd : 3≤D) (hf : ∀ i j k, values q D i j k = 0) (i j : ℕ) :
    values q i D D j = 0 ∧ values q i j D D = values q j i D D ∧
    values q i j D D = 2 * values q i D j D ∧ values q i D j D = values q j D i D := by
  have z (x y : ℕ) : values q x D D y = 0 := by
    have w := side_cap hz hb hd hf x D y (by omega)
    rwa [sideDiff,third,third,hf,sub_zero] at w
  have c (x y : ℕ) : values q x y D D = 2*values q x D y D := by
    have e := corner_balance (equation_of_column hz) hb (end_zero hz) hd x y
    rwa [z,add_zero] at e
  have t (x y : ℕ) : two (topPair q D x) y D = 0 := by
    have v : jump y D (topPair q D x) = 0 := by
      have g (a b : ℕ) (h : D < a ∨ D < b) : topPair q D x a b = 0 := by
        by_contra ne
        have := hb x D a b ne
        omega
      exact jump_vanish fun a b _ => (g _ _ (by omega)).trans (g _ _ (by omega)).symm
    rw [two,v,add_zero]
    exact z _ _
  have h : values q i j D D = values q j i D D := by
    apply jump_detect (fun x y => values q x y D D) (i+j) _ i j rfl
    intro a x _
    have w := t x a
    rwa [top_pair_eq hz hb,neg_eq_zero] at w
  refine ⟨z i j,h,c i j,?_⟩
  rw [c,c] at h
  linarith

end

#print axioms TasakaFour.Column.Recovery.pure_iff
#print axioms TasakaFour.Column.Recovery.side_at
#print axioms TasakaFour.Column.Recovery.side_cap
#print axioms TasakaFour.Column.Recovery.corner_sym


end
end TasakaFour.Column.Recovery
