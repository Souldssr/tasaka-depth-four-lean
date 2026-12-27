import FourMiddleEnds

/-! # The missing row in the two highest slices -/
namespace TasakaFour.Column.Curvature
noncomputable section
open Finset LinearMap
variable {n : ℕ} {q : Rows n} {f : Tensor}
open BrownThree Module
variable {s t : ℕ}
open FaceConditions Recovery
variable {P W : Triple.Form} {l : ℕ}
variable {A B C D k m r : ℕ}

namespace HighThird
variable (h : HighThird q C)
include h

theorem upper_aux (x y k : ℕ) (big : C ≤ k+2) (thick : C ≤ k+y+1) :
    values q x y k (C+1) = 0 := by
  by_contra ne
  have xy := (unbounded_box q _ _ _ _ ne).1
  have := h.pos
  let s := k+(C+1)
  have band : Band (values q x y) s k 1 := by
    intro i j sm lt nz
    by_cases z : values q x y i j = 0
    · have v : values q x y j i ≠ 0 := fun t => nz (z.trans t.symm)
      have := h.caps _ _ _ _ v
      unfold s at sm
      omega
    have := h.caps _ _ _ _ z
    unfold s at sm
    omega
  have a : values q x y k (C+1) = values q x y (C+1) k := by
    refine band.initial ?_ k (C+1) rfl
    intro t ht
    have lt : 2*C-2 ≤ s-t := by unfold s; omega
    have e := (equation_of_column h.eqn) (s-t) x y t (by unfold s; omega)
    have u : pair (s-t) (s-t+x) (fun i j => values q i j y t) = 0 := by
      apply pair_sym
      intro i j sm
      exact h.first_exchange _ _ _ _ (by omega)
    have v : pair (s-t) (s-t+y) (fun i j => values q x i j t) = 0 := by
      apply pair_sym
      intro i j sm
      unfold s at sm
      rw [h.near_middle _ _ _ _ (by omega),h.near_middle _ _ _ _ (by omega)]
    rw [h.out _ _ _ _ (by omega),u,v,show s-t+t=s by unfold s; omega,
      zero_add,zero_add,zero_add] at e
    exact e
  exact ne (a.trans (h.out _ _ _ _ (by omega)))

theorem upper_short (x y k : ℕ) (big : C ≤ k+2) :
    values q x y k (C+1) = 0 := by
  by_cases b : C ≤ k+y+1
  · exact h.upper_aux _ _ _ big b
  by_cases a : C ≤ k+x+1
  · rw [h.bound.symm h.sym _ _ _ _ (by omega),h.upper_aux _ _ _ big a]
  rw [show x=0 by omega,show y=0 by omega,show k=C-2 by omega,h.edge]

theorem swap_end (x y i j : ℕ) (big : 2*C ≤ i+j+1) :
    values q x y i j = values q x y j i := by
  have b : Band (values q x y) (i+j) (C-1) 0 := by
    intro u v uv lt nz
    have vv : v ≤ C := by
      by_contra bad
      have z : values q x y u v = 0 := by
        by_cases a : v=C+1
        · rw [a,h.upper_short _ _ _ (by omega)]
        exact h.out _ _ _ _ (by omega)
      exact nz (z.trans (h.out x y v u (by omega)).symm)
    omega
  refine b.initial ?_ i j rfl
  intro t ht
  rw [show t=0 by omega,Nat.sub_zero]
  exact last_initial (equation_of_column h.eqn) (unbounded_box q) _ _ _

theorem side_short (k x t : ℕ) (big : C ≤ k+2) : values q k x C t = 0 := by
  by_cases e : t=0
  · rw [e,end_zero h.eqn]
  rw [h.side]
  exact h.short_middle _ _ _ big fun i j sm => h.swap_end _ _ _ _ (by omega)

theorem middle_short (i j k : ℕ) (big : C ≤ k+2) :
    mid (values q) C i j k = 0 := by
  apply sub_eq_zero.mpr
  refine jump_detect (fun x y => values q k x y C) (i+j) ?_ i j rfl
  intro a x _
  cases a with
  | zero => simp [jump]
  | succ a =>
    rw [neg_jump]
    change -lowerSum (level (mid (values q) C) k) (a+1) x = 0
    rw [h.row,h.side_short _ _ _ big,h.bound.symm h.sym _ k x a (by omega),
      h.upper x k a,h.upper_short _ _ _ big,mul_zero,sub_zero,neg_zero]


def LowSecond (q : Rows n) (C : ℕ) : Prop := ∀ x y z, values q x (C-1) y z = 0
variable (bs : LowSecond q C)
include bs

theorem before_row (t i j : ℕ) :
    lowerSum (before q (C-1) t) (i+1) j = -bin (i+1) i * values q j i C t := by
  have := h.pos
  have u := move_all (equation_of_column h.eqn) (unbounded_box q) (i+1) j (C-1) t
  have z : jump (i+1) t (values q j (C-1)) = 0 :=
    jump_vanish fun a b _ => (bs j a b).trans (bs j b a).symm
  have v := jump_edge (fun a b => values q j a b t) (C-1) i
    (fun a b hb => (h.out j a b t (by omega)).trans (h.out j b a t (by omega)).symm)
  rw [show C-1+1=C by omega,h.out j C _ _ (by omega)] at v
  rw [bs j _ _,z,v,neg_jump (i+1) j] at u
  change lowerSum (fun a b => values q a b (C-1) t - values q b a (C-1) t) (i+1) j = _
  linear_combination -u

theorem before_scaled (t i j : ℕ) :
    bin (i+1) i * lowerSum (before q (C-1) t) (j+1) i =
      bin (j+1) j * lowerSum (before q (C-1) t) (i+1) j := by
  rw [h.before_row bs,h.before_row bs,h.side i j]
  ring


end HighThird

#print axioms TasakaFour.Column.Curvature.HighThird.side_short
#print axioms TasakaFour.Column.Curvature.HighThird.upper_short
#print axioms TasakaFour.Column.Curvature.HighThird.middle_short
end
end TasakaFour.Column.Curvature
