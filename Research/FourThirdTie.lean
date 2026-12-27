import FourThirdFailure

/-! # At a tie in the final two positions the top two rows disappear -/
namespace TasakaFour.Column.Curvature
noncomputable section
open Finset LinearMap
variable {n : ℕ} {q : Rows n} {f : Tensor}
open BrownThree Module
variable {s t : ℕ}
open FaceConditions Recovery
variable {P W : Triple.Form} {l : ℕ}
variable {A B C D k m r : ℕ}

namespace ThirdWitness
variable (w : ThirdWitness q) (p : Peaks q A B C D)
include w p

theorem last_prefix (a : A < D) (b : B < D) (i j k : ℕ) :
    values q i j k D = values q j i k D := by
  have z (x y u v : ℕ) (h : x=D ∨ y=D) : values q x y u v = 0 := by
    by_contra ne
    have := p.val _ _ _ _ ne
    omega
  have t := (pair_iff _).mp w.sym i j k D
  rw [cross,both,both,z k D i j (by omega),z D k i j (by omega),
    z k D j i (by omega),z D k j i (by omega)] at t
  have u := third_symm w.eqn p b i j k
  unfold Recovery.third at u
  linear_combination t + u

theorem last_row (a : A < D) (b : B < D) (k x t : ℕ) :
    lowerSum (level (mid (values q) D) k) t x = Recovery.third q D k x t := by
  have z : jump t k (fun i j => values q i j x D) = 0 :=
    jump_vanish fun i j _ => w.last_prefix p a b i j x
  rw [third_move w.eqn p,z,neg_jump,neg_zero,zero_sub,neg_neg]
  rfl

theorem last_tri (a : A < D) (b : B < D) : TriJac (n-D) (mid (values q) D) := by
  constructor
  · intro i j k ne
    by_contra bad
    exact ne (by rw [mid,between,off_weight _ _ _ _ _ (by omega),
      off_weight _ _ _ _ _ (by omega),sub_zero])
  · intro i j k
    unfold mid between
    ring
  · intro i j k
    unfold mid between
    linear_combination w.last_prefix p a b k i j - w.last_prefix p a b k j i -
      w.last_prefix p a b j i k
  intro t x y _
  have eq : lowerSum (level (mid (values q) D) y) t x =
      lowerSum (level (mid (values q) D) x) t y := by
    rw [w.last_row p a b,w.last_row p a b,third_symm w.eqn p b]
  simpa only [lowerSum,level,mul_sub,sum_sub_distrib] using sub_eq_zero.mpr eq

theorem last_short (a : A < D) (b : B < D) (hd : 3 ≤ D)
    (i j k : ℕ) (h : D ≤ k+2) : mid (values q) D i j k = 0 := by
  have box : Box n D (values q) := by
    apply boxed
    intro v hv
    have := p.top v hv
    have := p.caps w.eqn
    omega
  have r := top_two (equation_of_column w.eqn) box (end_zero w.eqn) hd
  apply sub_eq_zero.mpr
  refine jump_detect (fun x y => values q k x y D) (i+j) ?_ i j rfl
  intro x y _
  rw [neg_jump]
  change -lowerSum (level (mid (values q) D) k) x y = 0
  rw [w.last_row p a b,third_symm w.eqn p b,Recovery.third,r.mid y k D x (by omega),neg_eq_zero]
  by_contra ne
  have := p.val _ _ _ _ ne
  omega

theorem no_tie (a : A < D) (b : B < D) (hd : 3 ≤ D) : C < D := by
  have h := w.last_tri p a b
  have all (i j k : ℕ) : mid (values q) D i j k = 0 := by
    by_contra ne
    obtain ⟨m,c,l⟩ := h.peak ⟨i,j,k,ne⟩
    obtain ⟨x,y,t,v,g,nz⟩ := h.top_quarter c l
    have sm : m+3 ≤ D := by
      by_contra bad
      exact nz (w.last_short p a b hd _ _ _ (by omega))
    have z := w.third m D (x+y) (by omega) (by omega) sm (by omega)
    exact nz (stamp_zero (f:=level (mid (values q) D) m)
      (fun _ _ => h.skew _ _ _) (h.scale c) z x y rfl)
  have c := (p.caps w.eqn).2
  by_contra bad
  obtain ⟨v,nv,vc⟩ := p.third
  rw [← values_at q v,show v.c=D by omega] at nv
  apply nv
  change Recovery.third q D v.a v.b v.d = 0
  rw [← w.last_row p a b]
  simp only [lowerSum,level,all,mul_zero,sum_const_zero]

end ThirdWitness

#print axioms TasakaFour.Column.Curvature.ThirdWitness.last_short
#print axioms TasakaFour.Column.Curvature.ThirdWitness.no_tie
end
end TasakaFour.Column.Curvature
