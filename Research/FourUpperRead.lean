import FourThirdQuarter

/-! # An asymmetric upper bound for the final index -/
namespace TasakaFour.Column.Curvature
noncomputable section
open Finset LinearMap
variable {n : ℕ} {q : Rows n} {f : Tensor}
open BrownThree Module
variable {s t : ℕ}
open FaceConditions Recovery
variable {P W : Triple.Form} {l : ℕ}
variable {A B C D k m r : ℕ}

def UpperRead (q : Rows n) : Prop :=
  ∀ k d r : ℕ, k+d+r=n → 1≤r → k+3≤d → 9*r≤4*k+9 →
    values q 0 (r-1) k (d+1) = 0 ∧ (stamp r (before q (d-1) (k+1))).2 = 0

theorem HighThird.excluded_of_link (h : HighThird q C) (bs : HighThird.LowSecond q C)
    (u : HighThird.Link q C) (v : UpperRead q) :
    ∀ i j k, values q i j k (C+1) = 0 := by
  by_contra! live
  obtain ⟨x,y,k,z,ka,le⟩ := h.highest u bs live
  have t := ((unbounded_box q) _ _ _ _ z).1
  obtain ⟨e,g⟩ := v k C (x+y+1) (by omega) (by omega) (by omega) le
  rw [Nat.add_sub_cancel,h.bound.symm h.sym _ 0 _ _ (by omega)] at e
  have p := h.transfer u bs k 0 (x+y)
  rw [lowerSum,sum_range_one,e,mul_zero,mul_zero,show 0+1+(x+y)-0=x+y+1 by omega] at p
  have w : before q (C-1) (k+1) 0 (x+y+1) = 0 :=
    (mul_eq_zero.mp p).resolve_left (adjacent_ne 0)
  have sz : stamp (x+y+1) (before q (C-1) (k+1)) = 0 := by
    apply Prod.ext _ g
    change before q (C-1) (k+1) (x+y+1) 0 = 0
    rw [before_skew,w,neg_zero]
  obtain ⟨i,j,ij,nz⟩ := h.active u bs z
  exact nz (stamp_zero (before_skew _ _ _) (h.before_scaled bs _) sz i j ij)

theorem HighThird.excluded (h : HighThird q C) (bs : HighThird.LowSecond q C)
    (u : ThirdRead q) (v : UpperRead q) :
    ∀ i j k, values q i j k (C+1) = 0 :=
  h.excluded_of_link bs (h.link u) v

def EdgeRead (q : Rows n) : Prop := ∀ k, k+(k+3)=n → values q 0 0 k (k+3) = 0

theorem EdgeRead.clear (e : EdgeRead q) (m : ℕ) (hm : 2≤m) :
    values q 0 0 (m-2) (m+1) = 0 := by
  by_cases t : 0+0+(m-2)+(m+1)=n
  · have z := e (m-2) (by omega)
    rwa [show m-2+3=m+1 by omega] at z
  exact off_weight _ _ _ _ _ t

theorem sharp_third (hz : Vanishes (Z n) q) (sym : PairZero (values q)) (p : Peaks q A B C D)
    (u : ThirdRead q) (v : UpperRead q) (e : EdgeRead q) (hd : 4 ≤ D) :
    D ≤ A+1 ∨ D ≤ B+2 := by
  by_contra! bad
  have := p.caps hz
  have l (m : ℕ) (c : C ≤ m) (d : D ≤ m+1) : HighThird q m ∧ HighThird.LowSecond q m := by
    refine ⟨⟨hz,sym,?_,by omega,e.clear m (by omega)⟩,?_⟩
    · intro i j k t ne
      have := p.val _ _ _ _ ne
      omega
    intro i k t
    by_contra ne
    have := p.val _ _ _ _ ne
    omega
  by_cases eq : C=D
  · obtain ⟨h,bs⟩ := l D (by omega) (by omega)
    obtain ⟨w,z,wc⟩ := p.third
    rw [← values_at q w,wc,eq] at z
    obtain ⟨t,st⟩ := Nat.exists_eq_succ_of_ne_zero
      (show w.d ≠ 0 by intro r; rw [r,end_zero hz] at z; contradiction)
    rw [st,h.link u,h.excluded bs u v,mul_zero] at z
    contradiction
  obtain ⟨h,bs⟩ := l (D-1) (by omega) (by omega)
  obtain ⟨w,z,wd⟩ := p.last
  rw [← values_at q w,show w.d=D-1+1 by omega,h.excluded bs u v] at z
  contradiction

theorem third_near (hz : Vanishes (Z n) q) (sym : PairZero (values q)) (p : Peaks q A B C D)
    (u : ThirdRead q) (v : UpperRead q) (e : EdgeRead q) : D ≤ A+3 := by
  by_cases t : D < 4
  · omega
  have := sharp_third hz sym p u v e (by omega)
  have := p.caps hz
  omega

#print axioms TasakaFour.Column.Curvature.sharp_third
#print axioms TasakaFour.Column.Curvature.HighThird.excluded
#print axioms TasakaFour.Column.Curvature.third_near
end
end TasakaFour.Column.Curvature
