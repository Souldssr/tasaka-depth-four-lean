import FourSquareTri

/-! # The closed equation makes the even trace zero on a plane -/
namespace TasakaFour.Column.Square
noncomputable section
open Finset BrownThree Moments Curvature FaceConditions Recovery Series
variable {n b r a i j k l : ℕ} {F G : Tensor} {P : Triple.Form}

theorem mono_pair (f : Slice) (x y : ℚ) (i j : ℕ) :
    f i j * mono (i+1) x * mono (j+1) y =
      f i j / (scale i * scale j) * (x^(2*(i+1))*y^(2*(j+1))) := by
  simp only [mono,scale]
  ring

theorem trace_plane (h : System n F) (b a d : ℕ) (x y : ℚ) :
    tri d (trace (tensor F b) a) x y (x+y) = 0 := by
  by_cases w : d<3
  · exact trace_small h _ _ _ w _ _ _
  obtain ⟨r,rfl⟩ : ∃ r, d=r+3 := ⟨d-3,by omega⟩
  cases a with
  | zero => simp only [tri,pile,trace_zero h,zero_mul,sum_const_zero]
  | succ a =>
    let U : Slice := fun i j => output F i j a b
    let T := trace (tensor F b) (a+1)
    have e (i j : ℕ) : T (i+1) (j+1) 0 = -U i j := trace_axis h _ _ _ _
    have f (i j : ℕ) : T 0 (i+1) (j+1) = -U i j :=
      (trace_cycle _ _ _ _ _).trans (e i j)
    have g (i j : ℕ) : T (j+1) 0 (i+1) = -U i j :=
      (trace_cycle _ _ _ _ _).trans (f i j)
    have t (i : ℕ) : T 0 0 i = 0 := trace_zeros h _ _ _
    have s (i : ℕ) : T i 0 0 = 0 := (trace_cycle _ _ _ _ _).trans (t i)
    have u (i : ℕ) : T 0 i 0 = 0 := (trace_cycle _ _ _ _ _).trans (s i)
    have v (i j k : ℕ) : T (i+1) (j+1) (k+1) =
        two (fun p q => spreadCoeff F p q i j k) a b := trace_inside h _ _ _ _ _
    let z := x+y
    apply Eq.trans (b:= -wheel (r+1) U x y z +
        triPower (fun i j k => two (fun p q => spreadCoeff F p q i j k) a b) r x y z)
    · change tri (r+3) T x y z = _
      rw [tri,pile_cut (fun i j k => T i j k * mono i x * mono j y * mono k z) (by intro i; simp only [t,zero_mul])
        (by intro i; simp only [u,zero_mul])
        (by intro i; simp only [s,zero_mul])]
      simp only [f,g,e,v,mono_zero,mul_one,neg_mul,sum_neg_distrib,
        wheel,FaceConditions.encode,pile,triPower,← mono_succ]
      congr 1
      have k (w z : ℚ) :
          (∑ i ∈ range (r+1+1), U i (r+1-i) * mono (i+1) w * mono (r+1-i+1) z) =
          ∑ i ∈ range (r+1+1), U i (r+1-i) / (scale i * scale (r+1-i)) *
            (w^(2*(i+1))*z^(2*(r+1-i+1))) :=
        sum_congr rfl (fun i _ => mono_pair _ _ _ _ _)
      rw [k,k,← k z x]
      simp only [mul_right_comm (U _ _) (mono _ x) (mono _ z)]
      ring
    rw [tri_two]
    simp only [spread_power,U,z,system_plane h]
    ring

#print axioms TasakaFour.Column.Square.trace_plane
end
end TasakaFour.Column.Square
