import FourJetRead

/-! # The axes cancel from the trace -/
namespace TasakaFour.Column.Jet
noncomputable section
open Finset Curvature FaceConditions
variable {s n m r : ℕ} {f g : Slice} {a b c d : ℚ}
open Series

theorem read_odd (e : Even f) (k : ℕ) (x y : ℚ) :
    read f (2*k+1) x y = 0 := by
  rw [read,ray_formula]
  apply div_eq_zero_iff.mpr
  left
  apply sum_eq_zero
  intro i hi
  have := mem_range.mp hi
  rw [e _ _ (by omega),mul_zero]

theorem orbit_zero (e : Even f) (a : ∀ i j, f i j = -f j i)
    (h : ∀ i j, wedge (positive f) i j = 0) : orbit f = 0 := by
  apply read_zero
  intro n x y
  rw [read_orbit]
  by_cases odd : n%2=1
  · rw [show n=2*(n/2)+1 by omega,read_odd e,read_odd e,read_odd e,add_zero,sub_zero]
  by_cases z : n = 0
  · have o := neg_eq_self.mp (a 0 0).symm
    simp [z,read,ray,o]
  by_cases t : n = 2
  · have v (x y : ℚ) : read f 2 x y = f 0 2 * (y^2 - x^2) / 2 := by
      norm_num [read,ray,dir,a 2 0,e 1 1 (by omega),Nat.factorial]
      ring
    rw [t,v,v,v]
    ring
  obtain ⟨r,hr⟩ : ∃ r, n=2*r+4 := ⟨n/2-2,by omega⟩
  have g (i j : ℕ) : positive f i j = -positive f j i := a _ _
  have m := (wedge_lift g r).zero (fun i j _ => h i j) x y
  rw [wheel,encode_swap g r x (x+y)] at m
  rw [hr,read_even e,read_even e,read_even e,add_comm y x,a (2*r+4) 0]
  linear_combination m

theorem pure_of_even (even : ∀ n, Even (evenDiff f n))
    (w : ∀ n i j, wedge (positive (anti (evenDiff f n))) i j = 0) : Pure f := by
  intro n
  apply orbit_zero _ _ (w n)
  · intro i j t
    simp only [anti,Pi.sub_apply,flip,even _ _ _ t,even _ _ _ t.symm,sub_zero]
  intro i j
  simp only [anti,Pi.sub_apply,flip]
  ring

#print axioms TasakaFour.Column.Jet.orbit_zero
#print axioms TasakaFour.Column.Jet.pure_of_even
end
end TasakaFour.Column.Jet
