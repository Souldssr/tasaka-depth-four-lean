import FourFaceNext

/-!
# A peak-independent equation for the largest active slice

The first row below the cutoff, antisymmetrized, cancels the preceding
symmetric slice exactly. The remaining pair of arrays lives on sums s
and s-1 respectively. No upper-face symmetry other than the three
hypotheses in FaceConditions is used here.
-/
namespace TasakaFour.Column.FaceConditions
noncomputable section
open Finset
variable {n A m l r : ℕ} {q : Tensor}

def panel (q : Tensor) (A m : ℕ) : Slice := fun i j => skew q A i j (m+1)

structure TopSystem (s : ℕ) (w f : Slice) : Prop where
  ws : ∀ i j, w i j ≠ 0 → i+j=s
  fs : ∀ i j, f i j ≠ 0 → i+j+1=s
  skew : ∀ i j, f i j = -f j i
  ker : ∀ i j, two w i j = 0
  sym : ∀ i j, bin (i+1) i * lowerSum f (j+1) i = bin (j+1) j * lowerSum f (i+1) j
  eq : ∀ i j, 6 * (w i (j+1) / bin (j+1) j - w j (i+1) / bin (i+1) i) =
    6 * f i j + lowerSum f i j - lowerSum f j i

variable (p : FaceConditions n A q)
include p

theorem panel_eq (i j m : ℕ) :
    lowerSum (panel q A m) i j = part q A j i (m+1) := p.part_lowerSum _ _ _

theorem panel_mixed (h : High q A (m+1)) (i j : ℕ) :
    6 * (rest q A (m+1) i (j+1) / bin (j+1) j - rest q A (m+1) j (i+1) / bin (i+1) i) =
    6 * panel q A (m+1) i j + lowerSum (panel q A (m+1)) i j - lowerSum (panel q A (m+1)) j i := by
  rw [p.second_step h,p.second_step h,p.panel_eq,p.panel_eq,p.part_sym j i (m+2),
    p.part_sym i j (m+2),p.part_shift j (m+1) i,p.part_shift i (m+1) j,
    p.part_sym m (j+1) (i+1),panel,skew]
  ring

theorem top_system (h : High q A m) (hm : 1 ≤ m) (s : ℕ) (e : A+1+m+s=n) :
    TopSystem s (rest q A m) (panel q A m) := by
  refine ⟨?_,?_,fun i j => skew_pair _ _ _,p.rest_kernel _,?_,?_⟩
  · intro i j ne
    by_contra bad
    have z : q m i j (A+1) = 0 := by
      by_contra t
      have := (p.box _ _ _ _ t).1
      omega
    have w : q m (A+1) i j = 0 := by
      by_contra t
      have := (p.box _ _ _ _ t).1
      omega
    exact ne (by rw [rest,part,z,w,sub_zero])
  · intro i j ne
    by_contra bad
    have z (a b : ℕ) (eq : a+b=i+j) : q a b (m+1) (A+1) = 0 := by
      by_contra t
      have := (p.box _ _ _ _ t).1
      omega
    exact ne (by rw [panel,skew,z i j rfl,z j i (by omega),sub_zero])
  · intro i j
    rw [p.panel_eq,p.panel_eq]
    exact p.scale_swap i j (m+1)
  · obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
    exact p.panel_mixed h

theorem part_pos (a i j : ℕ) (h : part q A a i j ≠ 0) :
    0 < i ∧ 0 < j := by
  have z (a j : ℕ) : part q A a 0 j = 0 := by simp [p.part_moment]
  exact ⟨Nat.pos_of_ne_zero (fun e => h (by rw [e,z])),
    Nat.pos_of_ne_zero (fun e => h (by rw [e,p.part_sym,z]))⟩

theorem active_panel (ne : ∃ i j, part q A m i j ≠ 0) :
    ∃ i j, panel q A m i j ≠ 0 := by
  obtain ⟨i,j,ne⟩ := ne
  obtain ⟨hi,hj⟩ := p.part_pos _ _ _ ne
  obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi.ne'
  by_contra! z
  have e := p.panel_eq j i m
  rw [p.part_sym i j,p.part_shift i m j] at e
  have l : lowerSum (panel q A m) j i = 0 := by simp [lowerSum,z]
  exact (mul_ne_zero (adjacent_ne _) (div_ne_zero ne (adjacent_ne _))) (e.symm.trans l)

theorem panel_endpoint (m i : ℕ) :
    panel q A m 0 (i+1) = part q A i 1 (m+1) / bin 1 0 := by
  have e := p.panel_eq 1 i m
  simp only [lowerSum,sum_range_one,Nat.sub_zero,add_comm 1 i] at e
  rw [← e,mul_div_cancel_left₀ _ (adjacent_ne 0)]

#print axioms TasakaFour.Column.FaceConditions.top_system
#print axioms TasakaFour.Column.FaceConditions.active_panel

end
end TasakaFour.Column.FaceConditions
