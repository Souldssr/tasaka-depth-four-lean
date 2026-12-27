import FourBracketFace
import FourBand
import FourThird

/-!
# The largest fourth entry in a bracket starting at the maximum

A cutoff S on the adjacent differences acts on the first three letters
of a left-normed bracket. When m+d>S+1 this reduces the four-letter
equation to two sums in the three free letters. At the last nonzero
level the two middle entries are symmetric. One level earlier a single
term in the second sum remains.
-/
namespace TasakaFour.Column
noncomputable section
open Finset
variable {n m S t : ℕ} {q : Tensor}

theorem comm_limits (he : Equation n q) (hb : Box n m q) (h : Above q S)
    {x i j a : ℕ} (ne : frontComm q x i j a ≠ 0) :
    x+i ≤ S ∧ i+j ≤ S+1 ∧ x+j ≤ S+1 := by
  rw [frontComm_eq] at ne
  exact (compatibleL he hb h a).limits x i j ne

theorem bracket_limits (he : Equation n q) (hb : Box n m q) (h : Above q S)
    {x i j a : ℕ} (ne : bracket q x i j a ≠ 0) :
    x+i ≤ S ∧ i+j ≤ S+1 ∧ x+j ≤ S+1 := by
  by_cases f : frontComm q x i j a = 0
  · rw [bracket,f,zero_sub,neg_ne_zero,backComm_eq] at ne
    exact (compatibleR he hb h a).limits x i j ne
  exact comm_limits he hb h f

def panel (q : Tensor) (m d : ℕ) : Slice := fun i j => bracket q m i j d

theorem panel_jump (he : Equation n q) (hb : Box n m q) (h : Above q S)
    {d : ℕ} (hd : S+1 < m+d) (i a : ℕ) :
    jump a i (panel q m d) =
      ∑ l ∈ range a, bin a l * bracket q m i l (a+d-l) := by
  have f : frontComm q m i d a = 0 := by
    by_contra ne
    exact hd.not_ge (comm_limits he hb h ne).2.2
  have e := bracket_top he hb i d a
  rw [f] at e
  have g : jump a d (fun u v => bracket q m i u v) =
      -(∑ l ∈ range a, bin a l * bracket q m i l (a+d-l)) := by
    rw [jump,← sum_neg_distrib]
    apply sum_congr rfl
    intro l hl
    have := mem_range.mp hl
    have z : bracket q m i (a+d-l) l = 0 := by
      by_contra ne
      have := bracket_limits he hb h ne
      omega
    simp [z]
  rw [g] at e
  unfold panel
  linear_combination e

def LastBracket (q : Tensor) (m t : ℕ) : Prop :=
  (∃ i j, bracket q m i j t ≠ 0) ∧ ∀ d, t < d → ∀ i j, bracket q m i j d = 0

theorem lastBracket_exists (hb : Box n m q) (h : ∃ i j k, bracket q m i j k ≠ 0) :
    ∃ t, LastBracket q m t := by
  classical
  let v := (range (m+1)).filter fun k => ∃ i j, bracket q m i j k ≠ 0
  have mem {i j k : ℕ} (h : bracket q m i j k ≠ 0) : k ∈ v :=
    mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le (bracket_bound hb _ _ _ _ h).2.2.2.2),
      i,j,h⟩
  obtain ⟨i,j,k,hk⟩ := h
  have hn : v.Nonempty := ⟨k,mem hk⟩
  refine ⟨v.max' hn,(mem_filter.mp (max'_mem v hn)).2,?_⟩
  exact fun d hd _ _ => not_not.mp fun ne => hd.not_ge (le_max' _ d (mem ne))

namespace LastBracket
variable (p : LastBracket q m t)
include p

theorem symmetric (he : Equation n q) (hb : Box n m q) (h : Above q S)
    (ht : S+1 < m+t) (i j : ℕ) : bracket q m i j t = bracket q m j i t := by
  refine jump_detect (panel q m t) (i+j) ?_ i j rfl
  intro a b _
  rw [panel_jump he hb h ht]
  apply sum_eq_zero
  intro l hl
  have := mem_range.mp hl
  rw [p.2 _ (by omega),mul_zero]

theorem lt_of_far (he : Equation n q) (hb : Box n m q) (h : Above q S)
    (ht : S+1 < m+t) : t < m := by
  obtain ⟨i,j,ne⟩ := p.1
  have := (bracket_bound hb _ _ _ _ ne).2.2.2.2
  by_contra bad
  have eq : t=m := by omega
  subst t
  have z (i j : ℕ) : bracket q m i m j = 0 := by
    by_contra e
    exact ht.not_ge (bracket_limits he hb h e).2.2
  have e := bracket_cross q m i j m
  rw [z,z,← p.symmetric he hb h ht i j] at e
  exact ne (by linarith)

theorem preceding (he : Equation n q) (hb : Box n m q) (h : Above q S)
    (ht : S+2 < m+t) (ht₀ : 0 < t) (i j : ℕ) :
    jump (j+1) i (panel q m (t-1)) = bin (j+1) j * bracket q m i j t := by
  rw [panel_jump he hb h (by omega),sum_range_succ]
  have z : (∑ l ∈ range j, bin (j+1) l * bracket q m i l (j+1+(t-1)-l)) = 0 := by
    apply sum_eq_zero
    intro l hl
    have := mem_range.mp hl
    rw [p.2 _ (by omega),mul_zero]
  rw [z,zero_add,show j+1+(t-1)-j=t by omega]

end LastBracket
#print axioms TasakaFour.Column.panel_jump
#print axioms TasakaFour.Column.LastBracket.symmetric
#print axioms TasakaFour.Column.LastBracket.lt_of_far
#print axioms TasakaFour.Column.LastBracket.preceding
end
end TasakaFour.Column
