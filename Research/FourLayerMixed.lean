import FourLayerBridge

/-! A nonzero solution must have a genuinely mixed reading. No axial
reading with j=0 is required by this criterion. -/
namespace TasakaFour.EvenRows.Graph.EdgeOrder
noncomputable section
open Finset BrownThree Polynomial
variable {f g : Tri}

namespace Probe
namespace Elimination
open Drift
variable {q r m j : ℕ}

namespace Layer
variable {k n a b i : ℕ}

def MixedSite (k i j : ℕ) : Prop :=
  0 < j ∧ i+3*j ≤ k ∧ 3*(i+j) ≤ 2*k+7 ∧ i ≤ 3*j+7

def MixedTest (k : ℕ) (g : Tri) : Prop :=
  ∀ i j, MixedSite k i j → Mixed k g i j = 0

theorem mixed_detect (p : Grade k g) (h : Residue g) (l : 9 ≤ k)
    (v : MixedTest k g) : g = 0 := by
  by_contra z
  obtain ⟨m,d,u,i,j,e,b,c⟩ := earliest p h z
  have high : 4 ≤ m := by
    have a : Start k g := fun i j w r => v i j ⟨w,by omega,by omega,by omega⟩
    by_contra! q
    exact c (four_zero p h (by omega) a i j (by omega) b)
  have w (r : ℕ) (a : r ≤ m) (s : r < m) (t : 4*r ≤ 3*m+7) :
      entry g r (m-r) = 0 := by
    rcases le_or_gt (r+3*(m-r)) k with u'|u'
    · rw [← mixed_entry u (by omega) (by omega) u']
      exact v _ _ ⟨by omega,u',by omega,by omega⟩
    exact unavailable (filtered p u) (by omega) u'
  have y (r : ℕ) (a : r ≤ m) (t : 4*r ≤ 3*m+7) : entry g r (m-r) = 0 := by
    rcases a.eq_or_lt with rfl|q
    · apply pivot p h (by omega) u (by omega) (by omega)
      intro x o ne _
      exact w x o (by omega) (by omega)
    exact w r a q t
  have t := t_bound p h (by omega) u y i (by omega)
  rw [show m-i=j by omega] at t
  exact c t

theorem mixed_witness (p : Grade k g) (h : Residue g) (l : 9 ≤ k) (z : g ≠ 0) :
    ∃ i j, MixedSite k i j ∧ Mixed k g i j ≠ 0 := by
  by_contra! w
  exact z (mixed_detect p h l w)

def InTU (k : ℕ) (g : Tri) : Prop :=
  ∃ a : ℕ → ℂ, ∀ t x y, g t x y =
    ∑ i ∈ range (k+1), (t^2)^i * (x^2-x*y+y^2)^(k-i) * a i

theorem tu_mixed (v : InTU k g) : MixedTest k g := by
  obtain ⟨a,e⟩ := v
  intro i j l
  have w : row g i = basic (k-i) (a i) 0 1 := by
    funext y
    have c : (fun t => g t 1 y) = ∑ b ∈ range (k+1),
        fun t : ℂ => t^(2*b)*basic (k-b) (a b) 0 1 y := by
      funext t
      simp only [e,Finset.sum_apply,basic,pow_mul,mul_assoc]
    have h : i ≤ k := by have := l.2.1; omega
    rw [row,c,map_sum,sum_eq_single_of_mem i (mem_range.mpr (by omega)),read_pow]
    intro b _ ne
    rw [mono_read,ite_eq_right (by omega)]
  have t : entry g i 0 = a i := by
    have p := (gradeBasic (k-i) (a i)).poly
    rw [entry,w,Nat.mul_zero,extract_zero (on_line p (cn1 0) (cn1 1) var1)]
    simp [basic]
  rw [Mixed,t,entry,w,sub_self]

theorem no_TU (p : Grade k g) (h : Residue g) (l : 9 ≤ k)
    (v : InTU k g) : g = 0 := mixed_detect p h l (tu_mixed v)

#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.Elimination.Layer.mixed_detect
#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.Elimination.Layer.mixed_witness
#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.Elimination.Layer.tu_mixed
#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.Elimination.Layer.no_TU
end Layer
end Elimination
end Probe

end
end TasakaFour.EvenRows.Graph.EdgeOrder
