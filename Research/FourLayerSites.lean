import FourLayerDual
import FourLayerOuter
import FourLayerMoment

/-! Use either orientation or the outer comparisons, depending on the
layer. Every retained position belongs to the original low block. -/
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

def Retain (k i j : ℕ) : Prop :=
  if k+5 < 2*(i+j) then i ≤ 3*j+7
  else if 3*k+7 < 10*(i+j) ∧ 5*(i+j)+7 < 2*k then j ≤ 3*i+7
  else i ≤ j ∨ 3*j+4 < i

def Site (k i j : ℕ) : Prop :=
  i+3*j ≤ k ∧ 3*(i+j) ≤ 2*k+7 ∧ Retain k i j

theorem inside (a : Site k i j) :
    2*i ≤ k+7 ∧ 10*j ≤ 3*k+7 ∧ i+3*j ≤ k := by
  obtain ⟨d,l,q⟩ := a
  unfold Retain at q
  split_ifs at q <;> omega

def Sparse (k : ℕ) (g : Tri) : Prop := ∀ i j, Site k i j → entry g i j = 0

theorem at_layer (p : Grade k g) (h : Residue g) (s : Sparse k g)
    (l : m ≤ k) (d : 3*m ≤ 2*k+7) (u : Before k m g) :
    ∀ i ≤ m, entry g i (m-i) = 0 := by
  have read (i j : ℕ) (a : i+j = m) (b : Retain k i j) : entry g i j = 0 := by
    rcases le_or_gt (i+3*j) k with z|z
    · exact s i j ⟨z,by omega,b⟩
    exact unavailable (filtered p u) a z
  by_cases w : k+5 < 2*m
  · apply t_bound p h l u
    intro i v a
    refine read _ _ (by omega) ?_
    unfold Retain
    rw [show i+(m-i)=m by omega,ite_eq_left w]
    omega
  by_cases b : 3*k+7 < 10*m ∧ 5*m+7 < 2*k
  · have e : ∀ j ≤ m, 4*j ≤ 3*m+7 → entry g (m-j) j = 0 := by
      intro j v a
      refine read _ _ (by omega) ?_
      unfold Retain
      rw [Nat.sub_add_cancel v,ite_eq_right w,ite_eq_left b]
      omega
    intro i v
    simpa only [show m-(m-i)=i by omega] using x_bound p h u e (m-i) (by omega)
  have small (i j : ℕ) (a : i+j=m) (e : i ≤ j ∨ 3*j+4 < i) : entry g i j = 0 := by
    apply read i j a
    unfold Retain
    rwa [a,ite_eq_right w,ite_eq_right b]
  have z : ∀ i, 4*i+5 ≤ m → entry g i (m-i) = entry g (m-i) i := by
    intro i a
    rw [small i (m-i) (by omega) (by omega),small (m-i) i (by omega) (by omega)]
  intro i a
  rcases le_total i (m-i) with e|e
  · exact small i (m-i) (by omega) (.inl e)
  exact (strong_outer p h l u z i a).trans (small (m-i) i (by omega) (.inl e))

theorem restore (p : Grade k g) (h : Residue g) (s : Sparse k g) :
    LowBlock k g := by
  have z (m : ℕ) (a : m ≤ k) (b : 3*m ≤ 2*k+7) : ∀ i ≤ m, entry g i (m-i) = 0 := by
    induction m using Nat.strong_induction_on with
    | h m ih =>
      apply at_layer p h s a b
      intro i j l _
      simpa only [Nat.add_sub_cancel_left] using ih (i+j) l (by omega) (by omega) i (by omega)
  intro i a j _ b
  simpa only [Nat.add_sub_cancel_left] using z (i+j) (by omega) (by omega) i (by omega)

theorem sparse_detect (p : Grade k g) (h : Residue g) (s : Sparse k g) : g = 0 :=
  detect p h (restore p h s)

theorem sparse_unique (p : Grade k f) (h : Residue f) (q : Grade k g) (w : Residue g)
    (u : ∀ i j, Site k i j → entry f i j = entry g i j) : f = g := by
  have b : Sparse k (fun t x y => f t x y - g t x y) := by
    intro i j a
    have v : row (fun t x y => f t x y - g t x y) i =
        fun y => row f i y - row g i y := funext fun y => read_minus _ _ _
    rw [entry,v,read_minus]
    exact sub_eq_zero.mpr (u i j a)
  exact sub_eq_zero.mp (sparse_detect (p.sub q) (sub_solution p h q w) b : f - g = 0)

#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.Elimination.Layer.inside
#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.Elimination.Layer.at_layer
#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.Elimination.Layer.restore
#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.Elimination.Layer.sparse_detect
#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.Elimination.Layer.sparse_unique
end Layer
end Elimination
end Probe

end
end TasakaFour.EvenRows.Graph.EdgeOrder
