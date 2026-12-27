import FourLayerCriterion

/-! After the eighth layer, two off-axis powers remain when higher V
powers vanish. Use the first moment and the (1,2) test until the t bound applies. -/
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

namespace Jet

theorem vanish_pair (p : Grade k g) (h : Residue g) (l : m ≤ k)
    (u : Before k m g) (lo : 8 ≤ m) (hi : m ≤ 11)
    (w : ∀ i, i+2 ≤ m → entry g i (m-i) = 0) :
    ∀ i ≤ m, entry g i (m-i) = 0 := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le (show 2 ≤ m by omega)
  rw [add_comm 2 d] at l u lo hi w ⊢
  let A := entry g (d+2) 0
  let B := entry g (d+1) 1
  have mm : -((d:ℂ)+2)*A - (d:ℂ)*B = 0 := by
    have v := balance_moment p h l u
    have e : (∑ i ∈ range (d+1), (((d+2-i:ℕ):ℂ)-(i:ℂ))*entry g i (d+2-i)) = 0 := by
      apply sum_eq_zero
      intro i b
      rw [w _ (by rw [mem_range] at b; omega),mul_zero]
    rw [moment,sum_range_succ,sum_range_succ,e,show d+2-(d+1)=1 by omega,Nat.sub_self] at v
    push_cast at v
    unfold A B
    linear_combination v
  have y (t x : ℂ) : band (d+2) g t x =
      t^(2*(d+2))*A + t^(2*(d+1))*x^2*B := by
    have e : (∑ i ∈ range (d+1), t^(2*i)*x^(2*(d+2-i))*entry g i (d+2-i)) = 0 := by
      apply sum_eq_zero
      intro i b
      rw [w _ (by rw [mem_range] at b; omega),mul_zero]
    rw [band,sum_range_succ,sum_range_succ,e,show d+2-(d+1)=1 by omega,Nat.sub_self]
    simp only [A,B,zero_add,mul_one,mul_zero,pow_zero,add_comm]
  have o (t x : ℂ) : leadBand (d+2) g (-t) x = -leadBand (d+2) g t x := by
    simp only [leadBand,y,rim,pow_mul,neg_sq]
    ring
  have z := rule12 (laws p h l u).2 o (by simp [paired,leadBand,rim])
  simp only [paired,leadBand,y,rim] at z
  let v (t x : ℂ) := rim t x*(t^(2*(d+2))-x^(2*(d+2)))
  let r (t x : ℂ) := rim t x*(t^(2*(d+1))*x^2-x^(2*(d+1))*t^2)
  let C := 10*v 1 2+2*v 2 3-v 1 3
  let D := 10*r 1 2+2*r 2 3-r 1 3
  have e : C*A+D*B = 0 := by
    unfold C D v r rim
    linear_combination z
  have ne : (d:ℂ)*C-((d:ℂ)+2)*D ≠ 0 := by
    dsimp only [C,D,v,r,rim]
    have l' : 6 ≤ d := by omega
    have h' : d ≤ 9 := by omega
    interval_cases d <;> norm_num
  have a : A = 0 := by
    apply mul_left_cancel₀ ne
    linear_combination (d:ℂ)*e + D*mm
  have b : B = 0 := by
    apply mul_left_cancel₀ ne
    linear_combination -((d:ℂ)+2)*e - C*mm
  intro i v
  by_cases t : i+2 ≤ d+2
  · exact w _ t
  rcases (show i=d+1 ∨ i=d+2 by omega) with rfl|rfl
  · rw [show d+2-(d+1)=1 by omega]; exact b
  rw [Nat.sub_self]
  exact a

#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.Elimination.Layer.Jet.vanish_pair
end Jet
end Layer
end Elimination
end Probe

end
end TasakaFour.EvenRows.Graph.EdgeOrder
