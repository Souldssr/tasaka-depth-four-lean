import FourLayerLaws

/-! The outer comparisons on the first layer force all the swaps.
The factor in front of the skew difference costs one power per axis. -/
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

def gapAt (g : Tri) (m i : ℕ) := entry g i (m-i) - entry g (m-i) i

theorem formula (g : Tri) (m : ℕ) (t x : ℂ) :
    skewBand g m t x =
      ∑ i ∈ range (m+1), t^(2*i)*x^(2*(m-i))*gapAt g m i := by
  unfold skewBand band
  rw [← sum_range_reflect (fun i => x^(2*i)*t^(2*(m-i))*entry g i (m-i)) (m+1),
    ← sum_sub_distrib]
  apply sum_congr rfl
  intro i l
  rw [mem_range] at l
  simp only [Nat.add_sub_cancel,show m-(m-i)=i by omega,gapAt]
  ring

theorem form_sum (A : ℕ → Binary) (p : ∀ i, Biform (A i)) (n : ℕ) :
    Biform (fun t x => ∑ i ∈ range n, A i t x) := by
  induction n with
  | zero =>
    simp only [range_zero,sum_empty]
    exact fun {_ _} _ _ => Poly.cn 0
  | succ n ih =>
    simp only [sum_range_succ]
    exact fun {_ _} i j => (ih i j).add (p n i j)

def tailForm (g : Tri) (m a : ℕ) (t x : ℂ) :=
  ∑ i ∈ range (m+1), t^(2*i-2*a)*x^(2*(m-i))*gapAt g m i

theorem tail_poly (g : Tri) (m a : ℕ) : Biform (tailForm g m a) :=
  form_sum (fun i t x => t^(2*i-2*a)*x^(2*(m-i))*gapAt g m i)
    (fun _ {_ _} t x => ((t.pow _).mul (x.pow _)).mul (.cn _)) _

theorem skew_poly (g : Tri) (m : ℕ) : Biform (skewBand g m) := by
  have e : skewBand g m = tailForm g m 0 := by
    funext t x
    simp only [formula,tailForm,mul_zero,Nat.sub_zero]
  rw [e]
  exact fun {_ _} i j => tail_poly g m 0 i j

theorem gain_axis (h : ∀ i < a, gapAt g m i = 0) :
    Axis (2*a+1) (paired (leadBand m g)) := by
  refine ⟨fun t x => ((-2)*x*(t^2-x^2))*tailForm g m a t x,?_,?_⟩
  · exact fun {_ _} t x => (((Poly.cn (-2)).mul x).mul
      ((t.pow 2).sub (x.pow 2))).mul (tail_poly _ _ _ t x)
  intro t x
  have v : skewBand g m t x = t^(2*a)*tailForm g m a t x := by
    rw [formula,tailForm,mul_sum]
    apply sum_congr rfl
    intro i _
    rcases lt_or_ge i a with l|l
    · simp [h _ l]
    rw [← mul_assoc,← mul_assoc,← pow_add,Nat.add_sub_of_le (by omega)]
  rw [pair_formula,v,rim,pow_succ]
  ring

theorem read_gap (g : Tri) (l : i ≤ m) :
    extract (2*i) (fun t => skewBand g m t 1) = gapAt g m i := by
  have v : (fun t => skewBand g m t 1) =
      ∑ j ∈ range (m+1), (fun t : ℂ => t^(2*j)*gapAt g m j) := by
    funext t
    simp only [formula,one_pow,mul_one,Finset.sum_apply]
  rw [v,map_sum,sum_eq_single_of_mem i (mem_range.mpr (by omega)),read_pow]
  intro j _ ne
  rw [mono_read,ite_eq_right (by omega)]

theorem gap_zero (e : paired (leadBand m g) = 0) (l : i ≤ m) : gapAt g m i = 0 := by
  have a : Biform rim := fun {_ _} t x =>
    (((Poly.cn (-2)).mul x).mul t).mul ((t.pow 2).sub (x.pow 2))
  have b : (fun t => skewBand g m t 1) = 0 := by
    funext t
    refine Poly.cancel (a (.var 0) (.var 1)) (skew_poly g m (.var 0) (.var 1))
      ![2,1,0,0] ?_ ?_ ![t,1,0,0]
    · change rim 2 1 ≠ 0
      norm_num [rim]
    intro v
    rw [← pair_formula,e]
    rfl
  rw [← read_gap g l,b,map_zero]

theorem outer (p : Grade k g) (h : Residue g) (l : m ≤ k) (u : Before k m g)
    (v : ∀ i, 4*i+3 ≤ m → entry g i (m-i) = entry g (m-i) i)
    (i : ℕ) (a : i ≤ m) : entry g i (m-i) = entry g (m-i) i := by
  let s := (m+1)/4
  have r : ∀ i < s, gapAt g m i = 0 :=
    fun j w => sub_eq_zero.mpr (v j (by unfold s at w; omega))
  have e := ((laws p h l u).1.2.2 _ (gain_axis r)).2
  exact sub_eq_zero.mp (gap_zero (e.resolve_right (by unfold s; omega)) a)

#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.Elimination.Layer.gain_axis
#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.Elimination.Layer.read_gap
#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.Elimination.Layer.gap_zero
#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.Elimination.Layer.outer
end Layer
end Elimination
end Probe

end
end TasakaFour.EvenRows.Graph.EdgeOrder
