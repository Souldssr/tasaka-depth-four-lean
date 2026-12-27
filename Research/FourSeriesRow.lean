import FourSeriesWindow

/-! # Removing the two finite convolutions from the reflection law -/
namespace TasakaFour.Column.Series
noncomputable section
open Finset BrownThree Moments
open TasakaFour.SliceForm (Binary Hom Parity ZeroTrace slide)
variable {s n r k : ℕ} {p : Binary}
open FaceConditions Recovery
variable {F : Triple.Form} {w : Slice}

/-- The reflection concerns the second and the implicit third index. -/
def row (w : Slice) (i j : ℕ) := second w i j * scale j

theorem window_twice (w : Slice) (a x : ℕ) :
    window (twice w) a x =
      ∑ b ∈ range (a+1), ∑ c ∈ range (a-b+1),
        row w (a-b-c) (x+b) / (scale b * scale c) := by
  apply sum_congr rfl
  intro b _
  rw [twice,smooth,sum_mul,sum_div]
  apply sum_congr rfl
  intro c _
  rw [row]
  ring

theorem window_sub (w : Slice) (a x y : ℕ) :
    window (twice w) a x - window (twice w) a y =
      ∑ b ∈ range (a+1), ∑ c ∈ range (a-b+1),
        (row w (a-b-c) (x+b) - row w (a-b-c) (y+c)) / (scale b * scale c) := by
  rw [window_twice,window_twice,
    sum_triangle a (fun b c => row w (a-b-c) (y+b) / (scale b * scale c)),
    ← sum_sub_distrib]
  apply sum_congr rfl
  intro b _
  rw [← sum_sub_distrib]
  apply sum_congr rfl
  intro c _
  rw [show a-c-b=a-b-c by omega,mul_comm (scale c),sub_div]

theorem row_of_window (h : ∀ a x y, a+x+y=n →
    window (twice w) a x = window (twice w) a y) (a x y : ℕ) (e : a+x+y=n) :
    row w a x = row w a y := by
  induction a using Nat.strong_induction_on generalizing x y with
  | h a ih =>
    let f (b c : ℕ) := (row w (a-b-c) (x+b) - row w (a-b-c) (y+c)) / (scale b * scale c)
    have z (b c : ℕ) (v : 0<b+c) (u : b+c≤a) : f b c = 0 := by
      unfold f
      rw [ih _ (by omega) (x+b) (y+c) (by omega),sub_self,zero_div]
    have v : (∑ b ∈ range (a+1), ∑ c ∈ range (a-b+1), f b c) = 0 := by
      rw [← window_sub,h _ _ _ e,sub_self]
    rw [sum_eq_single_of_mem 0 (mem_range.mpr (by omega)) (by
        intro b hb bn
        have := mem_range.mp hb
        apply sum_eq_zero
        intro c hc
        have := mem_range.mp hc
        exact z _ _ (by omega) (by omega)),sum_eq_single_of_mem 0
        (mem_range.mpr (by omega)) (by
        intro c hc cn
        have := mem_range.mp hc
        exact z _ _ (by omega) (by omega))] at v
    simp only [f,Nat.sub_zero,add_zero] at v
    exact sub_eq_zero.mp ((div_eq_zero_iff.mp v).resolve_right
      (mul_ne_zero (scale_ne 0) (scale_ne 0)))

theorem row_symm (h : TriJac s F) (a x y : ℕ) (e : a+x+y=s+1) :
    row (source (sample F s)) a x = row (source (sample F s)) a y := by
  apply row_of_window _ _ _ _ e
  rw [twice_source]
  exact window_symm h

#print axioms TasakaFour.Column.Series.row_symm
end
end TasakaFour.Column.Series
