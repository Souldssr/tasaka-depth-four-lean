import FourPascalCube

/-! # Sampling a shifted interval of even columns -/
namespace TasakaFour.Pascal
noncomputable section
open Finset
variable {h p m : ℕ} {w : ℕ → ℚ}

theorem window (u : p+m ≤ h) (a : ∀ i ≤ h, i < p ∨ p+m < i → w i = 0)
    (b : ∀ j ≤ m, evenRow h w j = 0) : ∀ i ≤ h, w i = 0 := by
  have z : ∀ i ≤ m, w (p+i) = 0 := by
    refine independent (m:=m) (b:=2+2*p) (low:=2*h+2) (w:=fun i => w (p+i)) (by omega) ?_
    refine ⟨fun j => 2*h+2+2*j,fun j hj => ⟨by dsimp only; omega, Or.inl ?_⟩,
      fun j _ => by dsimp only; omega⟩
    dsimp only
    rw [← b j (by omega)]
    unfold evenRow series
    symm
    trans ∑ i ∈ range (p+(m+1)), ((2*h+2+2*j).choose (2+2*i) : ℚ)*w i
    · symm
      apply sum_subset (range_mono (by omega))
      intro i hi hni
      have := mem_range.mp hi
      have := mt mem_range.mpr hni
      rw [a i (by omega) (by omega),mul_zero]
    rw [sum_range_add,sum_eq_zero,zero_add]
    · apply sum_congr rfl
      intro i _
      rw [show 2+2*(p+i)=2+2*p+2*i by omega]
    intro i hi
    have := mem_range.mp hi
    rw [a i (by omega) (by omega),mul_zero]
  intro i hi
  by_cases l : i < p ∨ p+m < i
  · exact a i hi l
  simpa only [show p+(i-p)=i by omega] using z (i-p) (by omega)

theorem short_rows (u : m ≤ h) (a : ∀ i ≤ h, m < i → w i = 0)
    (b : ∀ j ≤ m, evenRow h w j = 0) : ∀ i ≤ h, w i = 0 :=
  window (p:=0) (by omega) (fun i hi h => a i hi (by omega)) b

#print axioms TasakaFour.Pascal.window
end
end TasakaFour.Pascal
