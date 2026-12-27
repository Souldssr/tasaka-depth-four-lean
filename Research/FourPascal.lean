import FourRolle

/-! # Independence of columns of Pascal's triangle taken at step two -/
namespace TasakaFour.Pascal
noncomputable section
open Finset

def series (b m : ℕ) (w : ℕ → ℚ) (x : ℕ) : ℚ :=
  ∑ i ∈ range (m+1), (x.choose (b+2*i) : ℚ) * w i

private def coeff (b : ℕ) (w : ℕ → ℚ) (i : ℕ) : ℚ :=
  w i / ((b+2*i).choose b : ℚ)

private theorem hpos {x b : ℕ} (h : b ≤ x) : 0 < (x.choose b : ℚ) := by
  exact_mod_cast Nat.choose_pos h

private theorem scale (x b m : ℕ) (w : ℕ → ℚ) :
    series b m w x = (x.choose b : ℚ) * series 0 m (coeff b w) (x-b) := by
  unfold series
  rw [mul_sum]
  apply sum_congr rfl
  intro i _
  have ht : (x.choose (b+2*i) : ℚ) * (b+2*i).choose b =
      (x.choose b : ℚ) * (x-b).choose (2*i) := by
    exact_mod_cast (show x.choose (b+2*i) * (b+2*i).choose b = x.choose b * (x-b).choose (2*i) by
      rw [Nat.choose_mul (by omega : b ≤ b+2*i),Nat.add_sub_cancel_left])
  rw [Nat.zero_add,coeff,← mul_assoc,← ht,mul_assoc,mul_div_cancel₀ _ (hpos (by omega)).ne']

private theorem derive (m : ℕ) (w : ℕ → ℚ) :
    diff (series 0 (m+1) w) = series 1 m (fun i => w (i+1)) := by
  funext x
  unfold diff series
  rw [sum_range_succ' _ (m+1),sum_range_succ' _ (m+1)]
  simp only [Nat.zero_add,Nat.mul_zero,Nat.choose_zero_right,add_sub_add_right_eq_sub,
    ← sum_sub_distrib]
  apply sum_congr rfl
  intro i _
  rw [show 2*(i+1) = (1+2*i).succ by omega,Nat.choose_succ_succ,Nat.cast_add]
  ring

private theorem head {b m low : ℕ} {w : ℕ → ℚ} (hl : b ≤ low)
    (h : Chain (series b m w) low (m+1))
    (hv : ∀ i < m, w (i+1) = 0) : w 0 = 0 := by
  obtain ⟨t,ht,_⟩ := h
  obtain ⟨hu,hm⟩ := ht 0 (by omega)
  have hval (x : ℕ) : series b m w x = (x.choose b : ℚ) * w 0 := by
    unfold series
    rw [sum_range_succ',sum_eq_zero (fun i hi => by rw [hv i (mem_range.mp hi),mul_zero])]
    simp
  have hp := hpos (le_trans hl hu)
  have hq := hpos (show b ≤ t 0 + 1 by omega)
  unfold mark at hm
  rw [hval,hval] at hm
  rcases hm with h|⟨h,h'⟩|⟨h,h'⟩
  · exact (mul_eq_zero.mp h).resolve_left hp.ne'
  · exact False.elim ((pos_factor hp |>.mp h).not_gt
      (neg_factor hq |>.mp h'))
  · exact False.elim ((pos_factor hq |>.mp h').not_gt
      (neg_factor hp |>.mp h))

theorem independent {m b low : ℕ} {w : ℕ → ℚ} (hl : b+2*m ≤ low)
    (h : Chain (series b m w) low (m+1)) : ∀ i ≤ m, w i = 0 := by
  induction m generalizing b low w with
  | zero =>
    intro i hi
    rw [show i = 0 by omega]
    exact head (by omega) h (by intro i hi; omega)
  | succ m ih =>
    have g : Chain (series 0 (m+1) (coeff b w)) (low-b) (m+1+1) :=
      rescale (by omega) (fun x => x.choose b) (fun _ _ => hpos (by omega))
        (fun x _ => scale x b _ w) h
    have dg := next g
    rw [derive] at dg
    have rest (i : ℕ) (hi : i < m+1) : w (i+1) = 0 := by
      have hh := ih (by omega) dg i (by omega)
      unfold coeff at hh
      exact (div_eq_zero_iff.mp hh).resolve_right (hpos (by omega)).ne'
    rintro (_|i) hi
    · exact head (by omega) h rest
    · exact rest i (by omega)

#print axioms TasakaFour.Pascal.independent
end
end TasakaFour.Pascal
