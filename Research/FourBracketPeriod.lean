import FourBracketGap
import FourPanelExpand

/-! # The preceding skew panel is an extended even period polynomial -/
namespace TasakaFour.Column
noncomputable section
open Finset Moments

theorem Period.coeff_jump {s i j : ℕ} (g : Slice) (h : i+j=s) :
    coeff (s+1) g i = jump (j+1) i g / (scale (j+1) * scale i) := by
  rw [coeff,jump,show s+1-i=j+1 by omega,sum_div]
  apply sum_congr rfl
  intro l hl
  rw [show j+1+i=s+1 by omega,reflectPair,div_mul_eq_mul_div]
  have := mem_range.mp hl
  apply (div_eq_div_iff (mul_ne_zero (scale_ne _) (scale_ne _))
    (mul_ne_zero (scale_ne _) (scale_ne _))).mpr
  have p := bin_transpose (s+1-l) l (j+1) i (by omega)
  rw [mul_assoc,p]
  ring

theorem bin_adjacent (j : ℕ) :
    bin (j+1) j * scale j = scale (j+1)/2 := by
  unfold bin scale
  rw [Nat.cast_choose ℚ (by omega),show 2*(j+1+1)-2*(j+1)=2 by omega]
  have hn : ((2*(j+1)).factorial : ℚ) ≠ 0 :=
    by exact_mod_cast (Nat.factorial_pos _).ne'
  rw [show Nat.factorial 2=2 by decide,Nat.cast_ofNat]
  field_simp

namespace LastBracket
variable {n m S t s : ℕ} {q : Tensor}
variable (p : LastBracket q m t) (he : Equation n q) (hb : Box n m q)
  (h : Above q S) (ht : S+2 < m+t) (hs : m+t+s=n)
include p he hb h ht hs

theorem coefficient {i j : ℕ} (hij : i+j=s) :
    Period.coeff (s+1) (panel q m (t-1)) i =
    bracket q m i j t / (2*scale j*scale i) := by
  obtain ⟨a,b,ne⟩ := p.1
  have := bracket_limits he hb h ne
  have := (bracket_bound hb _ _ _ _ ne).1
  rw [Period.coeff_jump _ hij,p.preceding he hb h ht (by omega)]
  apply (div_eq_div_iff (mul_ne_zero (scale_ne _) (scale_ne _))
    (mul_ne_zero (mul_ne_zero (by norm_num) (scale_ne _)) (scale_ne _))).mpr
  linear_combination 2 * bracket q m i j t * scale i * bin_adjacent j

theorem period (x y : ℚ) :
    let G := Period.form (s+1) (panel q m (t-1))
    G x y = G (x-y) y + G x (x-y) := by
  refine Period.period (Period.shift_of_pal ?_) x y
  intro i j hij
  rw [p.coefficient he hb h ht hs hij,p.coefficient he hb h ht hs (i:=j) (j:=i) (by omega),
    p.symmetric he hb h (by omega)]
  ring

theorem nonzero_skew : ∃ i j, i+j=s+1 ∧
    reflectPair (panel q m (t-1)) i j ≠ 0 := by
  by_contra! z
  obtain ⟨i,j,ne⟩ := p.1
  have := (bracket_bound hb _ _ _ _ ne).1
  have e := p.coefficient he hb h ht hs (i:=i) (j:=j) (by omega)
  have k : Period.coeff (s+1) (panel q m (t-1)) i = 0 := by
    apply sum_eq_zero
    intro l hl
    have := mem_range.mp hl
    rw [z (s+1-l) l (by omega),zero_mul]
  exact (div_ne_zero ne (mul_ne_zero (mul_ne_zero (by norm_num) (scale_ne _)) (scale_ne _)))
    (e.symm.trans k)

end LastBracket
#print axioms TasakaFour.Column.LastBracket.coefficient
#print axioms TasakaFour.Column.LastBracket.period
#print axioms TasakaFour.Column.LastBracket.nonzero_skew
end
end TasakaFour.Column
