import FourJetValued

/-! # The gradient case of the two three-letter equations -/
namespace TasakaFour.Column.Jet
noncomputable section
open Finset Curvature FaceConditions
variable {s n m r : ℕ} {f g : Slice} {a b c d : ℚ}
variable {u v : ℕ → ℚ}
open Recovery
variable {P : Triple.Form}

def Difference (s : ℕ) (P : Triple.Form) (u : ℕ → ℚ) : Prop :=
  ∀ i j k, i+j+k=s → P i j k = u i - u j

theorem Difference.shear_value (e : Difference s P u) (p : Jacobi P)
    (i j k : ℕ) (h : i+j+k=s) : shear P i j k = translated u k i j := by
  have t := shear_diff p i j k
  rw [e _ _ _ h,lowerSum,lowerSum,← sum_sub_distrib] at t
  rw [translated_eq]
  suffices a : shear P i j k - (u i-u j) = portion u k i - portion u k j by
    linear_combination a
  rw [t,portion,portion,← sum_sub_distrib]
  conv_lhs => rw [← sum_range_reflect _ k]
  apply sum_congr rfl
  intro r hr
  have := mem_range.mp hr
  rw [e _ _ _ (by omega),e _ _ _ (by omega),bin_rev _ _ this,
    show k+i-(k-1-r)=i+(r+1) by omega,show k+j-(k-1-r)=j+(r+1) by omega]
  ring

theorem Difference.compatible (e : Difference s P u) (p : Node P) : Compatible s u := by
  intro i j k h
  have t := p.period i j k
  rwa [wedge_agree (g:=translated u k) i j 1 (fun a b ab => by
    rw [level,one_mul,e.shear_value p.toJacobi _ _ _ (by omega)]),one_mul] at t

theorem Difference.zero (e : Difference s P u) (p : Node P) (ne : s ≠ 3)
    (i j k : ℕ) (h : i+j+k=s) : P i j k = 0 := by
  have c := (e.compatible p).constant ne
  rw [e _ _ _ h,c i (by omega),c j (by omega),sub_self]

theorem of_interior (h : ∀ i j k, i+j+k=s → interior P i j k = 0) :
    Difference s P (fun i => -P 0 i (s-i)) := by
  intro i j k e
  dsimp only
  rw [show s-i=j+k by omega,show s-j=i+k by omega]
  have t := h i j k e
  unfold Curvature.interior gradient at t
  linear_combination t

#print axioms TasakaFour.Column.Jet.Difference.compatible
#print axioms TasakaFour.Column.Jet.Difference.zero
end
end TasakaFour.Column.Jet
