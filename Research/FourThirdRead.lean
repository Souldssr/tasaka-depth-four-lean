import FourThirdShort

/-! # Detecting a nontrivial middle difference near the final maximum -/
namespace TasakaFour.Column.Curvature
noncomputable section
open Finset LinearMap
variable {n : ℕ} {q : Rows n} {f : Tensor}
open BrownThree Module
variable {s t : ℕ}
open FaceConditions Recovery
variable {P W : Triple.Form} {l : ℕ}
variable {A B C D k m r : ℕ}

def ThirdRead (q : Rows n) : Prop :=
  ∀ k d r : ℕ, k+d+r=n → 1≤r → k+3≤d → 3*r≤4*k+3 →
    stamp r (level (mid (values q) d) k) = 0

namespace HighThird
variable (h : HighThird q C)
include h

theorem middle (u : ThirdRead q) (i j k : ℕ) : mid (values q) C i j k = 0 := by
  by_contra ne
  obtain ⟨m,c,b⟩ := h.tri.peak ⟨i,j,k,ne⟩
  obtain ⟨x,y,t,v,w,nz⟩ := h.tri.top_quarter c b
  have sm : m+3 ≤ C := by
    by_contra bad
    exact nz (h.middle_short _ _ _ (by omega))
  have z := u m C (x+y) (by omega) (by omega) (by omega) (by omega)
  exact nz (stamp_zero (f:=level (mid (values q) C) m)
    (fun _ _ => h.tri.skew _ _ _) (h.tri.scale c) z x y rfl)

theorem link (u : ThirdRead q) (x y a : ℕ) :
    values q x y C (a+1) = bin (a+1) a * values q x y a (C+1) := by
  apply sub_eq_zero.mp
  rw [← h.row]
  simp only [lowerSum,level,h.middle u,mul_zero,sum_const_zero]

end HighThird

#print axioms TasakaFour.Column.Curvature.HighThird.middle
#print axioms TasakaFour.Column.Curvature.HighThird.link
#print axioms TasakaFour.Column.Curvature.HighThird.before_scaled
end
end TasakaFour.Column.Curvature
