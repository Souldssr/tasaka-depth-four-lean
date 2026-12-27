import FourJetHomogeneous

/-! Every invariant polynomial on t=x+y can be reproduced using only layers i+j at least m when k is at least 3m. -/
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

def High (k m : ℕ) (f : Tri) : Prop :=
  ∃ A, Lower k m A ∧ ∀ x y, series k A (x+y) x y = f (x+y) x y

theorem high_add (p : High k m f) (h : High k m g) :
    High k m (fun t x y => f t x y + g t x y) := by
  obtain ⟨A,u,v⟩ := p
  obtain ⟨B,b,c⟩ := h
  refine ⟨fun i j => A i j+B i j,fun i j l a => by dsimp only; rw [u _ _ l a,b _ _ l a,add_zero],?_⟩
  intro x y
  dsimp only
  rw [← v x y,← c x y]
  simp only [series,mul_add,sum_add_distrib]

theorem high_mono (b : i+3*j ≤ k) (l : m ≤ i+j) (z : ℂ) :
    High k m (mono (modes k i j) z) := by
  refine ⟨fun a b => if a=i ∧ b=j then z else 0,?_,?_⟩
  · intro a b v _
    exact ite_eq_right (by omega)
  intro x y
  simp only [series,mul_ite,mul_zero]
  exact single b (fun a b => wave 0 (modes k a b) (x+y) x y*z)

theorem ridge_cubic (x y : ℂ) :
    4*(x^2-x*y+y^2)^3 = 27*(x*y*(x-y))^2 + 9*(x+y)^2*(x^2-x*y+y^2)^2
      - 6*((x+y)^2)^2*(x^2-x*y+y^2) + ((x+y)^2)^3 := by ring

theorem move_mode (l : i+3*j+3 ≤ k) (x y z : ℂ) :
    mono (modes k i j) z (x+y) x y =
      mono (modes k i (j+1)) (27*z/4) (x+y) x y +
      mono (modes k (i+1) j) (9*z/4) (x+y) x y +
      mono (modes k (i+2) j) (-6*z/4) (x+y) x y +
      mono (modes k (i+3) j) (z/4) (x+y) x y := by
  let a := k-(i+3*j+3)
  simp only [mono,modes,wave,pow_zero,one_mul,
    show k-(i+3*j)=a+3 by unfold a; omega, show k-(i+3*(j+1))=a by unfold a; omega,
    show k-(i+1+3*j)=a+2 by unfold a; omega, show k-(i+2+3*j)=a+1 by unfold a; omega,
    show k-(i+3+3*j)=a by unfold a; omega,pow_add]
  linear_combination (((x+y)^2)^i*(x^2-x*y+y^2)^a*((x*y*(x-y))^2)^j*z/4) *
    ridge_cubic x y

theorem high_push (b : 3*m ≤ k) (l : i+3*j ≤ k) (z : ℂ) :
    High k m (mono (modes k i j) z) := by
  suffices w : ∀ d : ℕ, ∀ i j, m ≤ i+j+d → i+3*j ≤ k → ∀ z,
      High k m (mono (modes k i j) z) by exact w m i j (by omega) l z
  intro d
  induction d with
  | zero => exact fun _ _ a h => high_mono h (by omega)
  | succ d ih =>
    intro i j a h z
    rcases le_or_gt m (i+j) with u|u
    · exact high_mono h u z
    have e : i+3*j+3 ≤ k := by omega
    have w := high_add (high_add (high_add
      (ih i (j+1) (by omega) (by omega) (27*z/4))
      (ih (i+1) j (by omega) (by omega) (9*z/4)))
      (ih (i+2) j (by omega) (by omega) (-6*z/4)))
      (ih (i+3) j (by omega) (by omega) (z/4))
    obtain ⟨A,p,r⟩ := w
    exact ⟨A,p,fun x y => (r x y).trans (move_mode e x y z).symm⟩

theorem high_ridge (b : 3*m ≤ k) (p : Grade k g) : High k m g := by
  apply p.generated (High k m)
  · exact ⟨fun _ _ => 0,fun _ _ _ _ => rfl,fun _ _ => by simp [series]⟩
  · exact fun _ _ => high_add
  intro d e z
  unfold Mode.degree at e
  have w := high_push (i:=d.t) (j:=d.v) b (by omega) z
  rw [show modes k d.t d.v = d by cases d; simp only [modes] at *; congr; omega] at w
  exact w

theorem ridge_extension (b : 3*m ≤ k) (A : Coeff) :
    ∃ B, (∀ i j, i+j < m → i+3*j ≤ k → B i j = A i j) ∧
      ∀ x y, series k B (x+y) x y = 0 := by
  obtain ⟨C,u,w⟩ := high_ridge b (series_grade k A)
  refine ⟨fun i j => A i j-C i j,fun i j l a => by dsimp only; rw [u _ _ l a,sub_zero],?_⟩
  intro x y
  have t : series k (fun i j => A i j-C i j) (x+y) x y =
      series k A (x+y) x y - series k C (x+y) x y := by
    simp only [series,mul_sub,sum_sub_distrib]
  rw [t,w,sub_self]

#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.Elimination.Layer.Jet.ridge_cubic
#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.Elimination.Layer.Jet.move_mode
#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.Elimination.Layer.Jet.high_push
#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.Elimination.Layer.Jet.high_ridge
#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.Elimination.Layer.Jet.ridge_extension
end Jet
end Layer
end Elimination
end Probe

end
end TasakaFour.EvenRows.Graph.EdgeOrder
