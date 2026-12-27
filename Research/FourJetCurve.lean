import FourJetArc
import FourJetTensor

/-! Three samples on a fixed U level fail to be collinear as functions of
V, even after subtracting any fixed multiple of V squared. This occurs inside
the same small neighborhood for every chosen multiple. -/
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

def sample (g : Tri) (t y : ℝ) : ℂ := g t (Xr y) (Yr y)

theorem on_arc (k : ℕ) (A : Coeff) (t y : ℝ) :
    sample (series k A) t y = chart k A t (ang y) := by
  unfold sample series chart
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  simp only [wave,modes,pow_zero,one_mul,unit_arc,one_pow,mul_one,ang,Complex.ofReal_pow,
    Complex.ofReal_mul,Complex.ofReal_sub,pow_mul]
  ring

theorem local_zero (p : Grade k g) (h : Residue g) (a b : ℝ → ℂ) (c : ℂ)
    {δ : ℝ} (e : 0 < δ)
    (v : ∀ t ∈ Set.Ioo (2:ℝ) (2+δ), ∀ y ∈ Set.Ioo (0:ℝ) δ,
      sample g t y = model (a t) (b t) c (ang y)) : g = 0 := by
  obtain ⟨A,rfl⟩ := represent p
  obtain ⟨u,d,z⟩ := ang_interval e
  apply no_thin p h
  apply thin_of_rectangle (a:=a) (b:=b) (c:=c) (show (2:ℝ) < 2+δ by linarith) d
  intro t r w s
  obtain ⟨y,l,rfl⟩ := z w s
  rw [← on_arc]
  exact v t r y l

def adjusted (g : Tri) (c : ℂ) (t y : ℝ) :=
  sample g t y - sample g t 0 - (ang y : ℂ)^2*c

def Bent (g : Tri) (δ : ℝ) : Prop :=
  ∀ c : ℂ, ∃ t ∈ Set.Ioo (2:ℝ) (2+δ),
    ∃ x ∈ Set.Ioo (0:ℝ) δ, ∃ y ∈ Set.Ioo (0:ℝ) δ,
      (ang x:ℂ) * adjusted g c t y ≠ (ang y:ℂ) * adjusted g c t x

theorem bend (p : Grade k g) (h : Residue g) (ne : g ≠ 0) {δ : ℝ} (e : 0 < δ) :
    Bent g δ := by
  intro c
  by_contra! w
  obtain ⟨u,d,z⟩ := ang_interval e
  obtain ⟨x,r,v⟩ := z (u/2) ⟨by linarith,by linarith⟩
  have f : (ang x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by rw [v]; positivity)
  apply ne
  apply local_zero p h (fun t => sample g t 0) (fun t => adjusted g c t x / ang x) c e
  intro t i y j
  apply mul_left_cancel₀ f
  have u := w t i x r y j
  unfold model
  rw [pow_zero,one_mul,pow_one,mul_add,mul_add,mul_left_comm (ang x:ℂ) (ang y:ℂ),
    mul_div_cancel₀ _ f]
  unfold adjusted at u ⊢
  linear_combination u

def ArcTest (k : ℕ) (g : Tri) (M : ℝ) : Prop :=
  ∀ L : ℝ, M < L → ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ δ ≤ ε ∧ Bent g δ ∧
    ∀ t ∈ Set.Ioo (2:ℝ) (2+δ), ∀ y ∈ Set.Ico (0:ℝ) δ,
      ‖g 1 (Xr y/t:ℝ) (Yr y/t:ℝ)‖ < L/t^(2*k)

theorem local_bend (p : Grade k g) (h : Residue g) (ne : g ≠ 0)
    {M : ℝ} (v : Maximum g M) : ArcTest k g M := by
  intro L l ε e
  obtain ⟨r,b,z⟩ := arc_bound p h v l
  have u : 0 < min r ε := by positivity
  refine ⟨_,u,min_le_right _ _,bend p h ne u,?_⟩
  intro t ht y hy
  have a := z t ⟨ht.1,ht.2.trans_le (add_le_add_right (min_le_left _ _) _)⟩ y
    ⟨hy.1,hy.2.trans_le (min_le_left _ _)⟩
  have q : 0 < t := by linarith [ht.1]
  have s := Network.divide_height p t t (Xr y) (Yr y) q
  rw [div_self q.ne',Complex.ofReal_one] at s
  rw [s]
  exact div_lt_div_of_pos_right a (by positivity)

#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.Elimination.Layer.Jet.on_arc
#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.Elimination.Layer.Jet.local_zero
#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.Elimination.Layer.Jet.bend
#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.Elimination.Layer.Jet.local_bend
end Jet
end Layer
end Elimination
end Probe

end
end TasakaFour.EvenRows.Graph.EdgeOrder
