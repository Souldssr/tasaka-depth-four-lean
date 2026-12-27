import FourLayerRead

/-! The leading y-coefficient of the dressed form is the first layer
times a fixed alternating fourth degree factor. -/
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

theorem unavailable (v : Span k m g) (a : i+j = m) (l : k < i+3*j) : entry g i j = 0 := by
  apply v (fun f => entry f i j = 0) (entry_zero i j)
  · intro f g u w
    rw [entry_add,u,w,add_zero]
  intro d u w c
  unfold Mode.degree at u
  exact (mono_entry (i:=i) (j:=j) d c (by omega)).trans (ite_eq_right (by omega))

theorem layer_head (v : Span k m g) (t x : ℂ) :
    Head (2*(k-m)) (g t x) (band m g t x) := by
  apply v (fun f => Head (2*(k-m)) (f t x) (band m f t x))
  · have b : band m 0 t x = 0 := by simp [band,entry_zero]
    rw [b]
    exact ⟨Cap.const _ _,map_zero _⟩
  · intro f g u w
    rw [band_add]
    exact u.add w
  intro d u w c
  change Head (2*(k-m)) (fun y => wave 0 d t x y * c) (band m (mono d c) t x)
  rw [band_mode d c w]
  unfold Mode.degree at u
  split
  · rw [show 2*(k-m)=2*d.u+4*d.v by omega]
    exact hMode d c t x
  exact (hMode d c t x).loose (by omega)

def rim (t x : ℂ) := (-2)*x*t*(t^2-x^2)

theorem shell_head (t x : ℂ) : Head 9 (shell t x) (rim t x) := by
  have u := (bar 0).mul (bar x)
  have d := ((u.mul (bar (-x))).mul (bar (2*x))).mul (bar (x/2))
  have l := ((bar t).mul (bar (-t))).mul ((bar (x+t)).mul (bar (x-t)))
  have b := (Head.const (rim t x)).mul (of_bar (d.mul l))
  rw [mul_one] at b
  convert b using 1
  funext y
  unfold shell rim disc fence
  ring

def leadBand (m : ℕ) (g : Tri) (t x : ℂ) := rim t x * band m g t x

theorem dressed_head (v : Span k m g) (t x : ℂ) :
    Head (2*(k-m)+9) (dress g t x) (leadBand m g t x) := by
  rw [Nat.add_comm]
  exact (shell_head t x).mul (layer_head v t x)

theorem identify (v : Span k m g) : tip (dress g) (2*(k-m)+9) = leadBand m g :=
  funext fun t => funext fun x => (dressed_head v t x).2

#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.Elimination.Layer.unavailable
#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.Elimination.Layer.layer_head
#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.Elimination.Layer.dressed_head
#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.Elimination.Layer.identify
end Layer
end Elimination
end Probe

end
end TasakaFour.EvenRows.Graph.EdgeOrder
