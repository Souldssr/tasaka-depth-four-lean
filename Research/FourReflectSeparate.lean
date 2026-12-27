import FourReflectStrip

/-! Neither summand is assumed to satisfy the six-term identity.
The top y-degree separates the V-part before removing the T-part. -/
namespace TasakaFour.EvenRows.Graph.EdgeOrder
noncomputable section
open Finset BrownThree Polynomial
variable {f g : Tri}

namespace Probe
namespace Elimination
open Drift
variable {q r m j : ℕ}

variable {a b k : ℕ}

def Covered (k a b : ℕ) (g : Tri) : Prop :=
  ∃ f, Grade k f ∧ HasT a f ∧ HasV b (fun t x y => g t x y - f t x y)

theorem below (p : Grade k f) (u : HasT a f) (l : k+7 < 2*a) (v : 3*k+7 < 10*b)
    (i : ℕ) (d : 4*b+9 ≤ i) (t x : ℂ) : extract i (dress f t x) = 0 := by
  rcases p.divide (grade_power a) (by simp) u with z|⟨_,m,s,w⟩
  · have e : dress f t x = 0 := by funext y; simp [z,dress]
    rw [e,map_zero]
  have c := (line (coat_poly s.poly) (coat_scale s) (Cap.const 1 t)
    (Cap.const 1 x) Cap.id).zeroAbove (j:=i) (by omega)
  rw [funext (dressed w t x),read_mul,c,mul_zero]

theorem separate (p : Grade k g) (h : Residue g) (c : Covered k a b g)
    (l : k+7 < 2*a) (w : 3*k+7 < 10*b) : g = 0 := by
  obtain ⟨f,u,i,z⟩ := c
  let r : Tri := fun t x y => g t x y - f t x y
  have s : Grade k r := p.sub u
  suffices y : r = 0 by
    have v : g = f := funext fun t => funext fun x => funext fun v =>
      sub_eq_zero.mp (show r t x v = 0 by rw [y]; rfl)
    exact vanishing p h (by rw [v]; exact i : HasT a g) l
  rcases s.divide (grade_delta b) (by norm_num [delta]) z with d|⟨_,m,n,e⟩
  · exact d
  have v : Leader (dress g) := (leader_quotient _).mpr ⟨g,h,rfl⟩
  suffices y : dress r = 0 by
    funext t x y'
    exact cancel_shell s.poly (fun a b c => by change dress r a b c = 0; rw [y]; rfl) t x y'
  by_contra ne
  obtain ⟨j,y,o⟩ := has_top ((frame_dress s.poly).mpr s.toInvariant) ne
  have bnd := ninth n.poly e o ne
  have eq (a : ℕ) (d : j+1 ≤ a) (t x : ℂ) :
      extract a (dress g t x) = extract a (dress r t x) := by
    have t' : dress r t x = fun y => dress g t x y - dress f t x y := by
      funext y
      simp only [r,dress,mul_sub]
    rw [t',read_minus,below u i l w a (by omega),sub_zero]
  have top : Top (dress g) (j+1) := by
    obtain ⟨t,x,hx⟩ := o.1
    exact ⟨⟨t,x,by rw [tip,eq _ le_rfl]; exact hx⟩,fun t x a h =>
      (eq a h.le t x).trans (o.2 t x a h)⟩
  have tipEq (t x : ℂ) : tip (dress g) (j+1) t x =
      x^(2*b+1)*tip (peel b m) (j+1) t x := by
    rw [tip,tip,eq _ le_rfl,funext (peeled e t x),read_mul]
  have bad := transverse_tip v y top (peel_poly b n.poly) (peel_scale b n) tipEq (by omega)
  omega

#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.Elimination.below
#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.Elimination.separate
end Elimination
end Probe

end
end TasakaFour.EvenRows.Graph.EdgeOrder
