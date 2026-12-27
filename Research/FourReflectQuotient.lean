import FourReflectOrder

/-! Transfer from the dressed form back to the invariant quotient.
The factor t removed from the shell leaves twelve degrees. -/
namespace TasakaFour.EvenRows.Graph.EdgeOrder
noncomputable section
open Finset BrownThree Polynomial
variable {f g : Tri}

namespace Probe
namespace Elimination
open Drift
variable {q r m j : ℕ}

variable {a b k : ℕ}

def core (t x y : ℂ) := disc x y * ((t^2-x^2)*(t^2-y^2)*(t^2-(x-y)^2))

def coat (g : Tri) : Tri := fun t x y => core t x y * g t x y

theorem core_poly : Poly3 core := by
  intro _ _ _ a b c
  have l := ((((b.mul c).mul (b.sub c)).mul (b.add c)).mul
    (((Poly.cn 2).mul b).sub c)).mul (b.sub ((Poly.cn 2).mul c))
  exact l.mul ((((a.pow 2).sub (b.pow 2)).mul
    ((a.pow 2).sub (c.pow 2))).mul ((a.pow 2).sub ((b.sub c).pow 2)))

theorem coat_poly (p : Poly3 g) : Poly3 (coat g) :=
  fun _ _ _ i j l => (core_poly _ _ _ i j l).mul (p _ _ _ i j l)

theorem coat_scale (p : Grade b g) : Scale (2*b+12) (coat g) := by
  intro u t x y
  have w : disc (u*x) (u*y) = u^6*disc x y := by unfold disc; ring
  rw [coat,coat,p.scale,core,core,w,pow_add]
  ring

theorem dressed (e : ∀ t x y, f t x y = t^(2*a)*g t x y) (t x y : ℂ) :
    dress f t x y = t^(2*a+1)*coat g t x y := by
  rw [dress,e,coat,core,shell,fence,pow_succ]
  ring

theorem core_cancel (p : Poly3 g) (h : ∀ x y, coat g 0 x y = 0)
    (x y : ℂ) : g 0 x y = 0 := by
  refine Poly.cancel (core_poly _ _ _ (.cn 0) (.var 0) (.var 1))
    (p _ _ _ (.cn 0) (.var 0) (.var 1)) ![1,3,0,0] ?_ (fun v => h _ _) ![x,y,0,0]
  change core 0 1 3 ≠ 0
  norm_num [core,disc]

theorem remove_plane (h : Residue f) (p : Grade b g)
    (e : ∀ t x y, f t x y = t^(2*a)*g t x y) (l : b+7 < a) (x y : ℂ) :
    g 0 x y = 0 := by
  have v : Leader (dress f) := (leader_quotient _).mpr ⟨f,h,rfl⟩
  exact core_cancel p.poly (plane_zero v (coat_poly p.poly) (coat_scale p)
    (dressed e) (by exact ⟨b+6,by omega⟩) (by omega)) x y

theorem no_high_power (h : Residue f) (p : Grade b g)
    (e : ∀ t x y, f t x y = t^(2*a)*g t x y) (l : b+7 < a) : f = 0 := by
  induction b using Nat.strong_induction_on generalizing a g with
  | h b ih =>
    have v := dropT p.toInvariant (remove_plane h p e l)
    rcases p.divide gradeT (by norm_num) v with z|⟨j,r,s,t⟩
    · funext u x y
      rw [e,z]
      simp
    apply ih (b-1) (by omega) (a:=a+1) s _ (by omega)
    intro u x y
    rw [e,t,show 2*(a+1) = 2*a+2 by omega,pow_add,mul_assoc]

theorem grade_power (a : ℕ) : Grade a (fun t _ _ => t^(2*a)) := by
  refine ⟨⟨fun _ _ _ t _ _ => t.pow _,?_,fun _ _ _ => rfl,fun _ _ _ => rfl,
    fun _ _ _ => rfl⟩,?_⟩
  · intro t _ _
    rw [pow_mul,pow_mul,neg_sq]
  intro u t _ _
  exact mul_pow _ _ _

theorem vanishing (p : Grade k g) (h : Residue g)
    (e : DivBy g (fun t _ _ => t^(2*a))) (l : k+7 < 2*a) : g = 0 := by
  rcases p.divide (grade_power a) (by simp) e with u|⟨_,s,v,w⟩
  · exact u
  exact no_high_power h v w (by omega)

#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.Elimination.remove_plane
#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.Elimination.no_high_power
#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.Elimination.vanishing
end Elimination
end Probe

end
end TasakaFour.EvenRows.Graph.EdgeOrder
