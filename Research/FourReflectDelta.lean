import FourReflectTransverse
import FourReflectRoots

/-! The product of the three short-root factors is delta. A high
power of its square is incompatible with the top coefficient equation. -/
namespace TasakaFour.EvenRows.Graph.EdgeOrder
noncomputable section
open Finset BrownThree Polynomial
variable {f g : Tri}

namespace Probe
namespace Elimination
open Drift
variable {q r m j : ℕ}

variable {a b k : ℕ}

def peel (a : ℕ) (g : Tri) : Tri := fun t x y =>
  (y*(x-y))^(2*a) * (y*(x-y)*(x+y)*(2*x-y)*(x-2*y)) * fence t x y * g t x y

theorem peel_poly (a : ℕ) (p : Poly3 g) : Poly3 (peel a g) := by
  intro _ _ _ t x y
  have d := y.mul (x.sub y)
  have l := ((d.mul (x.add y)).mul (((Poly.cn 2).mul x).sub y)).mul
    (x.sub ((Poly.cn 2).mul y))
  have v := ((t.mul ((t.pow 2).sub (x.pow 2))).mul
    ((t.pow 2).sub (y.pow 2))).mul ((t.pow 2).sub ((x.sub y).pow 2))
  exact ((((d.pow (2*a)).mul l).mul v).mul (p _ _ _ t x y))

theorem peel_scale (a : ℕ) (p : Grade b g) : Scale (4*a+2*b+12) (peel a g) := by
  intro u t x y
  have w : (u*y)*(u*x-u*y) = u^2*(y*(x-y)) := by ring
  rw [peel,peel,p.scale,w,mul_pow,← pow_mul,show 2*(2*a)=4*a by omega,pow_add,pow_add]
  unfold fence
  ring

theorem peeled (e : ∀ t x y, f t x y = delta x y^(2*a)*g t x y) (t x y : ℂ) :
    dress f t x y = x^(2*a+1)*peel a g t x y := by
  simp only [dress,e,shell,disc,delta,peel,pow_succ,mul_pow]
  ring

theorem no_high_delta (h : Residue f) (p : Grade b g)
    (e : ∀ t x y, f t x y = delta x y^(2*a)*g t x y) (l : 3*b+7 < a) : f = 0 := by
  have v : Leader (dress f) := (leader_quotient _).mpr ⟨f,h,rfl⟩
  suffices z : dress f = 0 by
    funext t x y
    apply cancel_shell h.poly _ t x y
    intro i m n
    change dress f i m n = 0
    rw [z]
    rfl
  by_contra z
  obtain ⟨j,k,m⟩ := has_top v.frame z
  have d := ninth p.poly e m z
  have u := transverse v k m (peel_poly a p.poly) (peel_scale a p) (peeled e) (by omega)
  omega

theorem grade_delta (a : ℕ) : Grade (3*a) (fun _ x y => delta x y^(2*a)) := by
  refine ⟨⟨fun _ _ _ _ x y => ((x.mul y).mul (x.sub y)).pow _,fun _ _ _ => rfl,
    ?_,?_,?_⟩,?_⟩
  · intro t x y
    rw [pow_mul,gradeV.flip t,pow_mul]
  · intro t x y
    rw [pow_mul,gradeV.sym t,pow_mul]
  · intro t x y
    rw [pow_mul,gradeV.mirror t,pow_mul]
  intro u t x y
  rw [pow_mul,gradeV.scale u t,mul_pow,← pow_mul,show 2*3*a = 2*(3*a) by omega,
    ← pow_mul]

theorem vanishingV (p : Grade k g) (h : Residue g)
    (e : DivBy g (fun _ x y => delta x y^(2*a))) (l : 3*k+7 < 10*a) : g = 0 := by
  rcases p.divide (grade_delta a) (by norm_num [delta]) e with u|⟨_,s,v,w⟩
  · exact u
  exact no_high_delta h v w (by omega)

#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.Elimination.no_high_delta
#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.Elimination.vanishingV
end Elimination
end Probe

end
end TasakaFour.EvenRows.Graph.EdgeOrder
