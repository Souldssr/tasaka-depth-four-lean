import FourCrownGrade
import FourCrownSeries

/-! In every degree the invariant polynomials are spanned by T^i U^j V^l
where T = t², U = x² - xy + y², V = (xy(x-y))² and i+j+3l = k. -/
namespace TasakaFour.EvenRows.Graph.EdgeOrder
noncomputable section
open Finset BrownThree
variable {f g : Tri}

namespace Probe

variable {k : ℕ}

theorem gradeT : Grade 1 (fun t _ _ => t^2) := by
  refine ⟨⟨fun _ _ _ a _ _ => a.pow 2,?_,fun _ _ _ => rfl,fun _ _ _ => rfl,
    fun _ _ _ => rfl⟩,?_⟩
  · intro t _ _; ring
  intro u t _ _; ring

theorem gradeV : Grade 3 (fun _ x y => delta x y ^ 2) := by
  refine ⟨⟨fun _ _ _ _ x y => ((x.mul y).mul (x.sub y)).pow 2,fun _ _ _ => rfl,
    ?_,?_,?_⟩,?_⟩ <;> intros <;> unfold delta <;> ring

def basic (k : ℕ) (c : ℂ) : Tri := fun _ x y => (x^2-x*y+y^2)^k * c

theorem gradeBasic (k : ℕ) (c : ℂ) : Grade k (basic k c) := by
  refine ⟨⟨fun _ _ _ _ x y =>
    ((((x.pow 2).sub (x.mul y)).add (y.pow 2)).pow k).mul (Poly.cn c),
    fun _ _ _ => rfl,?_,?_,?_⟩,?_⟩
  · intro _ x y; unfold basic; ring
  · intro _ x y; unfold basic; ring
  · intro _ x y; unfold basic; ring
  intro u _ x y
  unfold basic
  rw [show (u*x)^2-u*x*(u*y)+(u*y)^2 = u^2*(x^2-x*y+y^2) by ring,
    mul_pow,← pow_mul,mul_assoc]

def Generated (k : ℕ) (g : Tri) : Prop :=
  ∀ P : Tri → Prop, P 0 →
    (∀ a b, P a → P b → P (fun t x y => a t x y + b t x y)) →
    (∀ r : Mode, r.degree = k → ∀ c : ℂ, P (fun t x y => wave 0 r t x y * c)) → P g

theorem produced {d : ℕ} (F : Tri) (a : Grade d F) (w : F 1 2 1 ≠ 0) (hd : 0 < d)
    (shift : ∀ r : Mode, ∃ s : Mode, s.degree = r.degree + d ∧
      ∀ t x y : ℂ, wave 0 s t x y = F t x y * wave 0 r t x y)
    (h : Grade k g) (b : DivBy g F)
    (ih : ∀ j < k, ∀ {f}, Grade j f → Generated j f) : Generated k g := by
  intro P z add mon
  rcases h.divide a w b with e | ⟨l,r,p,e⟩
  · rwa [e]
  have q := ih (k-d) (by omega) p (fun f => P (fun t x y => F t x y * f t x y))
  have id : g = fun t x y => F t x y * r t x y := funext fun t =>
    funext fun x => funext fun y => e t x y
  rw [id]
  apply q
  · simp only [Pi.zero_apply,mul_zero]
    exact z
  · intro f₁ f₂ a₁ a₂
    simp only [mul_add]
    exact add _ _ a₁ a₂
  intro m deg c
  obtain ⟨s,ds,zs⟩ := shift m
  simpa only [zs,mul_assoc] using mon s (by omega) c

theorem Grade.generated (h : Grade k g) : Generated k g := by
  induction k using Nat.strong_induction_on generalizing g with
  | h k ih =>
    let c := g 0 1 0
    let a : Tri := fun t x y => g t x y - g 0 x y
    let b : Tri := fun _ x y => g 0 x y - basic k c 0 x y
    have pa : Grade k a := h.sub h.base
    have pb : Grade k b := h.base.sub (gradeBasic k c)
    have wa : Generated k a := by
      refine produced _ gradeT (by norm_num) (by decide) ?_ pa
        (dropT pa.toInvariant (fun _ _ => sub_self _)) ih
      intro r
      refine ⟨⟨r.t+1,r.u,r.v⟩,by simp only [Mode.degree]; omega,?_⟩
      intro t x y
      simp only [wave,pow_succ]
      ring
    have wb : Generated k b := by
      have l (t x : ℂ) : b t x 0 = 0 := by
        have q := h.scale x 0 1 0
        rw [mul_zero,mul_one] at q
        simp only [b,basic,mul_zero,sub_zero,zero_pow (by decide : 2 ≠ 0),add_zero,
          ← pow_mul,c,q,sub_self]
      refine produced _ gradeV (by norm_num [delta]) (by decide) ?_ pb
        (dropV pb.toInvariant l) ih
      intro r
      refine ⟨⟨r.t,r.u,r.v+1⟩,by simp only [Mode.degree]; omega,?_⟩
      intro t x y
      simp only [wave,pow_succ,delta]
      ring
    intro P z add mon
    have v : P (basic k c) := by
      unfold basic
      simpa only [wave,pow_zero,one_mul,mul_one] using
        mon ⟨0,k,0⟩ (by simp [Mode.degree]) c
    have e : g = fun t x y => a t x y + (b t x y + basic k c t x y) := by
      funext t x y
      simp only [a,b,basic,sub_add_cancel]
    rw [e]
    exact add _ _ (wa _ z add mon) (add _ _ (wb _ z add mon) v)

#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.Grade.generated
end Probe

end
end TasakaFour.EvenRows.Graph.EdgeOrder
