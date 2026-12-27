import BrownRank
import BrownArrange
import Mathlib.Analysis.Complex.AbsMax

/- A tensor has a factor x²y²z². Apply the one-variable maximum modulus
   principle three times to the polynomial that remains. -/
namespace BrownThree
noncomputable section
open Metric Finset
variable {n : ℕ}

private theorem disk {g : ℂ → ℂ} (hd : Differentiable ℂ g) {M : ℝ}
    (hb : ∀ z : ℂ, ‖z‖ = 1 → ‖g z‖ ≤ M) (t : ℂ) (ht : ‖t‖ ≤ 1) : ‖g t‖ ≤ M := by
  apply Complex.norm_le_of_forall_mem_frontier_norm_le
    (isBounded_closedBall (x := (0:ℂ)) (r := 1)) hd.diffContOnCl
  · rw [frontier_closedBall _ one_ne_zero]
    intro z hz
    exact hb z (by simpa only [mem_sphere,dist_zero_right] using hz)
  · exact subset_closure (by simpa only [mem_closedBall,dist_zero_right] using ht)

def strip (r : Coeff n) : Tri := fun x y z =>
  ∑ u : Idx n, (r u : ℂ) * (x^(2*u.a) * (y^(2*u.b)*z^(2*u.c)))

theorem encode_strip (r : Coeff n) (x y z : ℂ) :
    ‖encode n r x y z‖ = ‖x‖^2 * ‖y‖^2 * ‖z‖^2 * ‖strip r x y z‖ := by
  have eq : encode n r x y z = x^2 * y^2 * z^2 * strip r x y z := by
    rw [encode,combine_eval,strip,mul_sum]
    apply sum_congr rfl
    intro u _
    simp only [mon,powE,Nat.mul_add,mul_one,pow_add]
    ring
  simp only [eq,norm_mul,norm_pow]

private theorem strip_bound (r : Coeff n) {M : ℝ}
    (hm : ∀ x y z, Unit3 x y z → ‖strip r x y z‖ ≤ M)
    {x y z : ℂ} (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) (hz : ‖z‖ ≤ 1) :
    ‖strip r x y z‖ ≤ M := by
  refine disk (g := fun a => strip r a y z) (by unfold strip; fun_prop) ?_ x hx
  intro a ha
  refine disk (g := fun b => strip r a b z) (by unfold strip; fun_prop) ?_ y hy
  intro b hb
  refine disk (g := fun c => strip r a b c) (by unfold strip; fun_prop) ?_ z hz
  intro c hc
  exact hm a b c ⟨ha,hb,hc⟩

def Major (f : Tri) (M : ℝ) : Prop :=
  ∀ x y z : ℂ, ‖x‖ ≤ 1 → ‖y‖ ≤ 1 → ‖z‖ ≤ 1 →
    ‖f x y z‖ ≤ ‖x‖^2 * ‖y‖^2 * ‖z‖^2 * M

theorem encode_peak (r : Coeff n) :
    ∃ x y z, Unit3 x y z ∧ Major (encode n r) ‖encode n r x y z‖ := by
  let K := sphere (0:ℂ) 1
  let F : ℂ × ℂ × ℂ → ℝ := fun t => ‖strip r t.1 t.2.1 t.2.2‖
  have hf : Continuous F := by unfold F strip; fun_prop
  have hc : IsCompact K := isCompact_sphere _ _
  have he : (K ×ˢ K ×ˢ K).Nonempty :=
    ⟨(1,1,1),by simp [K]⟩
  obtain ⟨⟨x,y,z⟩,hx,hm⟩ := (hc.prod (hc.prod hc)).exists_isMaxOn he hf.continuousOn
  have hu : Unit3 x y z := by
    simpa only [K,Set.mem_prod,mem_sphere,dist_zero_right,Unit3] using hx
  refine ⟨x,y,z,hu,?_⟩
  intro a b c ha hb hcz
  rw [encode_strip,encode_strip r x y z,hu.1,hu.2.1,hu.2.2]
  simp only [one_pow,one_mul]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  refine strip_bound r ?_ ha hb hcz
  intro u v w hw
  apply hm (a := (u,v,w))
  simpa only [K,Set.mem_prod,mem_sphere,dist_zero_right,Unit3] using hw

theorem encode_poly3 (r : Coeff n) : Poly3 (encode n r) := by
  intro x y z hx hy hz
  suffices ∀ s : Finset (Idx n), Poly (fun a =>
      ∑ u ∈ s, (r u : ℂ) * mon u (x a) (y a) (z a)) from this univ
  intro s
  induction s using Finset.induction_on with
  | empty => simpa only [sum_empty] using Poly.cn 0
  | @insert u s h ih =>
    simp only [sum_insert h]
    exact ((Poly.cn _).mul ((hx.pow _).mul ((hy.pow _).mul (hz.pow _)))).add ih

theorem encode_zero_of_major {r : Coeff n} (h : Major (encode n r) 0) : r = 0 := by
  apply encode_inj
  rw [map_zero]
  funext x y z
  have hf : Poly (fun d => encode n r (d 0) (d 1) (d 2)) :=
    encode_poly3 r _ _ _ (Poly.var 0) (Poly.var 1) (Poly.var 2)
  refine hf.unit_ext ?_ ![x,y,z,0]
  intro d hd
  have t := h (d 0) (d 1) (d 2) (hd 0).le (hd 1).le (hd 2).le
  rw [mul_zero,norm_le_zero_iff] at t
  exact t

end
end BrownThree
