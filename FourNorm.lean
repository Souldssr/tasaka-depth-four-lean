import FourEdge

/-!
# Norm inequalities for the four-variable equations

The factors x²y²z²w² are kept throughout. In particular the four
simultaneous substitutions in the mixed relation cost at most
4 ‖x-z‖² ‖y-w‖² times the supremum on the distinguished boundary.
-/
namespace TasakaFour
noncomputable section
open Finset Metric
variable {n : ℕ} {f : Form} {M : ℝ}

def InDisk (x : ℂ) := ‖x‖ ≤ 1

theorem InDisk.sq {x : ℂ} (h : InDisk x) : ‖x‖^2 ≤ 1 := by
  simpa using pow_le_pow_left₀ (norm_nonneg x) (show ‖x‖ ≤ 1 from h) 2

theorem inDisk_of_sq {x : ℂ} (h : ‖x‖^2 ≤ 1) : InDisk x :=
  le_of_sq_le_sq (by simpa using h) zero_le_one

def Major (f : Form) (M : ℝ) : Prop := ∀ x y z w,
  InDisk x → InDisk y → InDisk z → InDisk w →
    ‖f x y z w‖ ≤ ‖x‖^2 * ‖y‖^2 * ‖z‖^2 * ‖w‖^2 * M

def stripped (r : Rows n) : Form := fun x y z w =>
  ∑ i, (r i : ℂ) * (z^i.a * (x^i.b * (y^i.c * w^i.d)))

theorem edge_factor (r : Rows n) (x y z w : ℂ) :
    edge r x y z w = x^2*y^2*z^2*w^2 * stripped r (x^2) (y^2) (z^2) (w^2) := by
  rw [edge,form,stripped,mul_sum]
  apply sum_congr rfl
  intro i _
  simp only [BrownThree.powE,pow_mul,pow_succ]
  ring

theorem edge_norm (r : Rows n) (x y z w : ℂ) :
    ‖edge r x y z w‖ = ‖x‖^2*‖y‖^2*‖z‖^2*‖w‖^2 *
      ‖stripped r (x^2) (y^2) (z^2) (w^2)‖ := by
  simp only [edge_factor,norm_mul,norm_pow]

open BrownThree in
theorem edge_poly (r : Rows n) :
    BrownThree.Poly (fun a => edge r (a 0) (a 1) (a 2) (a 3)) := by
    suffices ∀ s : Finset (Quad n), Poly (fun a => ∑ i ∈ s, (r i : ℂ) *
        (powE i.a (a 2) * (powE i.b (a 0) * (powE i.c (a 1) * powE i.d (a 3)))))
        from this univ
    intro s
    induction s using Finset.induction_on with
    | empty => simpa only [sum_empty] using Poly.cn 0
    | @insert u s h ih =>
      simp only [sum_insert h]
      exact ((Poly.cn _).mul (((Poly.var 2).pow _).mul (((Poly.var 0).pow _).mul
        (((Poly.var 1).pow _).mul ((Poly.var 3).pow _))))).add ih

theorem edge_unit_ext {r : Rows n}
    (h : ∀ x y z w, ‖x‖ = 1 → ‖y‖ = 1 → ‖z‖ = 1 → ‖w‖ = 1 → edge r x y z w = 0)
    (x y z w : ℂ) : edge r x y z w = 0 := by
  apply (edge_poly r).unit_ext _ ![x,y,z,w]
  exact fun _ hd => h _ _ _ _ (hd 0) (hd 1) (hd 2) (hd 3)

private theorem disk {g : ℂ → ℂ} (hd : Differentiable ℂ g)
    (hb : ∀ z : ℂ, ‖z‖ = 1 → ‖g z‖ ≤ M) (t : ℂ) (ht : InDisk t) : ‖g t‖ ≤ M := by
  apply Complex.norm_le_of_forall_mem_frontier_norm_le
    (isBounded_closedBall (x := (0:ℂ)) (r := 1)) hd.diffContOnCl
  · rw [frontier_closedBall _ one_ne_zero]
    intro z hz
    exact hb z (by simpa only [mem_sphere,dist_zero_right] using hz)
  · exact subset_closure (by simpa only [mem_closedBall,dist_zero_right,InDisk] using ht)

theorem major_of_unit {r : Rows n}
    (h : ∀ x y z w, ‖x‖ = 1 → ‖y‖ = 1 → ‖z‖ = 1 → ‖w‖ = 1 → ‖edge r x y z w‖ ≤ M) :
    Major (edge r) M := by
  intro x y z w hx hy hz hw
  rw [edge_norm]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  refine disk (g:=fun a => stripped r (a^2) (y^2) (z^2) (w^2))
    (by unfold stripped; fun_prop) ?_ x hx
  intro a ha
  refine disk (g:=fun b => stripped r (a^2) (b^2) (z^2) (w^2))
    (by unfold stripped; fun_prop) ?_ y hy
  intro b hb
  refine disk (g:=fun c => stripped r (a^2) (b^2) (c^2) (w^2))
    (by unfold stripped; fun_prop) ?_ z hz
  intro c hc
  refine disk (g:=fun d => stripped r (a^2) (b^2) (c^2) (d^2))
    (by unfold stripped; fun_prop) ?_ w hw
  intro d hd
  simpa only [edge_norm,ha,hb,hc,hd,one_pow,one_mul] using h a b c d ha hb hc hd

theorem Major.nonneg (h : Major f M) : 0 ≤ M := by
  have h1 : InDisk 1 := (norm_one (α:=ℂ)).le
  have g := h 1 1 1 1 h1 h1 h1 h1
  simp only [norm_one,one_pow,one_mul] at g
  exact (norm_nonneg _).trans g

theorem Major.first (h : Major f M) {x y z w : ℂ}
    (hx : InDisk x) (hy : InDisk y) (hz : InDisk z) (hw : InDisk w) :
    ‖f x y z w‖ ≤ ‖x‖^2*M := by
  have hM := h.nonneg
  refine (h x y z w hx hy hz hw).trans ?_
  have ay := hy.sq
  have az := hz.sq
  have aw := hw.sq
  exact le_trans (b := ‖x‖^2*1*1*1*M) (by gcongr) (by simp)

namespace Equations

theorem neg₂ (h : Equations f) (x y z w : ℂ) : f x (-y) z w = f x y z w := by
  have e := h.skew (-y) x z w
  rw [h.neg] at e
  linear_combination e - h.skew y x z w

theorem neg₄ (h : Equations f) (x y z w : ℂ) : f x y z (-w) = f x y z w := by
  rw [h.sym,h.neg₃,h.sym]

theorem norm_swap (h : Equations f) (x y z w : ℂ) : ‖f x y z w‖ = ‖f y x z w‖ := by
  rw [eq_neg_of_add_eq_zero_left (h.skew x y z w),norm_neg]

theorem norm_div (h : Equations f) (x y z w : ℂ) :
    ‖f x y z w‖ ≤ ‖f x z y w‖ + ‖f x w y z‖ := by
  have e : f x y z w = -(f x z y w + f x w y z) := by
    linear_combination h.div x y z w
  rw [e,norm_neg]
  exact norm_add_le _ _

theorem norm_single (h : Equations f) (x y z w : ℂ) :
    ‖f x y z w‖ ≤ ‖f (x-y) y z w‖ + ‖f x (x-y) z w‖ := by
  rw [h.single x y z w]
  exact norm_add_le _ _

theorem norm_rev (h : Equations f) (x y z w : ℂ) :
    ‖f x y z w‖ ≤ ‖f (y-x) y z w‖ + ‖f x (y-x) z w‖ := by
  rw [← neg_sub x y,h.neg,h.neg₂]
  exact h.norm_single _ _ _ _

theorem norm_plus (h : Equations f) (x y z w : ℂ) :
    ‖f x y z w‖ ≤ ‖f (x+y) y z w‖ + ‖f x (x+y) z w‖ := by
  simpa only [sub_neg_eq_add,h.neg₂] using h.norm_single x (-y) z w

private theorem eight {A B C D E F G H I : ℂ}
    (e : A - B - C - (D - E - F) - (G - H - I) = 0) :
    ‖A‖ ≤ ‖B‖ + ‖C‖ + ‖D‖ + ‖G‖ + (‖E‖ + ‖F‖ + ‖H‖ + ‖I‖) := by
  have eq : A = (B + C + D + G) - (E + F + H + I) := by linear_combination e
  rw [eq]
  refine (norm_sub_le _ _).trans (add_le_add ?_ ?_) <;>
    exact (norm_add_le _ _).trans (add_le_add
      ((norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)) le_rfl)

theorem norm_cross (h : Equations f) (hm : Major f M) {x y z w : ℂ}
    (hx : InDisk x) (hy : InDisk y) (hz : InDisk z) (hw : InDisk w)
    (hu : InDisk (x-z)) (hv : InDisk (y-w)) :
    ‖f x y z w‖ ≤ ‖f x (y-w) z w‖ + ‖f x y z (y-w)‖ +
      ‖f (x-z) y z w‖ + ‖f x y (x-z) w‖ + 4*‖x-z‖^2*‖y-w‖^2*M := by
  have m := hm.nonneg
  have a := hm (x-z) (y-w) z w hu hv hz hw
  have b := hm (x-z) y z (y-w) hu hy hz hv
  have c := hm x (y-w) (x-z) w hx hv hu hw
  have d := hm x y (x-z) (y-w) hx hy hu hv
  have ax := hx.sq
  have ay := hy.sq
  have az := hz.sq
  have aw := hw.sq
  have au : ‖x-z‖^2*‖y-w‖^2*‖z‖^2*‖w‖^2*M ≤ ‖x-z‖^2*‖y-w‖^2*1*1*M := by gcongr
  have bu : ‖x-z‖^2*‖y‖^2*‖z‖^2*‖y-w‖^2*M ≤ ‖x-z‖^2*1*1*‖y-w‖^2*M := by gcongr
  have cu : ‖x‖^2*‖y-w‖^2*‖x-z‖^2*‖w‖^2*M ≤ 1*‖y-w‖^2*‖x-z‖^2*1*M := by gcongr
  have du : ‖x‖^2*‖y‖^2*‖x-z‖^2*‖y-w‖^2*M ≤ 1*1*‖x-z‖^2*‖y-w‖^2*M := by gcongr
  have e := h.cross x y z w
  unfold L at e
  exact (eight e).trans (add_le_add le_rfl (by linarith only [a,b,c,d,au,bu,cu,du]))

end Equations
end
end TasakaFour
