import FourSector

/-!
# Applying the short-chord bound to the polynomial in one slot

The search only selects a proof. All bounds below follow from the
polynomial, the ordinary norm inequalities and the certified arcs.
-/
namespace TasakaFour
noncomputable section
open Finset
variable {n : ℕ} {r : Rows n} {x y z w : ℂ}

theorem edge_congr {a b c d : ℂ} (r : Rows n)
    (hx : x^2 = a^2) (hy : y^2 = b^2) (hz : z^2 = c^2) (hw : w^2 = d^2) :
    edge r x y z w = edge r a b c d := by
  rw [edge_factor,edge_factor,hx,hy,hz,hw]

open Polynomial in
def SlicePoly (g : ℂ → ℂ) : Prop :=
  ∀ c : ℂ, ∃ p : ℂ[X], ∀ z, g (c*z) = z^2 * p.eval (z^2)

theorem SlicePoly.eq {g : ℂ → ℂ} (h : SlicePoly g) {x y : ℂ} (e : x^2 = y^2) :
    g x = g y := by
  obtain ⟨p,hp⟩ := h 1
  simp only [one_mul] at hp
  rw [hp,hp,e]

open Polynomial BrownThree in
private theorem slice_sum {g : ℂ → ℂ} (p : Rows n)
    (a : Quad n → ℂ) (k : Quad n → ℕ)
    (hg : ∀ x, g x = ∑ u, (p u:ℂ) * a u * powE (k u) x) : SlicePoly g := by
  intro c
  refine ⟨∑ u, C ((p u:ℂ) * a u * powE (k u) c) * Polynomial.X^(k u),?_⟩
  intro z
  rw [hg,eval_finsetSum,mul_sum]
  apply sum_congr rfl
  intro u _
  rw [eval_mul,eval_C,eval_pow,eval_X,powE,powE,mul_pow,pow_mul z,pow_succ]
  ring

open BrownThree in
theorem edge_slice₁ (r : Rows n) (y z w : ℂ) : SlicePoly (fun x => edge r x y z w) := by
  refine slice_sum r (fun u => powE u.a z * (powE u.c y * powE u.d w)) Quad.b ?_
  intro x
  unfold edge form
  apply sum_congr rfl
  intro u _
  ring

open BrownThree in
theorem edge_slice₂ (r : Rows n) (x z w : ℂ) : SlicePoly (fun y => edge r x y z w) := by
  refine slice_sum r (fun u => powE u.a z * (powE u.b x * powE u.d w)) Quad.c ?_
  intro y
  unfold edge form
  apply sum_congr rfl
  intro u _
  ring

open BrownThree in
theorem edge_slice₃ (r : Rows n) (x y w : ℂ) : SlicePoly (fun z => edge r x y z w) := by
  refine slice_sum r (fun u => powE u.b x * (powE u.c y * powE u.d w)) Quad.a ?_
  intro z
  unfold edge form
  apply sum_congr rfl
  intro u _
  ring

namespace Finite
variable {i j k l : ℕ} {t M : ℝ} {u : ℂ}

theorem wt_le (i j k l : ℕ) : wt i j k l ≤ 4096 :=
  (Nat.mod_lt _ (by decide : (0:ℕ) < 4096)).le

theorem unit_pos : (0:ℝ) < unit := by norm_num [unit]

def price (M : ℝ) (a : ℕ) := M/unit * a

theorem price_add (M : ℝ) (a b : ℕ) : price M (a+b) = price M a + price M b := by
  simp only [price,Nat.cast_add,mul_add]

theorem price_mono (h : 0 < M) {a b : ℕ} (hab : a ≤ b) :
    price M a ≤ price M b := by
  exact mul_le_mul_of_nonneg_left (by exact_mod_cast hab) (div_pos h unit_pos).le

theorem lo_le (h : 0 < M) (a : ℕ) : price M (lo a) ≤ M*q^a := by
  have e := cast_floor (unit * 127^a) (128^a)
  change (lo a:ℝ) * ((128^a:ℕ):ℝ) ≤ ((unit * 127^a : ℕ):ℝ) at e
  push_cast at e
  have v : (lo a:ℝ) ≤ (unit:ℝ)*q^a := by
    rw [q,div_pow,← mul_div_assoc,le_div_iff₀ (by positivity)]
    exact e
  refine (mul_le_mul_of_nonneg_left v (div_pos h unit_pos).le).trans_eq ?_
  rw [← mul_assoc,div_mul_cancel₀ _ unit_pos.ne']

theorem le_hi (h : 0 < M) (a : ℕ) : M*q^a ≤ price M (hi a) := by
  have e := cast_ceil (unit * 127^a) (128^a) (by positivity)
  change ((unit*127^a:ℕ):ℝ) ≤ ((lo a:ℝ)+1) * ((128^a:ℕ):ℝ) at e
  push_cast at e
  have v : (unit:ℝ)*q^a ≤ (hi a:ℝ) := by
    rw [q,div_pow,← mul_div_assoc,div_le_iff₀ (by positivity),hi,Nat.cast_add,Nat.cast_one]
    exact e
  refine le_trans ?_ (mul_le_mul_of_nonneg_left v (div_pos h unit_pos).le)
  rw [← mul_assoc,div_mul_cancel₀ _ unit_pos.ne']

/-- A homogeneous upper bound over the full torus. -/
def Envelope (r : Rows n) (M : ℝ) : Prop :=
  ∀ (t : ℝ) (i j k l : ℕ) (x y z w : ℂ),
    Cell t i x → Cell t j y → Cell t k z → Cell t l w →
    ‖edge r x y z w‖ ≤ M*q^(wt i j k l)

theorem Envelope.major (e : Envelope r M) (h : 0 < M) : Major (edge r) M := by
  apply major_of_unit
  intro x y z w hx hy hz hw
  obtain ⟨i,hi⟩ := Cell.cover hx
  obtain ⟨j,hj⟩ := Cell.cover hy
  obtain ⟨k,hk⟩ := Cell.cover hz
  obtain ⟨l,hl⟩ := Cell.cover hw
  exact (e _ _ _ _ _ _ _ _ _ hi hj hk hl).trans (mul_le_of_le_one_right h.le (q_le _))

theorem Envelope.basic (e : Envelope r M) (h : 0 < M)
    (hx : Cell t i x) (hy : Cell t j y) (hz : Cell t k z) (hw : Cell t l w) :
    ‖edge r x y z w‖ ≤ price M (Finite.w i j k l) :=
  (e _ _ _ _ _ _ _ _ _ hx hy hz hw).trans (le_hi h _)

theorem Reach.estimate (p : Reach t i j u) (h : 0 < M)
    {g : ℂ → ℂ} (hg : SlicePoly g) (v : ℕ → ℕ) (hv : ∀ m < 60, v m ≤ 4096)
    (hb : ∀ (m : ℕ), m < 60 → ∀ z, Cell t (plus i m) z → ‖g z‖ ≤ M*q^(v m)) :
    ‖g u‖ ≤ price M (hi (hit (rel i j) v)) := by
  obtain ⟨he,a,b,ha,hy,hd,hu⟩ := p
  rw [hg.eq hu]
  exact le_trans (short_hit (g:=fun z => g (turn (t+i)*z)) h
    (hg _) hv (fun m hm y ht => hb m hm _ (turn_cell t i m ht))
      (rel_lt i j) he ha hy hd) (le_hi h _)

theorem Envelope.pair (e : Envelope r M) (h : 0 < M) (eq : Equations (edge r))
    (hx : Cell t i x) (hy : Cell t j y) (hz : Cell t k z) (hw : Cell t l w)
    (s : Link t i j x y) :
    ‖edge r x y z w‖ ≤ price M (Finite.pair i j k l) := by
  obtain ⟨a,b,ea,eb,p,q'⟩ := s
  have u := p.estimate h (edge_slice₂ r x z w) (fun m => wt i (plus i m) k l)
    (fun _ _ => wt_le _ _ _ _)
    (fun _ _ _ ht => e _ _ _ _ _ _ _ _ _ hx ht hz hw)
  have v := q'.estimate h (edge_slice₂ r y z w) (fun m => wt j (plus j m) k l)
    (fun _ _ => wt_le _ _ _ _)
    (fun _ _ _ ht => e _ _ _ _ _ _ _ _ _ hy ht hz hw)
  have t := eq.norm_single a b z w
  rw [edge_congr r ea eb rfl rfl, edge_congr r rfl eb rfl rfl,
    edge_congr r ea rfl rfl rfl,eq.norm_swap (a-b) y] at t
  rw [Finite.pair,price_add,add_comm]
  exact t.trans (add_le_add v u)

theorem Envelope.across (e : Envelope r M) (h : 0 < M)
    (hx : Cell t i x) (hy : Cell t j y) (hz : Cell t k z) (hw : Cell t l w)
    (p : Reach t i k u) (q' : Reach t k i u) :
    ‖edge r x y u w‖ + ‖edge r u y z w‖ ≤ price M (Finite.across i j k l) := by
  rw [Finite.across,price_add]
  exact add_le_add
    (p.estimate h (edge_slice₃ r x y w) (fun m => wt i j (plus i m) l)
      (fun _ _ => wt_le _ _ _ _) (fun _ _ _ ht => e _ _ _ _ _ _ _ _ _ hx hy ht hw))
    (q'.estimate h (edge_slice₁ r y z w) (fun m => wt (plus k m) j k l)
      (fun _ _ => wt_le _ _ _ _) (fun _ _ _ ht => e _ _ _ _ _ _ _ _ _ ht hy hz hw))

private theorem product_price (h : 0 < M) {v : ℂ} (p : Reach t i k u) (s : Reach t j l v) :
    4*‖u‖^2*‖v‖^2*M ≤ price M (4*hi (radiusExponent (rel i k) + radiusExponent (rel j l))) := by
  let a := radiusExponent (rel i k)
  let b := radiusExponent (rel j l)
  have m : ‖u‖^2*‖v‖^2 ≤ q^(a+b) := by
    rw [pow_add]
    exact mul_le_mul p.radius s.radius (sq_nonneg _) (pow_nonneg q_pos.le _)
  change _ ≤ price M (4*hi (a+b))
  have e : price M (4*hi (a+b)) = 4*price M (hi (a+b)) := by
    simp only [price,Nat.cast_mul,Nat.cast_ofNat]
    ring
  rw [e]
  linarith only [mul_le_mul_of_nonneg_left m h.le,le_hi h (a+b)]

theorem Envelope.cross (e : Envelope r M) (h : 0 < M) (eq : Equations (edge r))
    (hx : Cell t i x) (hy : Cell t j y) (hz : Cell t k z) (hw : Cell t l w)
    (s : Link t i k x z) (v : Link t j l y w) :
    ‖edge r x y z w‖ ≤ price M (crossCost i j k l) := by
  obtain ⟨a,c,ea,ec,p,p'⟩ := s
  obtain ⟨b,d,eb,ed,r₁,r₂⟩ := v
  have ha : InDisk a := (norm_of_sq ea).le.trans hx.disk
  have hb : InDisk b := (norm_of_sq eb).le.trans hy.disk
  have hc : InDisk c := (norm_of_sq ec).le.trans hz.disk
  have hd : InDisk d := (norm_of_sq ed).le.trans hw.disk
  have f := eq.norm_cross (e.major h) ha hb hc hd p.disk r₁.disk
  rw [edge_congr r ea eb ec ed,edge_congr r ea rfl ec ed,
    edge_congr r ea eb ec rfl,edge_congr r rfl eb ec ed,
    edge_congr r ea eb rfl ed] at f
  have g := e.across h hy hx hw hz r₁ r₂
  rw [eq.norm_swap y x,eq.sym x y (b-d) z,eq.norm_swap (b-d) x,eq.sym x (b-d) w z] at g
  rw [crossCost,price_add,price_add]
  linarith only [f,g,e.across h hx hy hz hw p p',product_price h p r₁]

end Finite
end
end TasakaFour
