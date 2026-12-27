import FourEdgeForward

/-! # Exact recovery of all odd orders from the signed mean -/
namespace TasakaFour.EvenRows
noncomputable section
open Finset BrownThree
namespace Graph
variable {n : ℕ} {u : Quad n} {v : Rows n}
variable {K : ℕ → Bi}
namespace EdgeOrder
variable {F G : Box} {f g : Tri} {i j k m : ℕ}

theorem even_read (p : Regular G) (e : ∀ a x y z, F a x y z = a^k * G a x y z)
    (b : Even k) (w : Order (k+1) (signed F)) (x y z : ℂ) :
    panel (G 0) x y z = 0 := by
  have r : Regular (fun a x y z => fourSigns G a x y z + fourSigns G (-a) x y z) :=
    Poly.add p.signs (p.signs.subst (Poly.var 0).neg (.var 1) (.var 2) (.var 3))
  have e₁ : (fun a => signed F a x y z) =
      (fun a => a^k * (fourSigns G a x y z + fourSigns G (-a) x y z)) := by
    funext a
    rw [signed,fourSigns_mul e,fourSigns_mul e,b.neg_pow,mul_add]
  have s := w k (by omega) x y z
  have u := r.line var1 (cn1 x) (cn1 y) (cn1 z)
  have t := extract_shift u k 0
  rw [Nat.add_zero,extract_zero u,neg_zero] at t
  rw [e₁,t] at s
  change panel (G 0) x y z + panel (G 0) x y z = 0 at s
  linear_combination s / 2

theorem Correspondence.lift_order (u : Correspondence F) (b : Odd k)
    (w : Order k (signed F)) : Order k F := by
  have inc (i : ℕ) (t : i ≤ k) : Order i F := by
    induction i with
    | zero => exact fun j hj => by omega
    | succ i ih =>
      obtain ⟨G,p,e⟩ := (ih (by omega)).factor u.reg
      have z (x y z : ℂ) : G 0 x y z = 0 := by
        rcases Nat.even_or_odd i with h|h
        · exact panel_zero (p.slice 0) (u.at_zero p e) (even_read p e h (w.weaken t)) x y z
        have le : i+2 ≤ k := by
          obtain ⟨a,ha⟩ := h
          obtain ⟨c,hc⟩ := b
          omega
        exact (u.oddLayer p e h).forward_zero (odd_slope p e h (w.weaken le)) x y z
      obtain ⟨B,q,g⟩ := p.divide z
      exact order_of_factor q (fun _ _ _ _ => by rw [e,g,pow_succ,mul_assoc])
  exact inc k le_rfl

theorem order_signs (p : Regular F) (v : Order k F) : Order k (signed F) := by
  obtain ⟨G,q,h⟩ := v.factor p
  have r : Regular (fun a x y z =>
      fourSigns G a x y z + (-1:ℂ)^k * fourSigns G (-a) x y z) :=
    Poly.add q.signs ((Poly.cn ((-1:ℂ)^k)).mul
      (q.signs.subst (Poly.var 0).neg (.var 1) (.var 2) (.var 3)))
  apply order_of_factor r
  intro a x y z
  rw [signed,fourSigns_mul h,fourSigns_mul h,show (-a)^k=(-1:ℂ)^k*a^k by rw [← mul_pow,neg_one_mul]]
  ring

theorem Correspondence.odd_order (u : Correspondence F) (b : Odd k) :
    Order k (signed F) ↔ Order k F :=
  ⟨u.lift_order b,order_signs u.reg⟩

#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Correspondence.odd_order
end EdgeOrder
end Graph
end
end TasakaFour.EvenRows
