import BrownDetect

/- The homogeneous polynomials in three squares, including zero powers.
   Front symmetry and total symmetry are rational subspaces. -/
namespace BrownThree
noncomputable section
open Finset
variable {d : ℕ}

def invariant (e : Idx d ≃ Idx d) : Submodule ℚ (Coeff d) where
  carrier := { r | ∀ u, r u = r (e u) }
  zero_mem' _ := rfl
  add_mem' := by
    intro r s hr hs u
    change r u + s u = r (e u) + s (e u)
    rw [hr u,hs u]
  smul_mem' := by
    intro c r hr u
    change c * r u = c * r (e u)
    rw [hr u]

def front (d : ℕ) := invariant (exchange d)
def symmetric (d : ℕ) := front d ⊓ invariant (back d)

def ev0 (d : ℕ) : Coeff d →ₗ[ℚ] Q3 where
  toFun r x y z := ∑ u, r u * (x^(2*u.a) * (y^(2*u.b) * z^(2*u.c)))
  map_add' _ _ := by
    funext x y z
    simp only [Pi.add_apply,add_mul,sum_add_distrib]
  map_smul' _ _ := by
    funext x y z
    simp only [RingHom.id_apply,Pi.smul_apply,smul_eq_mul,mul_sum,mul_assoc]

theorem ev0_apply (r : Coeff d) (x y z : ℚ) :
    ev0 d r x y z = ∑ u, r u * (x^(2*u.a) * (y^(2*u.b) * z^(2*u.c))) := rfl

theorem ev0_H (r : Coeff d) : H (2*d) (ev0 d r) :=
  H.sum univ (fun u x y z => r u * (x^(2*u.a) * (y^(2*u.b) * z^(2*u.c))))
    (fun u _ => H.atom _ _ _ _ (by have := u.total; omega))

open Polynomial in
theorem ev0_inj : Function.Injective (ev0 d) := by
  suffices ∀ r : Coeff d, ev0 d r = 0 → r = 0 by
    intro r s h
    exact sub_eq_zero.mp (this (r-s) (by rw [map_sub,h,sub_self]))
  intro r h
  have hp : (∑ u, C (r u) * X^(2*slot u) : ℚ[X]) = 0 := by
    apply Polynomial.funext
    intro t
    have hh := congrFun (congrFun (congrFun h t) (t^(d+1))) 1
    simp only [ev0_apply,Pi.zero_apply,one_pow,mul_one] at hh
    simpa only [eval_finsetSum,eval_mul,eval_C,eval_pow,eval_X,eval_zero,slot,mul_add,
      show ∀ b, 2*((d+1)*b)=(d+1)*(2*b) by intro b; ring,pow_add,pow_mul t (d+1)] using hh
  funext u
  have e := congrArg (fun p : ℚ[X] => p.coeff (2*slot u)) hp
  have eq (v : Idx d) : 2*slot u=2*slot v ↔ u=v := by
    rw [← (show slot u = slot v ↔ u=v from slot_inj.eq_iff)]
    omega
  change r u = 0
  simpa only [finsetSum_coeff,coeff_C_mul_X_pow,eq,coeff_zero,
    sum_ite_eq,mem_univ,ite_true] using e

theorem ev0_exchange (r : Coeff d) (x y z : ℚ) :
    ev0 d (r ∘ exchange d) x y z = ev0 d r y x z := by
  rw [ev0_apply,ev0_apply,← (exchange d).sum_comp
    (fun u => r u * (y^(2*u.a) * (x^(2*u.b)*z^(2*u.c))))]
  apply sum_congr rfl
  intro u _
  change r (exchange d u) * (x^(2*u.a) * (y^(2*u.b) * z^(2*u.c))) =
    r (exchange d u) * (y^(2*u.b) * (x^(2*u.a) * z^(2*u.c)))
  ring

theorem ev0_back (r : Coeff d) (x y z : ℚ) :
    ev0 d (r ∘ back d) x y z = ev0 d r x z y := by
  rw [ev0_apply,ev0_apply,← (back d).sum_comp
    (fun u => r u * (x^(2*u.a) * (z^(2*u.b)*y^(2*u.c))))]
  apply sum_congr rfl
  intro u _
  change r (back d u) * (x^(2*u.a) * (y^(2*u.b) * z^(2*u.c))) =
    r (back d u) * (x^(2*u.a) * (z^(2*u.c) * y^(2*u.b)))
  ring

theorem ev0_front {r : Coeff d} (hr : r ∈ front d) : Front (ev0 d r) := by
  constructor
  · intro x y z; simp only [ev0_apply,pow_mul,neg_sq]
  · intro x y z; simp only [ev0_apply,pow_mul,neg_sq]
  · intro x y z; simp only [ev0_apply,pow_mul,neg_sq]
  · intro x y z
    rw [← ev0_exchange,show r ∘ exchange d = r from (funext hr).symm]

theorem symmetric_of_ev0 {r : Coeff d} (h : Total (ev0 d r)) : r ∈ symmetric d := by
  have a : r = r ∘ exchange d := by
    apply ev0_inj
    funext x y z
    rw [ev0_exchange,h.exch]
  have b : r = r ∘ back d := by
    apply ev0_inj
    funext x y z
    rw [ev0_back,h.last]
  exact ⟨congrFun a,congrFun b⟩

end
end BrownThree
