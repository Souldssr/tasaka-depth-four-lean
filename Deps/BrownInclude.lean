import BrownLower

/- The commutator with a period relation lies in the unprojected kernel.
   The order of the last two entries in the third summand is essential. -/
namespace BrownThree
noncomputable section
open Finset
variable {n : ℕ}

theorem encode_back (r : Coeff n) (x y z : ℂ) :
    encode n (r ∘ back n) x y z = encode n r x z y := by
  rw [encode,combine_eval,combine_eval,← (back n).sum_comp
    (fun u => (r u : ℂ) * mon u x z y)]
  apply sum_congr rfl
  intro u _
  change (r (back n u) : ℂ) * (powE u.a x * (powE u.b y * powE u.c z)) =
    (r (back n u) : ℂ) * (powE u.a x * (powE u.c z * powE u.b y))
  ring

theorem encode_move (r : Coeff n) (x y z : ℂ) :
    encode n (move n r) x y z = encode n r z x y := by
  rw [encode,combine_eval,combine_eval,← (rotate n).sum_comp
    (fun u => (move n r u : ℂ) * mon u x y z)]
  apply sum_congr rfl
  intro u _
  change (r u : ℂ) * (powE u.b x * (powE u.c y * powE u.a z)) =
    (r u : ℂ) * (powE u.a z * (powE u.b x * powE u.c y))
  ring

theorem vp_skew (n : ℕ) : vp n ≤ skewTail n := by
  intro r hr
  have e : r ∘ back n = -r := by
    apply encode_inj
    rw [map_neg]
    funext x y z
    rw [encode_back]
    exact eq_neg_of_add_eq_zero_left (skew_of_vp hr x z y)
  exact (skewTail_iff r).mpr (congrFun e)

private def residual (x y z : ℂ) (u : Idx n) :=
  three u.b u.c u.a x y z - (powE u.a z * two u.b u.c x y +
    powE u.a x * two u.b u.c (y-x) (z-x) + powE u.a z * two u.b u.c (y-z) (x-z))

private theorem residual_back (x y z : ℂ) (u : Idx n) :
    residual x y z (back n u) = residual x y z u := by
  have t := outer_insert u.a u.b u.c x y z
  unfold insertTwo iharaTwo at t
  simp only [residual,back,Equiv.coe_fn_mk]
  linear_combination -t

theorem full_move {r : Coeff n} (hr : r ∈ skewTail n) (x y z : ℂ) :
    full n (move n r) x y z = pair n r z x y + pair n r x (y-x) (z-x) +
      pair n r z (y-z) (x-z) := by
  have h := (back n).sum_comp (fun u => (r u : ℂ) * residual x y z u)
  simp only [residual_back,(skewTail_iff r).mp hr,Rat.cast_neg,neg_mul,sum_neg_distrib] at h
  have t : ∑ u, (r u : ℂ) * residual x y z u = 0 := by linear_combination -h/2
  rw [full,combine_eval,← (rotate n).sum_comp (fun u => (move n r u : ℂ) * row u x y z)]
  apply sub_eq_zero.mp
  simp only [pair,combine_eval,← sum_add_distrib,← sum_sub_distrib]
  rw [← t]
  apply sum_congr rfl
  intro u _
  change (r u : ℂ) * three u.b u.c u.a x y z - _ = _
  unfold residual pairRow
  ring

theorem pv_full (p : vp n) : full n (move n p.val) = 0 := by
  funext x y z
  rw [full_move (vp_skew _ p.property),show pair n p.val = 0 from p.property]
  simp

theorem bracket_lie (p : vp n) : bracket n p ∈ lie n := by
  have a := (skewTail_iff p.val).mp (vp_skew _ p.property)
  have t : bracket n p = commutator n ((2:ℚ)⁻¹ • p.val) := by
    rw [map_smul]
    funext u
    have e : p.val (mirror n u) = -p.val ((rotate n).symm u) := a ((rotate n).symm u)
    change p.val u - p.val ((rotate n).symm u) =
      (2:ℚ)⁻¹ * (p.val u - p.val (back n u) - p.val ((rotate n).symm u) + p.val (mirror n u))
    rw [a,e]
    ring
  rw [lie_eq_range,t]
  exact ⟨_,rfl⟩

theorem bracket_in_inner (n : ℕ) : LinearMap.range (bracket n) ≤ inner n := by
  rintro _ ⟨p,rfl⟩
  refine ⟨?_,bracket_lie p⟩
  change full n (bracket n p) = 0
  rw [bracket_apply,map_sub,show full n p.val = 0 from full_vp n p.property,pv_full,sub_self]

end
end BrownThree
