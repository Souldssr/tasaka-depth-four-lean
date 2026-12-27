import BrownDimension

/- Coordinate check of the comparison with (6.3), (6.4) and (7.10)
   of Brown's paper, including the reversal in the final insertion. -/
namespace BrownThree
noncomputable section
open Finset
variable {n : ℕ}

def back (n : ℕ) : Idx n ≃ Idx n where
  toFun u := ⟨u.a,u.c,u.b,by have := u.total; omega⟩
  invFun u := ⟨u.a,u.c,u.b,by have := u.total; omega⟩
  left_inv _ := rfl
  right_inv _ := rfl

def mirror (n : ℕ) : Idx n ≃ Idx n where
  toFun u := ⟨u.c,u.b,u.a,by have := u.total; omega⟩
  invFun u := ⟨u.c,u.b,u.a,by have := u.total; omega⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Linear extension of abc ↦ [a,[b,c]] = abc - acb - bca + cba. -/
def commutator (n : ℕ) : Coeff n →ₗ[ℚ] Coeff n where
  toFun r u := r u - r (back n u) - r ((rotate n).symm u) + r (mirror n u)
  map_add' _ _ := by funext u; simp only [Pi.add_apply]; ring
  map_smul' t r := by
    funext u
    simp only [RingHom.id_apply,Pi.smul_apply,smul_eq_mul,mul_sub,mul_add]

theorem commutator_fixed {r : Coeff n} (h : r ∈ lie n) :
    commutator n r = (3 : ℚ) • r := by
  have e : ∀ u : Idx n, r u + r (exchange n u) + r (rotate n u) = 0 :=
    fun u => congrFun (show delta n r = 0 from h) u
  funext u
  have a := e u
  have b : r (mirror n u) + r (rotate n u) + r (exchange n u) = 0 := e (mirror n u)
  have c : r (back n u) + r ((rotate n).symm u) + r (mirror n u) = 0 := e (back n u)
  change r u - r (back n u) - r ((rotate n).symm u) + r (mirror n u) = 3 * r u
  linear_combination 2*b - 2*a - c

theorem lie_eq_range (n : ℕ) : lie n = LinearMap.range (commutator n) := by
  apply le_antisymm
  · intro r h
    refine ⟨(3:ℚ)⁻¹ • r, ?_⟩
    rw [map_smul,commutator_fixed h,inv_smul_smul₀ (by norm_num : (3:ℚ) ≠ 0)]
  · rintro _ ⟨r,rfl⟩
    change delta n (commutator n r) = 0
    funext u
    change r u - r (back n u) - r ((rotate n).symm u) + r (mirror n u) +
      (r (exchange n u) - r (rotate n u) - r (mirror n u) + r ((rotate n).symm u)) +
      (r (rotate n u) - r (exchange n u) - r u + r (back n u)) = 0
    ring

def iharaTwo (j k : ℕ) : Bi := fun x y => two j k x y - two k j x y

def insertTwo (b : Bi) (i : ℕ) : Tri := fun x y z =>
  b x y * powE i z + b (y-x) (z-x) * powE i x + b (y-z) (x-z) * powE i z

def iharaThree (i j k : ℕ) : Tri := fun x y z =>
  insertOne i (iharaTwo j k) x y z - insertTwo (iharaTwo j k) i x y z

set_option maxHeartbeats 1500000 in
theorem outer_insert (i j k : ℕ) (x y z : ℂ) :
    three j k i x y z - three k j i x y z = insertTwo (iharaTwo j k) i x y z := by
  unfold three insertOne insertTwo iharaTwo two
  simp only [show y-x-(z-x) = y-z by ring,show y-z-(x-z) = y-x by ring,
    powE_swap _ x y,powE_swap _ x z]
  ring

theorem ihara_action (i j k : ℕ) (x y z : ℂ) :
    three i j k x y z - three i k j x y z - three j k i x y z + three k j i x y z =
      iharaThree i j k x y z := by
  rw [iharaThree,← outer_insert]
  unfold three insertOne iharaTwo
  ring

theorem full_commutator (r : Coeff n) :
    full n (commutator n r) = combine (fun u => iharaThree u.a u.b u.c) r := by
  funext x y z
  have reindex (e : Idx n ≃ Idx n) :
      (∑ u, (r (e u) : ℂ) * row u x y z) =
        ∑ u, (r u : ℂ) * row (e.symm u) x y z := by
    simpa only [e.symm_apply_apply] using
      e.sum_comp (fun u => (r u : ℂ) * row (e.symm u) x y z)
  simp only [full,combine_eval,commutator,LinearMap.coe_mk,AddHom.coe_mk,
    Rat.cast_add,Rat.cast_sub,add_mul,sub_mul,Finset.sum_add_distrib,Finset.sum_sub_distrib,
    reindex]
  rw [← sum_sub_distrib,← sum_sub_distrib,← sum_add_distrib]
  apply sum_congr rfl
  intro u _
  rw [← mul_sub,← mul_sub,← mul_add]
  exact congrArg (fun t => (r u : ℂ) * t) (ihara_action u.a u.b u.c x y z)

end
end BrownThree
