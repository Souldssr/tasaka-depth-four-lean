import BrownRows

/- Unconditional kernel and rank comparison, for every n. -/
namespace BrownThree
noncomputable section
open Finset
variable {n : ℕ}

abbrev Coeff (n : ℕ) := Idx n → ℚ

def combine (b : Idx n → Tri) : Coeff n →ₗ[ℚ] Tri where
  toFun r x y z := ∑ u, (r u : ℂ) * b u x y z
  map_add' r s := by
    funext x y z
    simp only [Pi.add_apply,Rat.cast_add,add_mul,sum_add_distrib]
  map_smul' t r := by
    funext x y z
    simp only [RingHom.id_apply,Pi.smul_apply,smul_eq_mul,Rat.smul_def,Rat.cast_mul,
      mul_sum,mul_assoc]

def full (n : ℕ) : Coeff n →ₗ[ℚ] Tri := combine row
def encode (n : ℕ) : Coeff n →ₗ[ℚ] Tri := combine mon

theorem combine_eval (b : Idx n → Tri) (r : Coeff n) (x y z : ℂ) :
    combine b r x y z = ∑ u, (r u : ℂ) * b u x y z := rfl

theorem triple_full (r : Coeff n) : Triple (full n r) := by
  suffices ∀ s : Finset (Idx n), Triple (fun x y z => ∑ u ∈ s, (r u : ℂ) * row u x y z) from
    this univ
  intro s
  induction s using Finset.induction_on with
  | empty =>
    simpa only [sum_empty,zero_mul] using (triple_three 0 0 0).scale 0
  | @insert u s h ih =>
    simp only [sum_insert h]
    exact ((triple_three u.a u.b u.c).scale (r u : ℂ)).add ih

private theorem pos_combine (b : Idx n → Tri) (r : Coeff n) (x y z : ℂ) :
    pos3 (combine b r) x y z = ∑ u, (r u : ℂ) * pos3 (b u) x y z := by
  simp only [pos3,trim,evenSum,combine_eval,← sum_add_distrib,← sum_sub_distrib,
    div_eq_mul_inv,sum_mul]
  apply sum_congr rfl
  intro u _
  ring

theorem matrix_as_projection (r : Coeff n) :
    pos3 (full n r) = encode n ((brownC n).vecMulLinear r) := by
  funext x y z
  rw [full,encode,pos_combine,combine_eval,Matrix.vecMulLinear_apply]
  simp only [projected_row,Matrix.vecMul,dotProduct,Rat.cast_sum,Rat.cast_mul,
    mul_sum,sum_mul,mul_assoc]
  exact Finset.sum_comm

def place (u : Idx n) := 2*(u.a+1) + (n+1)*(2*(u.b+1))

private theorem place_inj : Function.Injective (@place n) := by
  intro u v h
  unfold place at h
  have e : u.a + (n+1)*u.b = v.a + (n+1)*v.b := by nlinarith
  have ua := u.total
  have va := v.total
  have a := congrArg (· % (n+1)) e
  rw [Nat.add_mul_mod_self_left,Nat.add_mul_mod_self_left,
    Nat.mod_eq_of_lt (show u.a < n+1 by omega),
    Nat.mod_eq_of_lt (show v.a < n+1 by omega)] at a
  rw [a] at e
  have b := Nat.eq_of_mul_eq_mul_left (Nat.succ_pos n) (Nat.add_left_cancel e)
  apply Idx.ext <;> omega

open Polynomial in
theorem encode_inj : Function.Injective (encode n) := by
  suffices ∀ r : Coeff n, encode n r = 0 → r = 0 by
    intro r s h
    exact sub_eq_zero.mp (this (r-s) (by rw [map_sub,h,sub_self]))
  intro r h
  have hp : (∑ u, C (r u : ℂ) * X^(place u) : ℂ[X]) = 0 := by
    apply Polynomial.funext
    intro t
    have hh := congrFun (congrFun (congrFun h t) (t^(n+1))) 1
    simp only [encode,combine_eval,mon,powE,Pi.zero_apply,one_pow,mul_one] at hh
    simpa only [eval_finsetSum,eval_mul,eval_C,eval_pow,eval_X,eval_zero,place,pow_add,
      pow_mul t (n+1)] using hh
  funext u
  have e := congrArg (fun p : ℂ[X] => p.coeff (place u)) hp
  simp only [finsetSum_coeff,coeff_C_mul_X_pow,place_inj.eq_iff,coeff_zero,
    sum_ite_eq,mem_univ,ite_true] at e
  exact_mod_cast e

theorem brown_kernel (n : ℕ) :
    LinearMap.ker (brownC n).vecMulLinear = LinearMap.ker (full n) := by
  ext r
  rw [LinearMap.mem_ker,LinearMap.mem_ker]
  constructor
  · intro h
    have hp := matrix_as_projection r
    rw [h,map_zero] at hp
    funext x y z
    exact (triple_full r).vanish (by rw [hp]; exact fun _ _ _ => rfl) x y z
  · intro h
    apply encode_inj
    rw [map_zero,← matrix_as_projection,h]
    funext x y z
    simp [pos3,trim,evenSum]

theorem brown_rank (n : ℕ) :
    (brownC n).rank = Module.finrank ℚ (LinearMap.range (full n)) := by
  rw [← Matrix.rank_transpose,Matrix.rank,Matrix.mulVecLin_transpose]
  have h := (brownC n).vecMulLinear.finrank_range_add_finrank_ker
  rw [brown_kernel] at h
  exact Nat.add_right_cancel (h.trans (full n).finrank_range_add_finrank_ker.symm)

end
end BrownThree
