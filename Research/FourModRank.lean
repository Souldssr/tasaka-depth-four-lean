import FourPacked
import Mathlib.Data.ZMod.Basic

/-! # Rectangular right inverses modulo a nontrivial modulus

The rational rank lower bound follows from the determinant of an integer
product. No primality assumption or external rank calculation is needed.
-/
namespace TasakaFour.Packed
open Finset
variable {α β : Type} [Fintype β] {r w m p : ℕ}

set_option maxHeartbeats 1500000 in
theorem lower_int_rank (hp : 1 < p) (A : Matrix α β ℤ) (rows : Fin r → α)
    (U : Matrix β (Fin r) ℤ)
    (h : (A.submatrix rows id * U).map (Int.castRingHom (ZMod p)) = 1) :
    r ≤ (A.map (Int.castRingHom ℚ)).rank := by
  have : Fact (1 < p) := ⟨hp⟩
  let B := A.submatrix rows id * U
  have hn : B.det ≠ 0 := by
    have e := (Int.castRingHom (ZMod p)).map_det B
    rw [RingHom.mapMatrix_apply,show B.map _ = 1 from h, Matrix.det_one] at e
    intro hz
    rw [hz,map_zero] at e
    exact zero_ne_one e
  have hq : IsUnit (B.map (Int.castRingHom ℚ)) := by
    rw [Matrix.isUnit_iff_isUnit_det,← RingHom.mapMatrix_apply,← RingHom.map_det,isUnit_iff_ne_zero]
    change (B.det : ℚ) ≠ 0
    exact_mod_cast hn
  have e := Matrix.rank_of_isUnit _ hq
  rw [Fintype.card_fin] at e
  rw [← e]
  unfold B
  rw [Matrix.map_mul]
  exact le_trans (Matrix.rank_mul_le_left _ _) (Matrix.rank_submatrix_le (A.map (Int.castRingHom ℚ)) rows id)

def checkProduct (w q p r i y : ℕ) : Bool :=
  let c := (y - (2^w)^i) / p
  (y == (2^w)^i + p*c) && ((c &&& mask w q r) == c)

theorem product_row {q : ℕ} (hw : 0 < w) (hq : 1+p*q < 2^w)
    (a v : β → ℕ)
    (ha : ∑ j, a j * m < 2^w)
    (u : β → Fin r → ℕ) (hu : ∀ k i, u k i ≤ m)
    (hv : ∀ j, pack w (u j) = v j) (i : Fin r)
    (h : checkProduct w q p r i.val (∑ k, a k * v k) = true)
    (hp : 1 < p) (j : Fin r) :
    ∑ k, (a k : ZMod p) * (u k j : ZMod p) = if i = j then 1 else 0 := by
  have hs : q < 2^w := by
    have : q ≤ p*q := Nat.le_mul_of_pos_left _ (by omega)
    omega
  simp only [checkProduct,Bool.and_eq_true,beq_iff_eq] at h
  obtain ⟨t,ht,et⟩ := unpack hw hs (show Fits w q r _ from h.2)
  have he := h.1
  rw [← et] at he
  let l (j : Fin r) := ∑ k, a k * u k j
  let f (j : Fin r) := (if i=j then 1 else 0) + p * t j
  have el : pack w l = ∑ k, a k * v k := by
    simp only [pack,l,sum_mul]
    rw [sum_comm]
    apply sum_congr rfl
    intro k _
    rw [← hv k,pack,mul_sum]
    exact sum_congr rfl fun j _ => mul_assoc _ _ _
  have ef : pack w f = (2^w)^i.val + p * pack w t := by
    simp only [pack,f,add_mul,mul_assoc,sum_add_distrib,ite_mul,one_mul,zero_mul,
      sum_ite_eq,mem_univ,ite_true,mul_sum]
  have hl (j : Fin r) : l j < 2^w :=
    lt_of_le_of_lt (sum_le_sum fun k _ => Nat.mul_le_mul_left (a k) (hu k j)) ha
  have hf (j : Fin r) : f j < 2^w := by
    have he' := Nat.mul_le_mul_left p (ht j)
    unfold f
    split <;> omega
  have e := congrFun (unique hl hf (el.trans (he.trans ef.symm))) j
  have z := congrArg (fun n : ℕ => (n : ZMod p)) e
  simpa only [l,f,Nat.cast_sum,Nat.cast_mul,Nat.cast_add,Nat.cast_ite,Nat.cast_one,
    Nat.cast_zero,ZMod.natCast_self,zero_mul,add_zero] using z

theorem of_packed_inverse {q : ℕ} (hw : 0 < w) (hq : 1+p*q < 2^w)
    (hp : 1 < p) (hm : m < 2^w)
    (A : Matrix α β ℤ) (a : α → β → ℕ) (rows : Fin r → α) (v : β → ℕ)
    (he : ∀ i k, (A i k : ZMod p) = (a i k : ZMod p))
    (ha : ∀ i, ∑ j, a i j * m < 2^w) (hv : ∀ k, Fits w m r (v k))
    (h : ∀ i : Fin r, checkProduct w q p r i.val (∑ k, a (rows i) k * v k) = true) :
    r ≤ (A.map (Int.castRingHom ℚ)).rank := by
  choose u hu hv' using fun k => unpack hw hm (hv k)
  let U : Matrix β (Fin r) ℤ := Matrix.of fun k j => (u k j : ℤ)
  apply lower_int_rank hp A rows U
  ext i j
  simp only [Matrix.map_apply,Matrix.mul_apply,Matrix.submatrix_apply,id_eq,U,Matrix.of_apply,
    Int.cast_sum,Int.cast_mul,Int.coe_castRingHom,Int.cast_natCast,Matrix.one_apply,he]
  exact product_row hw hq _ v (ha _) u hu hv' i (h i) hp j

end TasakaFour.Packed
