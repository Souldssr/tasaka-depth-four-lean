import FourRank
import Mathlib.Data.ZMod.Basic

/-! # Integer lifts and nonnegative representatives for the four-letter matrix -/
namespace TasakaFour.Packed
open Finset
variable {n : ℕ}

def chooseN (a b : ℕ) := if b ≤ a then a.factorial / (b.factorial * (a-b).factorial) else 0

theorem chooseN_eq (a b : ℕ) : chooseN a b = a.choose b := by
  unfold chooseN
  split
  · exact (Nat.choose_eq_factorial_div_factorial ‹_›).symm
  · exact (Nat.choose_eq_zero_of_lt (by omega)).symm

def betaInt (a b c : ℕ) : ℤ := ((2*(a+1)).choose (2*(c+1)) : ℤ) -
  (2*(a+1)).choose (2*(b+1))

def betaMod (p a b c : ℕ) : ℕ :=
  (chooseN (2*(a+1)) (2*(c+1)) + (p - chooseN (2*(a+1)) (2*(b+1)) % p)) % p

theorem betaMod_eq {p : ℕ} (hp : 0 < p) (a b c : ℕ) :
    (betaInt a b c : ZMod p) = (betaMod p a b c : ZMod p) := by
  simp only [betaInt,betaMod,chooseN_eq,Int.cast_sub,Int.cast_natCast,
    ZMod.natCast_mod,Nat.cast_add,Nat.cast_sub (Nat.mod_lt _ hp).le,
    ZMod.natCast_self,zero_sub]
  exact sub_eq_add_neg _ _

def liftZ (n : ℕ) : Matrix (Quad n) (Quad n) ℤ := Matrix.of fun u v =>
  (if u = v then 1 else 0) + (if v.c = u.c ∧ v.d = u.d then betaInt u.a v.a v.b else 0) +
    (if v.a = u.b ∧ v.d = u.d then betaInt u.a v.b v.c else 0) +
    (if v.a = u.b ∧ v.b = u.c then betaInt u.a v.c v.d else 0)

def natZ (p : ℕ) (u v : Quad n) : ℕ :=
  (if u = v then 1 else 0) + (if v.c = u.c ∧ v.d = u.d then betaMod p u.a v.a v.b else 0) +
    (if v.a = u.b ∧ v.d = u.d then betaMod p u.a v.b v.c else 0) +
    (if v.a = u.b ∧ v.b = u.c then betaMod p u.a v.c v.d else 0)

theorem liftZ_eq (n : ℕ) : (liftZ n).map (Int.castRingHom ℚ) = Z n := by
  ext i j
  simp only [liftZ,Z,Matrix.map_apply,Matrix.of_apply,Int.coe_castRingHom,
    Int.cast_add,Int.cast_ite,Int.cast_one,Int.cast_zero,betaInt,BrownThree.beta,
    Int.cast_sub,Int.cast_natCast]

theorem natZ_eq {p : ℕ} (hp : 0 < p) (i j : Quad n) :
    (liftZ n i j : ZMod p) = (natZ p i j : ZMod p) := by
  simp only [liftZ,natZ,Matrix.of_apply,Int.cast_add,Nat.cast_add,Int.cast_ite,Nat.cast_ite,
    Int.cast_one,Nat.cast_one,Int.cast_zero,Nat.cast_zero,betaMod_eq hp]

theorem natZ_bound {w p m : ℕ} (hp : 0 < p) (hb : (n+3).choose 3 * ((3*p+1)*m) < 2^w)
    (i : Quad n) : ∑ j, natZ p i j * m < 2^w := by
  apply lt_of_le_of_lt _ hb
  rw [← card_Quad,← card_univ,← smul_eq_mul,← sum_const]
  apply sum_le_sum
  intro j _
  apply Nat.mul_le_mul_right
  have h (a b c : ℕ) : betaMod p a b c < p := Nat.mod_lt _ hp
  have := h i.a j.a j.b
  have := h i.a j.b j.c
  have := h i.a j.c j.d
  unfold natZ
  split_ifs <;> omega

end TasakaFour.Packed
