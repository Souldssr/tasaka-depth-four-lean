import FourDefect
import FourCertificate

/-! # An eight-term primitive matrix, with integral lifts -/
namespace TasakaFour.Packed
open Finset LinearMap Module Slots
variable {n : ℕ}

private def arrow (e : Quad n ≃ Quad n) (u v : Quad n) : ℕ :=
  if e u = v then 1 else 0

private def dp (u v : Quad n) : ℕ :=
  arrow (Equiv.refl _) u v + arrow ((flip n).trans (push3 n).symm) u v +
  arrow ((flip n).trans (push4 n).symm) u v + arrow ((half n).trans (flip n)) u v

private def dm (u v : Quad n) : ℕ :=
  arrow (flip n) u v + arrow (push3 n).symm u v +
  arrow (push4 n).symm u v + arrow (backward n) u v

def liftD (n : ℕ) : Matrix (Quad n) (Quad n) ℤ := Matrix.of fun u v => (dp u v : ℤ) - dm u v

def natD (p n : ℕ) : Matrix (Quad n) (Quad n) ℕ :=
  Matrix.of fun u v => dp u v + (p-1)*dm u v

def liftX (n : ℕ) : Matrix (Quad n) (Quad n) ℤ := Matrix.of fun u v =>
  (if u = v then 1 else 0) + (if v.a = u.a ∧ v.b = u.b then betaInt u.c v.c v.d else 0)

def liftY (n : ℕ) : Matrix (Quad n) (Quad n) ℤ := Matrix.of fun u v =>
  (if u = v then 1 else 0) + (if v.a = u.a ∧ v.d = u.d then betaInt u.b v.b v.c else 0) +
    (if v.a = u.a ∧ v.b = u.c then betaInt u.b v.c v.d else 0)

def natX (p n : ℕ) : Matrix (Quad n) (Quad n) ℕ := Matrix.of fun u v =>
  (if u = v then 1 else 0) + (if v.a = u.a ∧ v.b = u.b then betaMod p u.c v.c v.d else 0)

def natY (p n : ℕ) : Matrix (Quad n) (Quad n) ℕ := Matrix.of fun u v =>
  (if u = v then 1 else 0) + (if v.a = u.a ∧ v.d = u.d then betaMod p u.b v.b v.c else 0) +
    (if v.a = u.a ∧ v.b = u.c then betaMod p u.b v.c v.d else 0)

noncomputable def liftLie (n : ℕ) := liftD n * (liftX n * (liftY n * liftZ n))

noncomputable def natLie (p n : ℕ) : Matrix (Quad n) (Quad n) ℕ :=
  natD p n * (natX p n * (natY p n * Matrix.of (natZ p)))

private theorem arrow_row (e : Quad n ≃ Quad n) (r : Rows n) (v : Quad n) :
    (∑ u, r u * (arrow e u v : ℚ)) = r (e.symm v) := by
  simp [arrow,← e.eq_symm_apply]

theorem liftD_action (r : Rows n) :
    ((liftD n).map (Int.castRingHom ℚ)).vecMulLinear r = dynkin r := by
  funext v
  rw [dynkin_eq,nest_eq]
  simp only [Matrix.vecMulLinear_apply,Matrix.vecMul,dotProduct,liftD,Matrix.map_apply,
    Matrix.of_apply,Int.coe_castRingHom,Int.cast_sub,Int.cast_natCast,mul_sub,sum_sub_distrib]
  simp only [dp,dm,Nat.cast_add,mul_add,sum_add_distrib,arrow_row]
  simp only [Pi.add_apply,Pi.sub_apply,moveThird_apply,rot_apply,lastFlip_apply,halfTurn_apply,
    A_apply,Equiv.symm_trans_apply,Equiv.symm_symm,Equiv.refl_symm,Equiv.refl_apply,
    flip,half,backward,push3,push4,Equiv.coe_fn_mk,Equiv.coe_fn_symm_mk]
  ring!

theorem liftLie_action (r : Rows n) :
    ((liftLie n).map (Int.castRingHom ℚ)).vecMulLinear r = C₄ n (dynkin r) := by
  have hX : (liftX n).map (Int.castRingHom ℚ) = X n := by
    ext i j
    simp only [liftX,X,Matrix.map_apply,Matrix.of_apply,Int.coe_castRingHom,
      Int.cast_add,Int.cast_ite,Int.cast_one,Int.cast_zero,betaInt,BrownThree.beta,
      Int.cast_sub,Int.cast_natCast]
  have hY : (liftY n).map (Int.castRingHom ℚ) = Y n := by
    ext i j
    simp only [liftY,Y,Matrix.map_apply,Matrix.of_apply,Int.coe_castRingHom,
      Int.cast_add,Int.cast_ite,Int.cast_one,Int.cast_zero,betaInt,BrownThree.beta,
      Int.cast_sub,Int.cast_natCast]
  have e (G H : Matrix (Quad n) (Quad n) ℚ) (u : Rows n) :
      (G * H).vecMulLinear u = H.vecMulLinear (G.vecMulLinear u) :=
    (Matrix.vecMul_vecMul u G H).symm
  rw [liftLie,Matrix.map_mul,Matrix.map_mul,Matrix.map_mul,hX,hY,liftZ_eq,
    e,liftD_action,e,e,C₄_apply]

theorem liftLie_rank (n : ℕ) : ((liftLie n).map (Int.castRingHom ℚ)).rank ≤ lieRank n := by
  rw [← Matrix.rank_transpose,Matrix.rank,Matrix.mulVecLin_transpose]
  apply Submodule.finrank_mono
  rintro _ ⟨r,rfl⟩
  exact ⟨⟨dynkin r,dynkin_primitive r⟩,(liftLie_action r).symm⟩

theorem natLie_eq {p : ℕ} (hp : 0 < p) (i j : Quad n) :
    (liftLie n i j : ZMod p) = (natLie p n i j : ZMod p) := by
  have hD : (liftD n).map (Int.castRingHom (ZMod p)) = (natD p n).map (Nat.castRingHom (ZMod p)) := by
    ext i j
    simp [liftD,natD,Nat.cast_sub hp,sub_eq_add_neg]
  have hX : (liftX n).map (Int.castRingHom (ZMod p)) = (natX p n).map (Nat.castRingHom (ZMod p)) := by
    ext i j
    simp only [liftX,natX,Matrix.map_apply,Matrix.of_apply,Int.coe_castRingHom,Nat.coe_castRingHom,
      Int.cast_add,Nat.cast_add,Int.cast_ite,Nat.cast_ite,
      Int.cast_one,Nat.cast_one,Int.cast_zero,Nat.cast_zero,betaMod_eq hp]
  have hY : (liftY n).map (Int.castRingHom (ZMod p)) = (natY p n).map (Nat.castRingHom (ZMod p)) := by
    ext i j
    simp only [liftY,natY,Matrix.map_apply,Matrix.of_apply,Int.coe_castRingHom,Nat.coe_castRingHom,
      Int.cast_add,Nat.cast_add,Int.cast_ite,Nat.cast_ite,
      Int.cast_one,Nat.cast_one,Int.cast_zero,Nat.cast_zero,betaMod_eq hp]
  have hZ : (liftZ n).map (Int.castRingHom (ZMod p)) =
      (Matrix.of (natZ p)).map (Nat.castRingHom (ZMod p)) := by
    ext i j
    exact natZ_eq hp i j
  change ((liftLie n).map (Int.castRingHom (ZMod p))) i j =
    ((natLie p n).map (Nat.castRingHom (ZMod p))) i j
  simp only [liftLie,natLie,Matrix.map_mul,hD,hX,hY,hZ]

def valueD (p : ℕ) (v : Table) (a b c d : ℕ) :=
  v a b c + v c b a + v d b a + v d c a +
  (p-1)*(v b a c + v c a b + v d a b + v d c b)

theorem dValue_eq (p : ℕ) (v : Table) (u : Quad n) :
    (∑ j, natD p n u j * tab v j) = valueD p v u.a u.b u.c u.d := by
  simp only [natD,Matrix.of_apply,dp,dm,arrow,add_mul,mul_assoc,ite_mul,zero_mul,one_mul,
    sum_add_distrib,← mul_sum,sum_ite_eq,mem_univ,ite_true]
  rfl

end TasakaFour.Packed
