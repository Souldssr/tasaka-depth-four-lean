import FourThreeTransport

/-! # The image of [[i,0],[j,0]], where index 0 is the letter 3 -/
namespace TasakaFour.ThreePair
noncomputable section
open Slots Finset LinearMap BrownThree
variable {n i j : ℕ}

def point (h : i + j = n) : Quad n := ⟨i,0,j,0,by omega⟩

def raw (h : i + j = n) : Rows n :=
  Pi.single (point h) 1 - lastFlip n (Pi.single (point h) 1)

def pair (h : i + j = n) : Rows n := raw h - A n (raw h)

def bracket (h : i + j = n) : Rows n :=
  pair h - pair ((Nat.add_comm j i).trans h)

private theorem single_perm (p : Quad n ≃ Quad n) (u : Quad n) :
    perm p (Pi.single u 1) = Pi.single (p.symm u) 1 := by
  funext v
  change (Pi.single u 1 : Rows n) (p v) = _
  simp [Pi.single_apply,← p.eq_symm_apply]

private theorem raw_eq (h : i + j = n) :
    raw h = Pi.single (point h) 1 - Pi.single (⟨i,0,0,j,by omega⟩ : Quad n) 1 := by
  simp only [raw,lastFlip,comp_apply,A,halfTurn,single_perm]
  rfl

private theorem swap_pair (h : i + j = n) :
    halfTurn n (pair h) = pair ((Nat.add_comm j i).trans h) := by
  simp only [pair,raw_eq,A,halfTurn,map_sub,single_perm,half,flip,Equiv.coe_fn_symm_mk,point]
  abel

set_option maxHeartbeats 1800000 in
theorem bracket_primitive (h : i + j = n) : Primitive (bracket h) := by
  rw [bracket,← swap_pair h]
  let t : Rows n := Pi.single (point h) 1
  change Primitive (((t - lastFlip n t) - A n (t - lastFlip n t)) -
    halfTurn n ((t - lastFlip n t) - A n (t - lastFlip n t)))
  constructor <;> funext u <;>
    simp only [pairs_apply,cut_apply,Pi.sub_apply,Pi.zero_apply,A_apply,lastFlip_apply,
      halfTurn_apply,flip,push3,push4,half,switch23,tailCycle,Equiv.coe_fn_mk] <;>
    ring!

private theorem unit (x y : ℕ) :
    beta 0 x y = (if y = 0 then 1 else 0) - (if x = 0 then 1 else 0) := by
  have e (i : ℕ) : ((2*(0+1)).choose (2*(i+1)) : ℚ) = if i = 0 then 1 else 0 := by
    cases i with
    | zero => norm_num [Nat.choose]
    | succ i => rw [Nat.choose_eq_zero_of_lt (by omega),ite_eq_right (by omega),Nat.cast_zero]
  rw [beta,e,e]

theorem X_raw (h : i+j = n) (v : Quad n) :
    (X n).vecMulLinear (raw h) v =
      if v.a = i ∧ v.b = 0 then beta j v.c v.d else 0 := by
  rw [raw_eq,map_sub,Pi.sub_apply]
  simp only [Matrix.vecMulLinear_apply,Matrix.vecMul,dotProduct,Pi.single_apply,
    ite_mul,one_mul,zero_mul,sum_ite_eq',mem_univ,ite_true,X,Matrix.of_apply]
  have := v.total
  have e : point h = v ↔ v.a = i ∧ v.b = 0 ∧ v.d = 0 := by
    constructor
    · rintro rfl; exact ⟨rfl,rfl,rfl⟩
    · rintro ⟨a,b,d⟩; apply Quad.ext <;> simp only [point] <;> omega
  have f : (⟨i,0,0,j,by omega⟩ : Quad n) = v ↔ v.a = i ∧ v.b = 0 ∧ v.c = 0 := by
    constructor
    · rintro rfl; exact ⟨rfl,rfl,rfl⟩
    · rintro ⟨a,b,c⟩; apply Quad.ext <;> dsimp <;> omega
  simp only [e,f]
  simp only [point,unit]
  by_cases a : v.a = i <;> by_cases b : v.b = 0 <;> simp [a,b]

theorem C_pair (h : i+j = n) (v : Quad n) :
    C₄ n (pair h) v = if v.a + v.b = j then beta j v.a v.b * beta i v.c v.d else 0 := by
  rw [pair,C₄_apply,map_sub,← A_X,transport]
  · simp only [X_raw]
    have := v.total
    by_cases hj : v.a + v.b = j
    · let u : Quad n := ⟨i,0,v.a,v.b,by omega⟩
      rw [sum_eq_single u]
      · simp [u,hj]
      · intro t _ ht
        have ne : ¬ (t.a = i ∧ t.b = 0) ∨ ¬ (v.a = t.c ∧ v.b = t.d) := by
          by_contra! he
          exact ht (Quad.ext he.1.1 he.1.2 he.2.1.symm he.2.2.symm)
        rcases ne with a|b
        · rw [ite_eq_right a,zero_mul]
        · rw [ite_eq_right b,mul_zero]
      · simp
    · rw [ite_eq_right hj]
      apply sum_eq_zero
      intro t _
      have := t.total
      by_cases e : t.a = i ∧ t.b = 0
      · rw [ite_eq_right (show ¬(v.a = t.c ∧ v.b = t.d) by omega),mul_zero]
      · rw [ite_eq_right e,zero_mul]
  · intro u hu
    rw [X_raw,ite_eq_right (by simp [hu])]

theorem C_bracket (h : i+j = n) (v : Quad n) :
    C₄ n (bracket h) v =
      (if v.a+v.b = j then beta j v.a v.b * beta i v.c v.d else 0) -
      (if v.a+v.b = i then beta i v.a v.b * beta j v.c v.d else 0) := by
  rw [bracket,map_sub,Pi.sub_apply,C_pair,C_pair]

theorem C_bracket_flip (h : i+j = n) :
    A n (C₄ n (bracket h)) = -C₄ n (bracket h) := by
  funext v
  rw [A_apply,C_bracket,Pi.neg_apply,C_bracket]
  simp only [flip,Equiv.coe_fn_mk,add_comm v.b v.a,beta]
  split_ifs <;> ring

end
end TasakaFour.ThreePair
