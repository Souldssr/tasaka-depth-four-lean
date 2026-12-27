import FourLieCertificate

/-!
# Column blocks in a packed rank certificate

Each verification uses all the selected rows and a consecutive
block of columns of the modular right inverse. Its witness is
independent of the witnesses for the other blocks.
-/
namespace TasakaFour.Packed.Block
open Finset
variable {β : Type} [Fintype β] {r w m p : ℕ}

def target (w r s i : ℕ) := if s ≤ i ∧ i < s+r then (2^w)^(i-s) else 0

def checkBlockRow (w q p r s i y : ℕ) : Bool :=
  let t := target w r s i
  let c := (y-t)/p
  (y == t + p*c) && ((c &&& mask w q r) == c)

theorem block_row {q : ℕ} (hw : 0 < w) (hq : 1+p*q < 2^w)
    (a v : β → ℕ)
    (ha : ∑ j, a j * m < 2^w)
    (u : β → Fin r → ℕ) (hu : ∀ k i, u k i ≤ m)
    (hv : ∀ j, pack w (u j) = v j) (s i : ℕ)
    (h : checkBlockRow w q p r s i (∑ k, a k * v k) = true)
    (hp : 1 < p) (j : Fin r) :
    ∑ k, (a k : ZMod p) * (u k j : ZMod p) = if i = s+j.val then 1 else 0 := by
  have hs : q < 2^w := by
    have : q ≤ p*q := Nat.le_mul_of_pos_left _ (by omega)
    omega
  simp only [checkBlockRow,Bool.and_eq_true,beq_iff_eq] at h
  obtain ⟨t,ht,et⟩ := unpack hw hs (show Fits w q r _ from h.2)
  have he := h.1
  rw [← et] at he
  let l (j : Fin r) := ∑ k, a k * u k j
  let f (j : Fin r) := (if i=s+j.val then 1 else 0) + p * t j
  have el : pack w l = ∑ k, a k * v k := by
    simp only [pack,l,sum_mul]
    rw [sum_comm]
    apply sum_congr rfl
    intro k _
    rw [← hv k,pack,mul_sum]
    exact sum_congr rfl fun j _ => mul_assoc _ _ _
  have ef : pack w f = target w r s i + p * pack w t := by
    simp only [pack,f,add_mul,mul_assoc,sum_add_distrib,ite_mul,one_mul,zero_mul,mul_sum]
    congr 1
    unfold target
    split
    next hi =>
      let k : Fin r := ⟨i-s,by omega⟩
      rw [sum_eq_single k]
      · rw [ite_eq_left (by dsimp [k]; omega)]
      · intro j _ ne
        exact ite_eq_right (fun e => ne (Fin.ext (by dsimp [k]; omega)))
      · simp
    next hi =>
      apply sum_eq_zero
      intro j _
      exact ite_eq_right (by have := j.isLt; omega)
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


variable {n : ℕ}

def Covers (p r : ℕ) (rows : ℕ → Quad n) (s l : ℕ) : Prop :=
  ∀ j : Fin r, s ≤ j.val → j.val < s+l → ∃ u : Quad n → ℕ, ∀ i : Fin r,
    ∑ k, (natLie p n (rows i.val) k : ZMod p) * (u k : ZMod p) =
      if i = j then 1 else 0

theorem adjacent {s l t : ℕ} {rows : ℕ → Quad n}
    (h : Covers p r rows s l) (g : Covers p r rows (s+l) t) :
    Covers p r rows s (l+t) := by
  intro j a b
  by_cases e : j.val < s+l
  · exact h j a e
  · exact g j (by omega) (by omega)

def validBlock (p w m q r s l : ℕ) (rows : ℕ → Quad n) (v : Table) : Bool :=
  decide (1 < p ∧ 0 < w ∧ m < 2^w ∧ 1+p*q < 2^w ∧ lieBound p n m < 2^w) &&
    test (fun i =>
      let u := rows i
      checkBlockRow w q p l s i
        (lieValue p n (clipped w m l v) u.a u.b u.c u.d)) r

theorem checked (p w m q r s l : ℕ) (rows : ℕ → Quad n) (v : Table)
    (h : validBlock p w m q r s l rows v = true) : Covers p r rows s l := by
  rw [validBlock,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨hp,hw,hm,hq,hb⟩,ht⟩ := h
  let V := tab (clipped w m l v) (n:=n)
  have hv (k : Quad n) : Fits w m l (V k) := by
    simp only [Fits,V,tab,clipped,Nat.and_assoc,Nat.and_self]
  choose u hu he using fun k => unpack hw hm (hv k)
  intro j hj hj'
  let b : Fin l := ⟨j.val-s,by omega⟩
  refine ⟨fun k => u k b,?_⟩
  intro i
  have row : checkBlockRow w q p l s i.val
      (∑ k, natLie p n (rows i.val) k * V k) = true := by
    unfold V
    rw [lieValue_eq]
    exact test_ok ht i.val i.isLt
  have z := block_row hw hq _ V (natLie_bound (by omega) hb (rows i.val))
    u hu he s i.val row hp b
  have iff : i.val = s+b.val ↔ i = j := by rw [Fin.ext_iff]; dsimp [b]; omega
  simpa only [iff] using z

def sufficient (n p r : ℕ) : Prop :=
  1 < p ∧ chooseN (n+3) 3 + 2*(squareCount n + diagCount n) ≤ 4*(r+cnt n)+countPal n

instance (n p r : ℕ) : Decidable (sufficient n p r) := by unfold sufficient; infer_instance

theorem certified (p r : ℕ) (rows : ℕ → Quad n)
    (a : sufficient n p r) (h : Covers p r rows 0 r) :
    TasakaSpec.IsomorphismAt (2*n+12) := by
  rw [sufficient,chooseN_eq,squareCount_eq,diagCount_eq,cnt_eq] at a
  obtain ⟨hp,hc⟩ := a
  choose u hu using fun j : Fin r => h j (Nat.zero_le _) (by have := j.isLt; omega)
  let U : Matrix (Quad n) (Fin r) ℤ := Matrix.of fun k j => (u j k : ℤ)
  apply (lower_iff_iso n).mp
  suffices hl : r ≤ lieRank n by unfold LieLower; omega
  apply le_trans _ (liftLie_rank n)
  apply lower_int_rank hp (liftLie n) (fun i : Fin r => rows i.val) U
  ext i j
  simp only [Matrix.map_apply,Matrix.mul_apply,Matrix.submatrix_apply,id_eq,U,Matrix.of_apply,
    Int.cast_sum,Int.cast_mul,Int.coe_castRingHom,Int.cast_natCast,Matrix.one_apply,
    natLie_eq (show 0 < p by omega)]
  exact hu j i

#print axioms TasakaFour.Packed.Block.checked
#print axioms TasakaFour.Packed.Block.certified
end TasakaFour.Packed.Block
