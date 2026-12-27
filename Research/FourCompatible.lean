import FourTripleComm

/-! # Transfer of the cutoff on adjacent pairs to triple brackets -/
namespace TasakaFour.Column.Triple
noncomputable section
open Finset
variable {S : ℕ} {F : Form}

/-- At a commuting pair the two ways of inserting the new letter
have the same value on the difference of the two cuts. -/
structure Compatible (S : ℕ) (F : Form) : Prop where
  left : ∀ a b c, S < a+b → F a b c = F b a c
  right : ∀ a b c, S < b+c → F a b c = F a c b
  compare : ∀ a b c, S < b+c →
    jump a b (fun i j => cut F i j c) = jump a c (fun i j => cut F i j b)

theorem Compatible.sym (p : Compatible S F) (i j k : ℕ) (hj : S < j+k) :
    comm F i j k = comm F i k j := by
  unfold comm cut
  rw [p.right i j k hj,p.left j k i hj]
  ring

theorem Compatible.zero (p : Compatible S F) (i j k : ℕ) (h : S < i+j) :
    comm F i j k = 0 := by
  unfold comm cut
  rw [p.left i j k h,p.right k i j h,sub_self]

theorem Compatible.slide (p : Compatible S F) (a b c : ℕ) (h : S < b+c)
    (h₀ : ∀ i j k, i < a → S+1 < j+k → comm F i j k = 0) :
    comm F a (b+1) c = comm F a b (c+1) := by
  have d := p.compare (a+1) b c h
  have z (x y : ℕ) (hl : S < x+y) :
      jump (a+1) x (fun i j => cut F i j y) =
      bin (a+1) a * -comm F a (x+1) y := by
    unfold jump
    rw [sum_range_succ,show a+1+x-a=x+1 by omega,
      show cut F (x+1) a y - cut F a (x+1) y = -comm F a (x+1) y by unfold comm; ring]
    apply add_eq_right.mpr
    apply sum_eq_zero
    intro i hi
    have e := mem_range.mp hi
    have g : cut F i (a+1+x-i) y = cut F (a+1+x-i) i y :=
      sub_eq_zero.mp (h₀ i _ _ e (by omega))
    dsimp only
    rw [g,sub_self,mul_zero]
  rw [z b c h,z c b (by omega)] at d
  have pos : 0 < bin (a+1) a := by
    unfold bin
    exact_mod_cast Nat.choose_pos (by omega)
  exact (neg_injective (mul_left_cancel₀ pos.ne' d)).trans (p.sym a (c+1) b (by omega))

/-- A nonzero triple bracket requires *all* three pair sums to be
at most S+1, even when the last two letters are not adjacent. -/
theorem Compatible.limits (p : Compatible S F) (i j k : ℕ) (ne : comm F i j k ≠ 0) :
    i+j ≤ S ∧ j+k ≤ S+1 ∧ i+k ≤ S+1 := by
  have z (a : ℕ) : ∀ b c, S+1 < b+c → comm F a b c = 0 := by
    induction a using Nat.strong_induction_on with
    | h a ih =>
      have step (c : ℕ) : ∀ b, S+1 < b+c → comm F a b c = 0 := by
        induction c with
        | zero =>
          intro b hb
          exact p.zero a b 0 (by omega)
        | succ c sh =>
          intro b hb
          rw [← p.slide a b c (by omega) (fun i j k hi => ih i hi j k)]
          exact sh (b+1) (by omega)
      exact fun b c => step c b
  refine ⟨le_of_not_gt (fun h => ne (p.zero i j k h)),le_of_not_gt (fun h => ne (z i j k h)),?_⟩
  by_contra! h
  exact ne (by rw [flip,z j i k h,neg_zero])

/-- On the old boundary b+c=S at most the final summand survives. -/
theorem Compatible.boundary (p : Compatible S F) (a b c : ℕ) (hs : b+c=S) :
    jump (a+1) b (fun i j => cut F i j c) = -bin (a+1) a * comm F a (b+1) c := by
  unfold jump
  rw [sum_range_succ,show a+1+b-a=b+1 by omega]
  have z : (∑ i ∈ range a, bin (a+1) i *
      (cut F (a+1+b-i) i c - cut F i (a+1+b-i) c)) = 0 := by
    apply sum_eq_zero
    intro i hi
    have := mem_range.mp hi
    have hc : cut F i (a+1+b-i) c = cut F (a+1+b-i) i c := by
      apply sub_eq_zero.mp
      change comm F i (a+1+b-i) c = 0
      by_contra ne
      have := p.limits _ _ _ ne
      omega
    rw [hc,sub_self,mul_zero]
  rw [z,zero_add]
  unfold comm
  ring

#print axioms TasakaFour.Column.Triple.Compatible.limits
#print axioms TasakaFour.Column.Triple.Compatible.boundary
end
end TasakaFour.Column.Triple
