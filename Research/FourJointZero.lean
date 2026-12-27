import FourFrontZero

/-! # A joint test for vanishing on the four-letter Lie space -/
namespace TasakaFour.Column
noncomputable section
open Finset LinearMap
variable {n m : ℕ} {q : Tensor}

theorem extractPair_support (hb : Box n m q) (a b c d : ℕ)
    (ne : extractPair q a b c d ≠ 0) : a+b+c+d=n := by
  by_contra e
  apply ne
  unfold extractPair
  rw [jump,neg_eq_zero]
  apply sum_eq_zero
  intro j hj
  have := mem_range.mp hj
  let i := b+a-j
  change bin b j * (q i j c d - q j i c d) = 0
  have h : i+j=b+a := by unfold i; omega
  have v : q i j c d = 0 := by
    by_contra nz
    have := hb _ _ _ _ nz
    omega
  have w : q j i c d = 0 := by
    by_contra nz
    have := hb _ _ _ _ nz
    omega
  rw [v,w,sub_self,mul_zero]

theorem FrontZero.weave (h : FrontZero q) (he : Equation n q) (hb : Box n m q)
    (s : PairZero q) : Column.weave (extractPair q) = q := by
  let p := extractPair q
  let r : Tensor := fun a b c d => q a b c d - Column.weave p a b c d
  have hp := h.extract he hb s
  have er : Equation n r := by
    intro a b c d ht
    have e := he a b c d ht
    have f := hp.equation n a b c d ht
    simp only [r,p,pair,mul_sub,sum_sub_distrib] at e f ⊢
    linear_combination e - f
  have br : Box n n r := by
    intro a b c d ne
    suffices a+b+c+d=n by omega
    by_contra z
    apply ne
    have f (x y u v : ℕ) (hz : x+y+u+v≠n) : p x y u v = 0 :=
      not_not.mp fun e => hz (extractPair_support hb _ _ _ _ e)
    have w : q a b c d = 0 := not_not.mp fun e => z (hb _ _ _ _ e).1
    change q a b c d - Column.weave p a b c d = 0
    rw [w,Column.weave,f a b c d z,f a c b d (by omega),f a d b c (by omega)]
    norm_num
  have l (i j a b : ℕ) : diffL r i j a b = 0 := by
    have e := (hp.left i j a b).trans (h.extract_diff he hb s a b i j)
    simp only [diffL,r,p] at e ⊢
    linear_combination -e
  have t (i j a b : ℕ) : between r i j a b = 0 := by
    have e := ((hp.middle i j a b).trans (h.extract_diff he hb s a b i j)).trans
      (h.slide i j a b)
    simp only [between,r,p] at e ⊢
    linear_combination -e
  funext a b c d
  exact (sub_eq_zero.mp (first_middle_zero er br l t a b c d)).symm

theorem joint_iff_lie_zero (he : Equation n q) (hb : Box n m q) :
    FrontZero q ∧ PairZero q ↔ LieZero q := by
  constructor
  · rintro ⟨h,s⟩
    have e := (h.extract he hb s).central.lieZero
    rwa [h.weave he hb s] at e
  · intro h
    have c := h.central he hb
    refine ⟨fun i j k t => ?_,fun i j k t => (h _ _ _ _).trans (h _ _ _ _).symm⟩
    have e := c.lm i j k t
    unfold diffL between at e
    unfold frontComm
    linear_combination e

theorem joint_iff_weave (he : Equation n q) (hb : Box n m q) :
    FrontZero q ∧ PairZero q ↔ ∃! p, PairTensor p ∧ weave p = q :=
  (joint_iff_lie_zero he hb).trans (lie_zero_iff he hb)

#print axioms TasakaFour.Column.joint_iff_lie_zero
#print axioms TasakaFour.Column.joint_iff_weave
end
end TasakaFour.Column
