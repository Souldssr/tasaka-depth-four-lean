import FourFaceShift

/-!
# The first active entries of the maximal first face

If the last transposition holds on the three indicated faces,
the largest entry in a suitable triple is at least three times
the next entry minus two. Only low binomial moments are used.
-/
namespace TasakaFour.Column
noncomputable section
open Finset
variable {n A l s : ℕ} {q : Tensor}

theorem jump_short (f : Slice) (s l : ℕ)
    (h : ∀ a b, a+b=s → a<l → jump (a+1) b f = 0)
    (a b : ℕ) (e : a+b=s+1) (ha : a<l) (lt : a<b) :
    f a b = f b a := by
  induction a using Nat.strong_induction_on generalizing b with
  | h a ih =>
    have v := h a (b-1) (by omega) ha
    unfold jump at v
    rw [sum_range_succ] at v
    have r : (∑ i ∈ range a, bin (a+1) i *
        (f (a+1+(b-1)-i) i - f i (a+1+(b-1)-i))) = 0 := by
      apply sum_eq_zero
      intro i hi
      have := mem_range.mp hi
      rw [ih i this _ (by omega) (by omega) (by omega),sub_self,mul_zero]
    rw [r,zero_add,show a+1+(b-1)-a=b by omega] at v
    exact (sub_eq_zero.mp ((mul_eq_zero.mp v).resolve_left
      (by have := bin_next_gt a; linarith))).symm

theorem jump_gap (f : Slice) (s l : ℕ) (hl : l ≤ s)
    (h : ∀ a b, a+b=s → a<l → jump (a+1) b f = 0 ∧ jump (b+1) a f = 0)
    (ne : ∃ a b, a+b=s ∧ jump (a+1) b f ≠ 0) :
    4*l ≤ s := by
  by_contra! bad
  have low := jump_short f s l (fun a b e lt => (h a b e lt).1)
  have band : Band f (s+1) l (l-1) := by
    intro i j e lt v
    have : l ≤ i := le_of_not_gt (fun t => v (low i j e t lt))
    omega
  have sym : ∀ i j, i+j=s+1 → f i j = f j i := by
    apply band.initial
    intro k hk
    have lt : k < l := by omega
    have e := jump_flip (s-k+1) k f
    rw [show s-k+1+k=s+1 by omega,(h k (s-k) (by omega) lt).2,add_zero] at e
    have r : f k (s-k+1) = f (s-k+1) k := by
      rcases lt_trichotomy k (s-k+1) with a|a|a
      · exact low _ _ (by omega) lt a
      · rw [← a]
      · exact (low _ _ (by omega) (by omega) a).symm
    rw [show s+1-k=s-k+1 by omega]
    linear_combination e + r
  obtain ⟨a,b,t,v⟩ := ne
  apply v
  apply jump_low
  intro i hi
  exact sym _ _ (by omega)

namespace FaceConditions
variable (p : FaceConditions n A q)
include p

theorem gap {i j k : ℕ} (ne : q A (i+1) (j+1) k ≠ 0)
    (lo : ∀ a b, q A a b k ≠ 0 → i+1 ≤ a) : 3*i ≤ j := by
  have h := jump_gap (fun a b => q a b k (A+1)) (i+j) i (by omega)
  have e : 4*i ≤ i+j := by
    apply h
    · intro a b _ lt
      have v : q A (a+1) (b+1) k = 0 := by
        by_contra ne'
        have := lo _ _ ne'
        omega
      rw [p.moment,p.moment,p.symmetric (b+1) (a+1),v]
      simp
    · exact ⟨j,i,by omega,by
        rw [p.moment]
        exact div_ne_zero (neg_ne_zero.mpr ne) (by have := bin_next_gt i; linarith)⟩
  omega

theorem spread (ne : ∃ a b c, q A a b c ≠ 0) :
    ∃ i j k, q A (i+1) (j+1) k ≠ 0 ∧ k ≤ i+1 ∧ 3*i ≤ j ∧ j<A := by
  classical
  have e : ∃ c, ∃ a b, q A a b c ≠ 0 := by
    obtain ⟨a,b,c,h⟩ := ne
    exact ⟨c,a,b,h⟩
  let k := Nat.find e
  have v : ∃ a b, q A a b k ≠ 0 := Nat.find_spec e
  obtain ⟨b,hb⟩ := Nat.find_spec v
  have t : k ≤ Nat.find v := Nat.find_min' e ⟨b,k,by
    rw [p.fst b k,p.symmetric b (Nat.find v)]
    exact hb⟩
  have lo (a b : ℕ) (h : q A a b k ≠ 0) : Nat.find v ≤ a := Nat.find_min' v ⟨b,h⟩
  have := p.positive_slots _ _ _ hb
  have := p.top_limit _ _ _ hb
  have i : Nat.find v - 1 + 1 = Nat.find v := by omega
  have j : b - 1 + 1 = b := by omega
  have g : q A (Nat.find v - 1 + 1) (b - 1 + 1) k ≠ 0 := by rw [i,j]; exact hb
  exact ⟨_,_,_,g,by omega,p.gap g (by rw [i]; exact lo),by omega⟩

theorem bound (ne : ∃ a b c, q A a b c ≠ 0) : 3*n + 4 ≤ 8*(A+1) := by
  obtain ⟨i,j,k,h,a,b,c⟩ := p.spread ne
  have := (p.box _ _ _ _ h).1
  omega

end FaceConditions
#print axioms TasakaFour.Column.jump_gap
#print axioms TasakaFour.Column.FaceConditions.spread
#print axioms TasakaFour.Column.FaceConditions.bound
end
end TasakaFour.Column
