import FourNarrow

/-! # A homogeneous comparison on all three-letter rows

Subtracting the two last-face equations gives this comparison as soon
as the adjacent third face is symmetric. No depth-three kernel equation
is required here.
-/
namespace TasakaFour.Column.Triple
noncomputable section
open Finset
variable {m u g t : ℕ} {F : Form}

structure Closed (t m u g : ℕ) (F : Form) : Prop where
  total : t+g=m+2*u
  room : 2*g < u
  supp : ∀ a b c, F a b c ≠ 0 → a+b+c=t ∧ (a ≤ u ∨ b ≤ u ∨ c ≤ u)
  compat : Compatible (m+u) F
  compare : ∀ a b c, jump a b (part F c) = jump a c (part F b)

namespace Closed

theorem outside (p : Closed t m u g F) {i j c : ℕ} (h : c+g < u) :
    comm F i j c = 0 := by
  by_contra ne
  have z : i+j+c=t := by
    by_contra h'
    have off (a b c : ℕ) (hv : a+b+c ≠ t) : F a b c = 0 :=
      not_not.mp fun hv' => hv (p.supp a b c hv').1
    exact ne (by unfold comm cut; rw [off i j c (by omega),off j i c (by omega),
        off c i j (by omega),off c j i (by omega)]; ring)
  have := p.compat.limits _ _ _ ne
  have := p.total
  omega

theorem slide (p : Closed t m u g F) (i j k : ℕ) (h : i+g < u)
    (h₀ : ∀ a b c, a < i → comm F a b c = 0) :
    comm F i (j+1) k = comm F i j (k+1) := by
  have l (b c : ℕ) : jump (i+1) b (part F c) = bin (i+1) i * -comm F i (b+1) c := by
    unfold jump
    rw [sum_range_succ,show i+1+b-i=b+1 by omega]
    have z : (∑ a ∈ range i, bin (i+1) a *
        (part F c (i+1+b-a) a - part F c a (i+1+b-a))) = 0 := by
      apply sum_eq_zero
      intro a ha
      have e : part F c a (i+1+b-a) = part F c (i+1+b-a) a :=
        sub_eq_zero.mp (h₀ a _ _ (mem_range.mp ha))
      rw [e,sub_self,mul_zero]
    rw [z,zero_add]
    unfold comm part
    ring
  have e := p.compare (i+1) j k
  rw [l,l] at e
  have pos : 0 < bin (i+1) i := by
    unfold bin
    exact_mod_cast Nat.choose_pos (by omega)
  have e' := neg_injective (mul_left_cancel₀ pos.ne' e)
  have v := jacobi F i (k+1) j
  rw [flip F j i (k+1),p.outside h] at v
  linear_combination e' + v

theorem short (p : Closed t m u g F) (i : ℕ) (hi : i+g < u) :
    ∀ j k, comm F i j k = 0 := by
  induction i using Nat.strong_induction_on with
  | h i ih =>
    intro j
    induction j with
    | zero =>
      intro k
      have h := jacobi F i 0 k
      rw [p.outside hi,p.outside (c := 0) (by omega)] at h
      linear_combination h
    | succ j sh =>
      intro k
      exact (p.slide i j k hi (fun a b c ha => ih a ha (by omega) b c)).trans (sh (k+1))

theorem pair_zero (p : Closed t m u g F) (c : ℕ) (k : ℕ) (hk : k≤g) :
    pair (t-c-k) (t-c) (part F c) = 0 := by
  have := p.room
  have sym (i j : ℕ) : part F k i j = part F k j i :=
    sub_eq_zero.mp (p.outside (by omega))
  have zero (a : ℕ) : jump a k (part F c) = 0 :=
    (p.compare _ _ _).trans (jump_vanish (fun i j _ => sym i j))
  have swap (i : ℕ) : part F c k i = part F c i k :=
    sub_eq_zero.mp (p.short k (by omega) i c)
  by_cases h : k ≤ t-c
  · have e := jump_flip (t-c-k) k (part F c)
    rw [zero,add_zero,swap,show t-c-k+k=t-c by omega] at e
    exact add_eq_left.mp e
  apply pair_sym
  intro i j hij
  exact sub_eq_zero.mp (p.short i (by omega) j c)

theorem recover (p : Closed t m u g F) {c : ℕ}
    (b : ∀ i j, i < j → comm F i j c ≠ 0 → i ≤ u) : Silent F c := by
  have hb : Band (part F c) (t-c) (u-g) g := by
    intro i j _ h ne
    have e : comm F i j c ≠ 0 := sub_ne_zero.mpr ne
    have lo : u ≤ i+g := le_of_not_gt fun hn => e (p.short i hn j c)
    have := b i j h e
    omega
  intro i j
  by_contra ne
  have ht : i+j+c=t := by
    by_contra bad
    have off (a b c : ℕ) (hv : a+b+c ≠ t) : F a b c = 0 :=
      not_not.mp fun hv' => hv (p.supp a b c hv').1
    exact ne (by unfold comm cut; rw [off i j c (by omega),off j i c (by omega),
        off c i j (by omega),off c j i (by omega)]; ring)
  exact ne (sub_eq_zero.mpr (hb.initial (p.pair_zero c) i j (by omega)))

theorem high (p : Closed t m u g F) {c : ℕ} (hc : u<c) : Silent F c := by
  refine p.recover ?_
  intro i j hij ne
  by_contra! hi
  have off (a b c : ℕ) (ha : u<a) (hb : u<b) (hc : u<c) : F a b c = 0 := by
    by_contra bad
    have := p.supp _ _ _ bad
    omega
  exact ne (by unfold comm cut; rw [off i j c hi (by omega) hc,off j i c (by omega) hi hc,
    off c i j hc hi (by omega),off c j i hc (by omega) hi]; ring)

theorem all (p : Closed t m u g F) (c : ℕ) : Silent F c := by
  refine p.recover ?_
  intro i j hij ne
  by_contra! hi
  have e := jacobi F i j c
  rw [p.high hi j c,p.high (by omega) c i,add_zero,add_zero] at e
  exact ne e

end Closed
#print axioms TasakaFour.Column.Triple.Closed.all
end
end TasakaFour.Column.Triple
