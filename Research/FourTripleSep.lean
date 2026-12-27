import FourTripleComm

/-! # A three-letter equation with a separated smallest index -/
namespace TasakaFour.Column.Triple
noncomputable section
open Finset
variable {m t u : ℕ} {F : Form}

/-- Exactly one entry is at most u. Adjacent entries larger than u
can be interchanged. The strict inequality excludes two small entries. -/
structure Separated (t m u : ℕ) (F : Form) : Prop where
  gap : m+2*u < t
  supp : ∀ a b c, F a b c ≠ 0 → a+b+c=t ∧ a ≤ m ∧ b ≤ m ∧ c ≤ m ∧
    (a ≤ u ∨ b ≤ u ∨ c ≤ u)
  left : ∀ a b c, u < a → u < b → F a b c = F b a c
  right : ∀ a b c, u < b → u < c → F a b c = F a c b

theorem Separated.bounds (p : Separated t m u F) (i j k : ℕ) (e : comm F i j k ≠ 0) :
    i+j+k=t ∧ i ≤ m ∧ j ≤ m ∧ k ≤ m ∧ ((i ≤ u ∧ u < j) ∨ (j ≤ u ∧ u < i)) ∧ u < k := by
  have high (h : u < i) (h' : u < j) : False := by
    apply e
    unfold comm cut
    rw [p.left i j k h h',p.right k i j h h',sub_self]
  have hlow : i ≤ u ∨ j ≤ u := by
    by_contra! bad
    exact high bad.1 bad.2
  have := p.gap
  by_cases a : F i j k = 0
  · by_cases b : F j i k = 0
    · by_cases c : F k i j = 0
      · by_cases d : F k j i = 0
        · exact (e (by simp [comm,cut,a,b,c,d])).elim
        · have := p.supp _ _ _ d
          omega
      · have := p.supp _ _ _ c
        omega
    · have := p.supp _ _ _ b
      omega
  · have := p.supp _ _ _ a
    omega

theorem Separated.sym (p : Separated t m u F) (i j k : ℕ) (hj : u < j) (hk : u < k) :
    comm F i j k = comm F i k j := by
  unfold comm cut
  rw [p.right i j k hj hk,p.left j k i hj hk]
  ring

theorem Separated.endpt (p : Separated t m u F) (h : Eqn t F)
    (a c : ℕ) (ht : a+0+c=t) (ha : m+u ≤ a) : F a 0 c = 0 := by
  by_cases hz : a=m
  · subst a
    by_cases hu : u=0
    · subst u
      have z (i j : ℕ) : F i j 0 = 0 := by
        by_contra ne
        have w := end_eqn h 0 i j (by have := p.supp _ _ _ ne; omega)
        exact ne (by simpa [jump] using w)
      have e := h c m 0 (by omega)
      rw [z,pair_sym (g := fun i j => F i j 0) (fun i j _ => (z i j).trans (z j i).symm),
        zero_add,zero_add,Nat.add_zero] at e
      have swap : F m 0 c = F m c 0 := by
        refine diagonal (fun i j => F m i j) c ?_ 0 c (by omega)
        intro k hk
        have card : ((range (c+1)).filter fun i => i < c-i ∧ F m i (c-i) ≠ F m (c-i) i).card ≤ 1 := by
          refine le_trans (card_le_card (t := {0}) ?_) (by simp)
          intro i hi
          obtain ⟨_,hl,ne⟩ := mem_filter.mp hi
          rw [mem_singleton]
          by_contra hn
          exact ne (p.right _ _ _ (by omega) (by omega))
        have : k=0 := by omega
        simpa only [this,Nat.sub_zero] using e
      exact swap.trans (z _ _)
    · omega
  · by_contra ne
    have := p.supp _ _ _ ne
    omega

#print axioms TasakaFour.Column.Triple.Separated.bounds
end
end TasakaFour.Column.Triple
