import FourEdgeStep

/-! # The top two diagonals commute in a bounded box -/
namespace TasakaFour.Column
noncomputable section
open Finset
variable {q : Tensor} {n m S : ℕ}

theorem one_moment (hm : 2*m ≤ S+2) (f : Slice)
    (hb : ∀ i j, f i j ≠ f j i → i ≤ m ∧ j ≤ m)
    (e : pair S S f = 0) : ∀ i j, i+j=S → f i j = f j i := by
  apply diagonal
  intro k hk
  have card : ((range (S+1)).filter fun i =>
      i < S-i ∧ f i (S-i) ≠ f (S-i) i).card ≤ 1 := by
    refine le_trans (card_le_card (t := {S-m}) ?_) (by simp)
    intro i hi
    obtain ⟨_,hl,hne⟩ := mem_filter.mp hi
    have := hb i _ hne
    rw [mem_singleton]
    omega
  have : k=0 := by omega
  simpa only [this,Nat.sub_zero] using e

theorem beyond_box (hb : Box n m q) : Above q (2*m) := by
  have z (a b c d : ℕ) (h : m<a ∨ m<b ∨ m<c ∨ m<d) : q a b c d = 0 := by
    by_contra ne
    have := hb a b c d ne
    omega
  constructor <;> intro a b c d h <;> rw [z a b c d (by omega)] <;> symm <;> apply z <;> omega

theorem one_step (he : Equation n q) (hb : Box n m q) (hz : ∀ a b c, q a b c 0 = 0)
    (hm : 2*m ≤ S+2) (hs : m < S) (h : Above q S) : Above q (S-1) := by
  have z (a b c d) (h' : m < a ∨ a+b+c+d≠n) : q a b c d = 0 := by
    by_contra ne
    have := hb a b c d ne
    omega
  have support (f : Slice) (hf : ∀ i j, f i j ≠ 0 → i ≤ m ∧ j ≤ m) :
      ∀ i j, f i j ≠ f j i → i ≤ m ∧ j ≤ m := by
    intro i j ne
    by_cases e : f i j = 0
    · have := hf j i (fun t => ne (e.trans t.symm))
      omega
    · exact hf i j e
  have lpos (a b c d : ℕ) (hl : S ≤ a+b) (hc : 0<c) (hd : 0<d) : q a b c d = q b a c d := by
    by_cases ha : S < a+b
    · exact h.left a b c d ha
    by_cases ht : a+b+c+d=n
    · refine one_moment hm (fun i j => q i j c d) (support _ (fun i j ne => ?_)) ?_ a b (by omega)
      · have := hb i j c d ne
        omega
      · have eq := he S 0 c d (by omega)
        rw [z _ _ _ _ (by omega),pair_sym (g := fun i j => q 0 i j d)
            (fun i j _ => h.mid 0 i j d (by omega)),
          pair_sym (g := fun i j => q 0 c i j) (fun i j _ => h.right 0 c i j (by omega)),
          Nat.add_zero,zero_add,add_zero,add_zero] at eq
        exact eq
    · rw [z a b c d (by omega),z b a c d (by omega)]
  have left (a b c d : ℕ) (hl : S ≤ a+b) : q a b c d = q b a c d := by
    by_cases hd : d=0
    · rw [hd,hz,hz]
    by_cases hc : c=0
    · subst c
      by_cases ht : a+b+d=n
      · exact fill_zero he hz a b d ht (fun i j hi hj _ => lpos a b i j hl hi hj)
      · rw [z a b 0 d (by omega),z b a 0 d (by omega)]
    exact lpos a b c d hl (by omega) (by omega)
  have mid (a b c d : ℕ) (hl : S ≤ b+c) : q a b c d = q a c b d := by
    by_cases ha : S < b+c
    · exact h.mid a b c d ha
    by_cases hd : d=0
    · rw [hd,hz,hz]
    by_cases ht : a+b+c+d=n
    · refine one_moment hm (fun i j => q a i j d) (support _ (fun i j ne => ?_)) ?_ b c (by omega)
      · have := hb a i j d ne
        omega
      · have eq := he S a 0 d (by omega)
        rw [z _ _ _ _ (by omega),pair_sym (g := fun i j => q i j 0 d)
            (fun i j _ => left i j 0 d (by omega)),
          pair_sym (g := fun i j => q a 0 i j) (fun i j _ => h.right a 0 i j (by omega)),
          Nat.add_zero,zero_add,zero_add,add_zero] at eq
        exact eq
    · rw [z a b c d (by omega),z a c b d (by omega)]
  have right (a b c d : ℕ) (hl : S ≤ c+d) : q a b c d = q a b d c := by
    by_cases ha : S < c+d
    · exact h.right a b c d ha
    by_cases ht : a+b+c+d=n
    · refine one_moment hm (fun i j => q a b i j) (support _ (fun i j ne => ?_))
        (last_moment he hz a b S (by omega)) c d (by omega)
      have := hb a b i j ne
      omega
    · rw [z a b c d (by omega),z a b d c (by omega)]
  exact ⟨fun a b c d _ => left a b c d (by omega),fun a b c d _ => mid a b c d (by omega),
    fun a b c d _ => right a b c d (by omega)⟩

theorem top_two (he : Equation n q) (hb : Box n m q) (hz : ∀ a b c, q a b c 0 = 0)
    (hm : 3 ≤ m) : Above q (2*m-3) :=
  one_step (S := 2*m-2) he hb hz (by omega) (by omega)
    (one_step (S := 2*m-1) he hb hz (by omega) (by omega)
      (one_step he hb hz (by omega) (by omega) (beyond_box hb)))

#print axioms TasakaFour.Column.top_two
end
end TasakaFour.Column
