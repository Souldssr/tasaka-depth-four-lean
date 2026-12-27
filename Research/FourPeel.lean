import FourTop

/-! # Descent on the largest sum of an adjacent pair -/
namespace TasakaFour.Column
noncomputable section

variable {q : Tensor} {m n S : ℕ}

def Box (n m : ℕ) (q : Tensor) : Prop :=
  ∀ a b c d, q a b c d ≠ 0 → a+b+c+d=n ∧ a≤m ∧ b≤m ∧ c≤m ∧ d≤m

theorem limits (he : Equation n q) (h : Above q S) (hb : Box n m q)
    (a b c d : ℕ) (hs : q a b c d ≠ 0) :
    a+b+c+d=n ∧ a≤m ∧ b≤m ∧ c≤m ∧ d≤m ∧
    ∀ i : ℕ, i≤a → i≤b → i≤c → i≤d → a+i≤S ∧ b+i≤S ∧ c+i≤S ∧ d+i≤S := by
  obtain ⟨ht,ha,hb',hc,hd⟩ := hb a b c d hs
  refine ⟨ht,ha,hb',hc,hd,?_⟩
  intro i hi hj hk hl
  refine ⟨?_,?_,?_,?_⟩
  · by_contra! hlt
    exact hs (large_entry he h a b c d ht (by omega) (by omega) (by omega)).1
  · by_contra! hlt
    exact hs (large_entry he h b a c d (by omega) (by omega) (by omega) (by omega)).2.1
  · by_contra! hlt
    exact hs (large_entry he h c a b d (by omega) (by omega) (by omega) (by omega)).2.2.1
  · by_contra! hlt
    exact hs (large_entry he h d a b c (by omega) (by omega) (by omega) (by omega)).2.2.2

theorem above_total (hb : Box n m q) : Above q n := by
  have z (a b c d) (h : n < a+b+c+d) : q a b c d = 0 := by
    by_contra e
    exact h.ne' (hb a b c d e).1
  constructor
  all_goals
    intro a b c d hab
    rw [z a b c d (by omega)]
    symm
    apply z
    omega

theorem peel (he : Equation n q) (hb : Box n m q) (hn : 3*m ≤ n)
    (hs : m < S) (h : Above q S) : Above q (S-1) := by
  have z (a b c d) (h' : m < a) : q a b c d = 0 := by
    by_contra e
    exact h'.not_ge (hb a b c d e).2.1
  have off (a b c d) (h' : a+b+c+d ≠ n) : q a b c d = 0 := by
    by_contra e
    exact h' (hb a b c d e).1
  have L (a b c d) (ht : S < a+b) :
      pair a (a+b) (fun i j => q i j c d) = 0 :=
    pair_sym (g := fun i j => q i j c d) (fun i j _ => h.left i j c d (by omega)) _
  have M (a b c d) (ht : S < a+c) :
      pair a (a+c) (fun i j => q b i j d) = 0 :=
    pair_sym (g := fun i j => q b i j d) (fun i j _ => h.mid b i j d (by omega)) _
  have R (a b c d) (ht : S < a+d) :
      pair a (a+d) (fun i j => q b c i j) = 0 :=
    pair_sym (g := fun i j => q b c i j) (fun i j _ => h.right b c i j (by omega)) _
  constructor
  · intro a b c d hsum
    by_cases e : S < a+b
    · exact h.left a b c d e
    by_cases et : a+b+c+d=n
    · refine top_diagonal (r := c) (t := d) (g := fun i j => q i j c d) hs (by omega)
        ?_ ?_ a b (by omega)
      · intro i j hij hi hne
        change q i j c d ≠ q j i c d at hne
        by_cases hq : q i j c d = 0
        · have hg := limits he h hb j i c d (fun ne => hne (hq.trans ne.symm))
          obtain ⟨_,h₁,h₂,h₃,h₄,hu⟩ := hg

          refine ⟨by omega,by omega,by omega,?_⟩
          intro hr ht
          have := hu i hi.le le_rfl hr ht
          omega
        · obtain ⟨_,h₁,h₂,h₃,h₄,hu⟩ := limits he h hb i j c d hq
          refine ⟨by omega,by omega,by omega,?_⟩
          intro hr ht
          have := hu i le_rfl hi.le hr ht
          omega
      · intro k hk hr ht
        have eq := he (S-k) k c d (by omega)
        rw [z _ _ _ _ (by omega), M _ _ _ _ (by omega), R _ _ _ _ (by omega),
          show S-k+k=S by omega] at eq
        simpa only [zero_add,add_zero] using eq
    · rw [off _ _ _ _ et, off _ _ _ _ (by omega)]
  · intro a b c d hsum
    by_cases e : S < b+c
    · exact h.mid a b c d e
    by_cases et : a+b+c+d=n
    · refine top_diagonal (r := a) (t := d) (g := fun i j => q a i j d) hs (by omega)
        ?_ ?_ b c (by omega)
      · intro i j hij hi hne
        change q a i j d ≠ q a j i d at hne
        by_cases hq : q a i j d = 0
        · have hg := limits he h hb a j i d (fun ne => hne (hq.trans ne.symm))
          obtain ⟨_,h₁,h₂,h₃,h₄,hu⟩ := hg

          refine ⟨by omega,by omega,by omega,?_⟩
          intro hr ht
          have := hu i hr hi.le le_rfl ht
          omega
        · obtain ⟨_,h₁,h₂,h₃,h₄,hu⟩ := limits he h hb a i j d hq
          refine ⟨by omega,by omega,by omega,?_⟩
          intro hr ht
          have := hu i hr le_rfl hi.le ht
          omega
      · intro k hk hr ht
        have eq := he (S-k) a k d (by omega)
        rw [z _ _ _ _ (by omega), L _ _ _ _ (by omega), R _ _ _ _ (by omega),
          show S-k+k=S by omega] at eq
        simpa only [zero_add,add_zero] using eq
    · rw [off _ _ _ _ et, off _ _ _ _ (by omega)]
  · intro a b c d hsum
    by_cases e : S < c+d
    · exact h.right a b c d e
    by_cases et : a+b+c+d=n
    · refine top_diagonal (r := a) (t := b) (g := fun i j => q a b i j) hs (by omega)
        ?_ ?_ c d (by omega)
      · intro i j hij hi hne
        change q a b i j ≠ q a b j i at hne
        by_cases hq : q a b i j = 0
        · have hg := limits he h hb a b j i (fun ne => hne (hq.trans ne.symm))
          obtain ⟨_,h₁,h₂,h₃,h₄,hu⟩ := hg

          refine ⟨by omega,by omega,by omega,?_⟩
          intro hr ht
          have := hu i hr ht hi.le le_rfl
          omega
        · obtain ⟨_,h₁,h₂,h₃,h₄,hu⟩ := limits he h hb a b i j hq
          refine ⟨by omega,by omega,by omega,?_⟩
          intro hr ht
          have := hu i hr ht le_rfl hi.le
          omega
      · intro k hk hr ht
        have eq := he (S-k) a b k (by omega)
        rw [z _ _ _ _ (by omega), L _ _ _ _ (by omega), M _ _ _ _ (by omega),
          show S-k+k=S by omega] at eq
        simpa only [zero_add,add_zero] using eq
    · rw [off _ _ _ _ et, off _ _ _ _ (by omega)]

theorem down_to_max (he : Equation n q) (hb : Box n m q) (hn : 3*m ≤ n) :
    Above q m := by
  have step (k : ℕ) (hk : m+k ≤ n) : Above q (n-k) := by
    induction k with
    | zero => exact above_total hb
    | succ k ih =>
      rw [show n-(k+1)=n-k-1 by omega]
      exact peel he hb hn (by omega) (ih (by omega))
  simpa only [show n-(n-m)=m by omega] using step (n-m) (by omega)

#print axioms TasakaFour.Column.down_to_max
end
end TasakaFour.Column
