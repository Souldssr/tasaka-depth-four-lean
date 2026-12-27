import FourTail

/-! # Recovering the skew part of a diagonal across a gap in the support -/
namespace TasakaFour.Column
noncomputable section
open Finset BrownThree
variable {n g : ℕ} {q : Tensor}

/-- If the differences on a diagonal only use one small index, the rows
in the next interval give an ordinary Pascal system. -/
theorem gap_diagonal (f : Slice) (S : ℕ)
    (size : ∀ i j, i+j=S → i<j → f i j ≠ f j i → i ≤ g ∧ 3*g+1 ≤ S)
    (eq : ∀ k, g < k → k ≤ 2*g+1 → k ≤ S → pair (S-k) S f = 0) :
    ∀ i j, i+j=S → f i j = f j i := by
  by_cases hs : 3*g+1 ≤ S
  · let w (i : ℕ) := f (S-i) i - f i (S-i)
    have e (k) (hk : g < k) (hu : k ≤ 2*g+1) :
        Pascal.series 2 g w (2*(S-k)+2) = 0 := by
      refine Eq.trans ?_ (eq k hk hu (by omega))
      rw [pair_skew]
      let p := fun i => beta (S-k) i (S-i) * (f i (S-i) - f (S-i) i)
      calc
        _ = ∑ i ∈ range (g+1), p i := by
          unfold Pascal.series
          apply sum_congr rfl
          intro i hi
          have := mem_range.mp hi
          unfold p BrownThree.beta w
          rw [Nat.choose_eq_zero_of_lt (by omega : 2*(S-k+1) < 2*(S-i+1)),
            Nat.cast_zero,show 2*(S-k+1)=2*(S-k)+2 by omega,show 2*(i+1)=2+2*i by omega]
          ring
        _ = _ := by
          apply sum_subset
          · intro i hi
            have := mem_range.mp hi
            exact mem_filter.mpr ⟨mem_range.mpr (by omega),by omega⟩
          · intro i hi ho
            have := mt mem_range.mpr ho
            have hl := (mem_filter.mp hi).2
            have hv : f i (S-i) = f (S-i) i := by
              by_contra ne
              have := (size _ _ (by omega) hl ne).1
              omega
            unfold p
            rw [hv,sub_self,mul_zero]
    have test : Pascal.Chain (Pascal.series 2 g w) (2*g+2) (g+1) := by
      refine ⟨fun i => 2*(S-(2*g+1-i))+2,?_,?_⟩
      · intro i hi
        dsimp only
        exact ⟨by omega,Or.inl (e (2*g+1-i) (by omega) (by omega))⟩
      · intro i hi
        dsimp only
        omega
    have z := Pascal.independent (by omega) test
    have sm (i j) (ht : i+j=S) (hl : i<j) : f i j = f j i := by
      by_contra ne
      have hz := z i (size i j ht hl ne).1
      unfold w at hz
      rw [show S-i=j by omega] at hz
      exact ne (sub_eq_zero.mp hz).symm
    intro i j ht
    rcases lt_trichotomy i j with h|rfl|h
    · exact sm i j ht h
    · rfl
    · exact (sm j i (by omega) h).symm
  · intro i j ht
    rcases lt_trichotomy i j with h|rfl|h
    · by_contra ne
      exact hs (size i j ht h ne).2
    · rfl
    · by_contra ne
      exact hs (size j i (by omega) h (Ne.symm ne)).2

/-- There is a forbidden interval between the small coordinate and
the three large coordinates. -/
def Avoids (q : Tensor) (g L : ℕ) : Prop :=
  ∀ k, g < k → k ≤ L → ∀ a b c d, a=k ∨ b=k ∨ c=k ∨ d=k → q a b c d = 0

theorem gap_zero {L : ℕ} (he : Equation n q) (le : 2*g+1 ≤ L) (hg : Avoids q g L) (h : Above q (2*L+1))
    (hb : ∀ a b c d, q a b c d ≠ 0 → a+b+c+d=n ∧
      3*g+1 ≤ a+b ∧ 3*g+1 ≤ b+c ∧ 3*g+1 ≤ c+d) :
    ∀ a b c d, q a b c d = 0 := by
  have off (a b c d) (ht : a+b+c+d≠n) : q a b c d = 0 := by
    by_contra ne
    exact ht (hb a b c d ne).1
  have diag (f : Slice) (S : ℕ)
      (hhi : ∀ i j, 2*L+1 < i+j → f i j = f j i)
      (hz : ∀ i j, f i j ≠ 0 → 3*g+1 ≤ i+j ∧ (i ≤ g ∨ L < i) ∧
        (j ≤ g ∨ L < j))
      (eq : ∀ k, g < k → k ≤ 2*g+1 → k ≤ S → pair (S-k) S f = 0) :
      ∀ i j, i+j=S → f i j = f j i := by
    refine gap_diagonal f S ?_ eq
    intro i j ht hl ne
    have bound : i+j ≤ 2*L+1 := le_of_not_gt (fun h => ne (hhi i j h))
    by_cases hij : f i j = 0
    · have := hz j i (fun e => ne (hij.trans e.symm))
      omega
    · have := hz i j hij
      omega
  have gap (a b c d) (hn : q a b c d ≠ 0) (k) (hk : k=a ∨ k=b ∨ k=c ∨ k=d) :
      k ≤ g ∨ L < k := by
    by_contra! hh
    exact hn (hg k hh.1 hh.2 _ _ _ _ (by omega))
  intro a b c d
  by_cases ht : a+b+c+d=n
  · have left : pair a (a+b) (fun i j => q i j c d) = 0 := by
      apply pair_sym
      apply diag (fun i j => q i j c d) (a+b) (fun i j h' => h.left i j c d h') (fun i j ne =>
        ⟨(hb _ _ _ _ ne).2.1,gap _ _ _ _ ne i (by omega),gap _ _ _ _ ne j (by omega)⟩)
      intro k h₁ h₂ h₃
      have hk := hg k h₁ (h₂.trans le)
      have e := he (a+b-k) k c d (by omega)
      have z : ∀ x y z, q k x y z = 0 := fun _ _ _ => hk _ _ _ _ (by omega)
      rw [hk (a+b-k) k c d (by omega),show a+b-k+k=a+b by omega] at e
      simpa only [pair,z,mul_zero,sum_const_zero,add_zero,zero_add] using e
    have mid : pair a (a+c) (fun i j => q b i j d) = 0 := by
      apply pair_sym
      apply diag (fun i j => q b i j d) (a+c) (fun i j h' => h.mid b i j d h') (fun i j ne =>
        ⟨(hb _ _ _ _ ne).2.2.1,gap _ _ _ _ ne i (by omega),gap _ _ _ _ ne j (by omega)⟩)
      intro k h₁ h₂ h₃
      have hk := hg k h₁ (h₂.trans le)
      have e := he (a+c-k) b k d (by omega)
      have z : ∀ x y z, q x y k z = 0 := fun _ _ _ => hk _ _ _ _ (by omega)
      have w : ∀ x y z, q x k y z = 0 := fun _ _ _ => hk _ _ _ _ (by omega)
      rw [hk (a+c-k) b k d (by omega),show a+c-k+k=a+c by omega] at e
      simpa only [pair,z,w,mul_zero,sum_const_zero,add_zero,zero_add] using e
    have right : pair a (a+d) (fun i j => q b c i j) = 0 := by
      apply pair_sym
      apply diag (fun i j => q b c i j) (a+d) (fun i j h' => h.right b c i j h') (fun i j ne =>
        ⟨(hb _ _ _ _ ne).2.2.2,gap _ _ _ _ ne i (by omega),gap _ _ _ _ ne j (by omega)⟩)
      intro k h₁ h₂ h₃
      have hk := hg k h₁ (h₂.trans le)
      have e := he (a+d-k) b c k (by omega)
      have z : ∀ x y z, q x y z k = 0 := fun _ _ _ => hk _ _ _ _ (by omega)
      rw [hk (a+d-k) b c k (by omega),show a+d-k+k=a+d by omega] at e
      simpa only [pair,z,mul_zero,sum_const_zero,add_zero,zero_add] using e
    simpa only [left,mid,right,add_zero] using he a b c d ht
  · exact off _ _ _ _ ht

#print axioms TasakaFour.Column.gap_zero
end
end TasakaFour.Column
