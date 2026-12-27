import FourGap

/-!
# Recovery of a top diagonal by a later interval of rows

For a nonzero difference of total S < n/2, both complementary indices
r,t must exceed the smaller index, and neither can exceed the larger
one. This bounds both ends of the relevant Pascal minor.
-/
namespace TasakaFour.Column
noncomputable section
open Finset BrownThree
variable {m S r t : ℕ}

theorem interval_diagonal {L U : ℕ} (f : Slice)
    (supp : ∀ i j, i+j=S → i<j → f i j ≠ f j i → L ≤ i ∧ i ≤ U)
    (rows : U + (U-L) + 1 < min r t)
    (hi : min r t + U ≤ S)
    (eq : ∀ k, U < k → k < min r t → pair (S-k) S f = 0) :
    ∀ i j, i+j=S → f i j = f j i := by
  by_cases h : L ≤ U
  · let w (i : ℕ) := f (S-i) i - f i (S-i)
    have e (k) (hk : U < k) (hu : k < min r t) :
        Pascal.series (2*L+2) (U-L) (fun i => w (L+i)) (2*(S-k)+2) = 0 := by
      refine Eq.trans ?_ (eq k hk hu)
      rw [pair_skew]
      let p := fun i => beta (S-k) i (S-i) * (f i (S-i) - f (S-i) i)
      calc
        _ = ∑ i ∈ range (U-L+1), p (L+i) := by
          unfold Pascal.series
          apply sum_congr rfl
          intro i hi'
          have := mem_range.mp hi'
          unfold p BrownThree.beta w
          rw [Nat.choose_eq_zero_of_lt (by omega : 2*(S-k+1) < 2*(S-(L+i)+1)),
            Nat.cast_zero,show 2*(S-k+1)=2*(S-k)+2 by omega,
            show 2*(L+i+1)=2*L+2+2*i by omega]
          ring
        _ = ∑ i ∈ (range (U-L+1)).image (fun i => L+i), p i := by
          rw [sum_image (by intro i _ j _ e; dsimp at e; omega)]
        _ = _ := by
          apply sum_subset
          · intro i hi'
            obtain ⟨j,hj,rfl⟩ := mem_image.mp hi'
            have := mem_range.mp hj
            exact mem_filter.mpr ⟨mem_range.mpr (by omega),by omega⟩
          · intro i hi' ho
            have hl := (mem_filter.mp hi').2
            have hv : f i (S-i) = f (S-i) i := by
              by_contra ne
              have := supp _ _ (by omega) hl ne
              exact ho (mem_image.mpr ⟨i-L,mem_range.mpr (by omega),by omega⟩)
            unfold p
            rw [hv,sub_self,mul_zero]
    have test : Pascal.Chain (Pascal.series (2*L+2) (U-L) (fun i => w (L+i))) (2*U+2) (U-L+1) := by
      refine ⟨fun i => 2*(S-(min r t-1-i))+2,?_,?_⟩
      · intro i hi'
        dsimp only
        exact ⟨by omega,Or.inl (e _ (by omega) (by omega))⟩
      · intro i hi'
        dsimp only
        omega
    have z := Pascal.independent (by omega) test
    have sm (i j) (ht : i+j=S) (hl : i<j) : f i j = f j i := by
      by_contra ne
      have := supp i j ht hl ne
      have hz := z (i-L) (by omega)
      unfold w at hz
      rw [show L+(i-L)=i by omega,show S-i=j by omega] at hz
      exact ne (sub_eq_zero.mp hz).symm
    intro i j ht
    rcases lt_trichotomy i j with h|rfl|h
    · exact sm i j ht h
    · rfl
    · exact (sm j i (by omega) h).symm
  · intro i j ht
    rcases lt_trichotomy i j with hl|rfl|hl
    · by_contra ne
      have := supp i j ht hl ne
      omega
    · rfl
    · by_contra ne
      have := supp j i (by omega) hl (Ne.symm ne)
      omega

theorem late_diagonal {f : Slice}
    (hs : 5*S+2*m+4 ≤ 3*(S+r+t))
    (supp : ∀ i j, i+j=S → i<j → f i j ≠ f j i → j ≤ m ∧ r ≤ j ∧ t ≤ j)
    (eq : max r t ≤ S → ∀ k, S-max r t < k → k < min r t → pair (S-k) S f = 0) :
    ∀ i j, i+j=S → f i j = f j i := by
  by_cases hx : ∃ i j, i+j=S ∧ i<j ∧ f i j ≠ f j i
  · obtain ⟨i,j,hij,hi,he⟩ := hx
    have := supp i j hij hi he
    refine interval_diagonal (L := S-m) (U := S-max r t) f ?_ (by omega) (by omega) (eq (by omega))
    intro a b hab ha hv
    have := supp a b hab ha hv
    omega
  · intro i j ht
    rcases lt_trichotomy i j with h|rfl|h
    · exact not_not.mp (fun hn => hx ⟨i,j,ht,h,hn⟩)
    · rfl
    · exact not_not.mp (fun hn => hx ⟨j,i,by omega,h,Ne.symm hn⟩)

#print axioms TasakaFour.Column.late_diagonal
end
end TasakaFour.Column
