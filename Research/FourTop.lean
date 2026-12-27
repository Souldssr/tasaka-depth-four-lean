import FourSeparation
import FourColumnEq

/-! # Detecting the last nonzero binomial differences -/
namespace TasakaFour.Column
noncomputable section
open Finset BrownThree

/-- Above a chosen sum S all three adjacent transpositions act trivially. -/
structure Above (q : Tensor) (S : ℕ) : Prop where
  left : ∀ a b c d, S < a+b → q a b c d = q b a c d
  mid : ∀ a b c d, S < b+c → q a b c d = q a c b d
  right : ∀ a b c d, S < c+d → q a b c d = q a b d c

/-- A word with one entry whose sum with every other entry is above
the cutoff can be moved to a row where all three differences vanish. -/
theorem large_entry {n S : ℕ} {q : Tensor} (he : Equation n q)
    (h : Above q S) (a b c d : ℕ) (ht : a+b+c+d=n)
    (hb : S < a+b) (hc : S < a+c) (hd : S < a+d) :
    q a b c d = 0 ∧ q b a c d = 0 ∧ q b c a d = 0 ∧ q b c d a = 0 := by
  have z := he a b c d ht
  have l : pair a (a+b) (fun i j => q i j c d) = 0 :=
    pair_sym (g := fun i j => q i j c d) (fun i j _ => h.left i j c d (by omega)) _
  have m : pair a (a+c) (fun i j => q b i j d) = 0 :=
    pair_sym (g := fun i j => q b i j d) (fun i j _ => h.mid b i j d (by omega)) _
  have r : pair a (a+d) (fun i j => q b c i j) = 0 :=
    pair_sym (g := fun i j => q b c i j) (fun i j _ => h.right b c i j (by omega)) _
  rw [l,m,r,add_zero,add_zero,add_zero] at z
  rw [← h.right b c a d hd,← h.mid b a c d hc,← h.left a b c d hb]
  exact ⟨z,z,z,z⟩

/-- An interpolation criterion on one diagonal. Only the count of
nonzero differences occurs in the hypothesis. -/
theorem diagonal (g : Slice) (S : ℕ)
    (eq : ∀ k, k < ((range (S+1)).filter fun i => i < S-i ∧
      g i (S-i) ≠ g (S-i) i).card → pair (S-k) S g = 0) :
    ∀ i j, i+j=S → g i j = g j i := by
  classical
  let s := (range (S+1)).filter fun i => i < S-i ∧ g i (S-i) ≠ g (S-i) i
  let w := fun i => g i (S-i) - g (S-i) i
  have sm (i) (hi : i ∈ s) : i < S-i := (mem_filter.mp hi).2.1
  have sc : s.card ≤ S := by
    rw [← card_range S]
    apply card_le_card
    intro i hi
    have hi' := sm i hi
    rw [mem_range]
    omega
  have hv : ∀ k < s.card, ∑ i ∈ s, beta (S-k) i (S-i) * w i = 0 := by
    intro k hk
    refine Eq.trans ?_ (eq k hk)
    rw [pair_skew]
    apply sum_subset
    · intro i hi
      exact mem_filter.mpr ⟨(mem_filter.mp hi).1,sm i hi⟩
    · intro i hi he
      have h : g i (S-i) = g (S-i) i := by
        by_contra h
        exact he (mem_filter.mpr ⟨(mem_filter.mp hi).1,(mem_filter.mp hi).2,h⟩)
      simp [w,h]
  have hs := Moments.beta_separate S s w sm sc hv
  have hlt (i j : ℕ) (e : i+j=S) (hij : i < j) : g i j = g j i := by
    have h : S-i=j := by omega
    by_contra hh
    have hi : i ∈ s := mem_filter.mpr ⟨mem_range.mpr (by omega),by rw [h]; exact ⟨hij,hh⟩⟩
    have h0 := hs i hi
    exact hh (by simpa [w,h,sub_eq_zero] using h0)
  intro i j e
  rcases lt_trichotomy i j with lt|rfl|gt
  · exact hlt i j e lt
  · rfl
  · exact (hlt j i (by omega) gt).symm

/-- If the diagonal has sum S, each possible larger entry j consumes
one of the available orders 0 through min(S-m,r,t)-1. -/
theorem top_diagonal {m S r t : ℕ} {g : Slice} (hS : m < S)
    (hN : 3*m ≤ S+r+t)
    (supp : ∀ i j, i+j=S → i<j → g i j ≠ g j i → j ≤ m ∧ r ≤ m ∧ t ≤ m ∧
      (i ≤ r → i ≤ t → r ≤ j ∧ t ≤ j))
    (eq : ∀ k, k < S-m → k < r → k < t → pair (S-k) S g = 0) :
    ∀ i j, i+j=S → g i j = g j i := by
  classical
  apply diagonal
  let s := (range (S+1)).filter fun i => i < S-i ∧ g i (S-i) ≠ g (S-i) i
  have hb (i) (hi : i ∈ s) : S-i ≤ m ∧ m-(S-i) < min (S-m) (min r t) := by
    obtain ⟨_,hl,hd⟩ := mem_filter.mp hi
    have hg := supp i (S-i) (by omega) hl hd
    omega
  have sz : s.card ≤ min (S-m) (min r t) := by
    rw [← card_range (min (S-m) (min r t))]
    apply card_le_card_of_injOn (fun i => m-(S-i))
    · intro i hi
      exact mem_range.mpr (hb i hi).2
    · intro i hi j hj he
      have hi₁ := (mem_filter.mp hi).2.1
      have hj₁ := (mem_filter.mp hj).2.1
      have hi₂ := (hb i hi).1
      have hj₂ := (hb j hj).1
      change m - (S-i) = m - (S-j) at he
      omega
  intro k hk
  change k < s.card at hk
  exact eq k (by omega) (by omega) (by omega)

#print axioms TasakaFour.Column.top_diagonal
end
end TasakaFour.Column
