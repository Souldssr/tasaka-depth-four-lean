import FourGap

/-! # Two systems for a difference supported in an interval

The low rows use the falling factorial moments.  Rows beyond the
interval give a consecutive block of Pascal columns.
-/
namespace TasakaFour.Column
noncomputable section
open Finset BrownThree
variable {S l h : ℕ} {f : Slice}

def Band (f : Slice) (S l h : ℕ) : Prop :=
  ∀ i j, i+j=S → i<j → f i j ≠ f j i → l ≤ i ∧ i ≤ l+h

theorem Band.initial (p : Band f S l h)
    (eq : ∀ k, k ≤ h → pair (S-k) S f = 0) :
    ∀ i j, i+j=S → f i j = f j i := by
  apply diagonal
  intro k hk
  have sz : ((range (S+1)).filter fun i =>
      i < S-i ∧ f i (S-i) ≠ f (S-i) i).card ≤ h+1 := by
    refine le_trans (card_le_card_of_injOn (s := (range (S+1)).filter fun i =>
      i < S-i ∧ f i (S-i) ≠ f (S-i) i) (t := range (h+1)) (fun i => i-l) ?_ ?_) (card_range _).le
    · intro i hi
      obtain ⟨_,hl,hn⟩ := mem_filter.mp hi
      have := p i (S-i) (by omega) hl hn
      exact mem_range.mpr (show i-l < h+1 by omega)
    · intro i hi j hj he
      obtain ⟨_,hil,hin⟩ := mem_filter.mp hi
      obtain ⟨_,hjl,hjn⟩ := mem_filter.mp hj
      have := p i (S-i) (by omega) hil hin
      have := p j (S-j) (by omega) hjl hjn
      change i-l=j-l at he
      omega
  exact eq k (by omega)

theorem Band.shifted (p : Band f S l h) (hs : 2*l+3*h+1 ≤ S)
    (eq : ∀ k, l+h < k → k ≤ l+2*h+1 → pair (S-k) S f = 0) :
    ∀ i j, i+j=S → f i j = f j i := by
  let w (i : ℕ) := f (S-(l+i)) (l+i) - f (l+i) (S-(l+i))
  have e (k : ℕ) (hk : l+h < k) (hu : k ≤ l+2*h+1) :
      Pascal.series (2*l+2) h w (2*(S-k)+2) = 0 := by
    refine Eq.trans ?_ (eq k hk hu)
    rw [pair_skew]
    let v := fun i => beta (S-k) i (S-i) * (f i (S-i) - f (S-i) i)
    let R := (range (h+1)).image (fun i => l+i)
    calc
      _ = ∑ i ∈ R, v i := by
        unfold R Pascal.series
        rw [sum_image (by intro i _ j _; exact Nat.add_left_cancel)]
        apply sum_congr rfl
        intro i hi
        have := mem_range.mp hi
        unfold v BrownThree.beta w
        rw [Nat.choose_eq_zero_of_lt (by omega : 2*(S-k+1) < 2*(S-(l+i)+1)),
          Nat.cast_zero,show 2*(S-k+1)=2*(S-k)+2 by omega,
          show 2*(l+i+1)=2*l+2+2*i by omega]
        ring
      _ = _ := by
        apply sum_subset
        · intro i hi
          obtain ⟨a,ha,rfl⟩ := mem_image.mp hi
          have := mem_range.mp ha
          exact mem_filter.mpr ⟨mem_range.mpr (by omega),by omega⟩
        · intro i hi ho
          have hl := (mem_filter.mp hi).2
          have hv : f i (S-i) = f (S-i) i := by
            by_contra ne
            have := p i (S-i) (by omega) hl ne
            exact ho (mem_image.mpr ⟨i-l,mem_range.mpr (by omega),by omega⟩)
          unfold v
          rw [hv,sub_self,mul_zero]
  have test : Pascal.Chain (Pascal.series (2*l+2) h w) (2*(l+h)+2) (h+1) := by
    refine ⟨fun i => 2*(S-(l+2*h+1-i))+2,?_,?_⟩
    · intro i hi
      dsimp only
      exact ⟨by omega,Or.inl (e (l+2*h+1-i) (by omega) (by omega))⟩
    · intro i hi
      dsimp only
      omega
  have z := Pascal.independent (by omega) test
  have sm (i j) (ht : i+j=S) (hl : i<j) : f i j = f j i := by
    by_contra ne
    have := p i j ht hl ne
    have hz := z (i-l) (by omega)
    unfold w at hz
    rw [show l+(i-l)=i by omega,show S-i=j by omega] at hz
    exact ne (sub_eq_zero.mp hz).symm
  intro i j ht
  rcases lt_trichotomy i j with h|rfl|h
  · exact sm i j ht h
  · rfl
  · exact (sm j i (by omega) h).symm

#print axioms TasakaFour.Column.Band.initial
#print axioms TasakaFour.Column.Band.shifted
end
end TasakaFour.Column
