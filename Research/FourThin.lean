import FourGap

/-!
# Descent with a smaller bound on the number of skew coefficients

To move below n = 3m it suffices to monitor differences on triples of
large labels. The condition is automatic for n + 1 ≥ 3m.
-/
namespace TasakaFour.Column
noncomputable section
open Finset
variable {n m p S r t : ℕ} {q : Tensor} {f : Slice}

/-- The two complementary coordinates are r and t. -/
def Thin (m r t : ℕ) (f : Slice) : Prop :=
  ∀ i j, i < j → j + max 1 (min r t) ≤ m → f i j = f j i

structure SparseEdge (q : Tensor) (m : ℕ) : Prop where
  left : ∀ c d, 0 < c → 0 < d → Thin m c d (fun i j => q i j c d)
  mid : ∀ a d, 0 < d → Thin m a d (fun i j => q a i j d)
  right : ∀ a b, Thin m a b (fun i j => q a b i j)

/-- Split the allowed smaller indices at the smaller complementary
label. When i is above this split, the entire second interval can be
numbered starting just after the first one. -/
theorem thin_diagonal (hs : m+p < S) (hn : S+r+t+p=3*m) (hp : 3*p ≤ m)
    (ht : Thin m r t f)
    (supp : ∀ i j, i+j=S → i<j → f i j ≠ f j i → j ≤ m ∧ r ≤ m ∧ t ≤ m ∧
      (i ≤ r → i ≤ t → r ≤ j ∧ t ≤ j))
    (eq : ∀ k, k < S-m → k < max 1 (min r t) → pair (S-k) S f = 0) :
    ∀ i j, i+j=S → f i j = f j i := by
  classical
  apply diagonal
  let s := (range (S+1)).filter fun i => i < S-i ∧ f i (S-i) ≠ f (S-i) i
  have facts (i) (hi : i ∈ s) :
      i < S-i ∧ S-i ≤ m ∧ max r t ≤ m ∧
      m-(S-i) < max 1 (min r t) ∧ (i ≤ min r t → max r t ≤ S-i) := by
    obtain ⟨_,hl,hd⟩ := mem_filter.mp hi
    obtain ⟨hj,hr,hv,hg⟩ := supp i (S-i) (by omega) hl hd
    have := mt (ht _ _ hl) hd
    omega
  have cw : s.card ≤ max 1 (min r t) := by
    rw [← card_range (max 1 (min r t))]
    apply card_le_card_of_injOn (fun i => m-(S-i))
    · intro i hi
      exact mem_range.mpr (facts i hi).2.2.2.1
    · intro i hi j hj he
      change m-(S-i)=m-(S-j) at he
      have := facts i hi
      have := facts j hj
      omega
  let code (i : ℕ) := if i ≤ min r t ∨ 2*m ≤ S+2*p then m-(S-i)
                     else m-max r t+(i-min r t)
  have first (i) (hi : i ∈ s) (hl : i ≤ min r t) : m-(S-i) < S-m := by
    have := facts i hi
    omega
  have cs : s.card ≤ S-m := by
    rw [← card_range (S-m)]
    apply card_le_card_of_injOn code
    · intro i hi
      have := facts i hi
      apply mem_range.mpr
      unfold code
      split
      next h => rcases h with h|h
                · exact first i hi h
                · omega
      next => omega
    · intro i hi j hj he
      have := facts i hi
      have := facts j hj
      unfold code at he
      split at he <;> split at he <;> omega
  intro k hk
  change k < s.card at hk
  exact eq k (lt_of_lt_of_le hk cs) (lt_of_lt_of_le hk cw)

theorem sparse_near (h : Box n m q) (hn : 3*m ≤ n+1) : SparseEdge q m := by
  have z (a b c d) (h₀ : a+b+c+d ≠ n ∨ m < a ∨ m < b ∨ m < c ∨ m < d) :
      q a b c d = 0 := by
    by_contra he
    have := h a b c d he
    omega
  constructor
  · intro c d _ _ i j hi hj
    dsimp only
    rw [z i j c d (by omega),z j i c d (by omega)]
  · intro a d _ i j hi hj
    dsimp only
    rw [z a i j d (by omega),z a j i d (by omega)]
  · intro a b i j hi hj
    dsimp only
    rw [z a b i j (by omega),z a b j i (by omega)]

#print axioms TasakaFour.Column.thin_diagonal
end
end TasakaFour.Column
