import FourLate
import FourEdgeStep

/-! # Descending below half the total using the later rows -/
namespace TasakaFour.Column
noncomputable section
variable {q : Tensor} {m n p S : ℕ}

theorem peel_late (he : Equation n q) (hb : Box n m q)
    (hs : 5*S+2*m+4 ≤ 3*n) (hl : 2*S < n) (h : Above q S) :
    Above q (S-1) := by
  have z (a b c d i j : ℕ)
      (hp : i ≤ a ∧ i ≤ b ∧ i ≤ c ∧ i ≤ d ∧ S < i+j)
      (hj : j=a ∨ j=b ∨ j=c ∨ j=d) : q a b c d = 0 := by
    by_contra e
    obtain ⟨_,_,_,_,_,hu⟩ := limits he h hb a b c d e
    have hi : i ≤ a ∧ i ≤ b ∧ i ≤ c ∧ i ≤ d := by omega
    have := hu i hi.1 hi.2.1 hi.2.2.1 hi.2.2.2
    omega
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
    · refine late_diagonal (m := m) (S := S) (r := c) (t := d) (f := fun i j => q i j c d) (by omega)
        ?_ ?_ a b (by omega)
      · intro i j hij hi hne
        change q i j c d ≠ q j i c d at hne
        by_cases hq : q i j c d = 0
        · have hg := limits he h hb j i c d (fun ne => hne (hq.trans ne.symm))
          obtain ⟨_,h₁,h₂,h₃,h₄,hu⟩ := hg
          have := hu (min i (min c d)) (by omega) (by omega) (by omega) (by omega)
          omega
        · obtain ⟨_,h₁,h₂,h₃,h₄,hu⟩ := limits he h hb i j c d hq
          have := hu (min i (min c d)) (by omega) (by omega) (by omega) (by omega)
          omega
      · intro hm k hk hk'
        have eq := he (S-k) k c d (by omega)
        rw [z _ _ _ _ (S-max c d+1) (max c d) (by omega) (by omega), M _ _ _ _ (by omega), R _ _ _ _ (by omega),
          show S-k+k=S by omega] at eq
        simpa only [zero_add,add_zero] using eq
    · rw [off _ _ _ _ et, off _ _ _ _ (by omega)]
  · intro a b c d hsum
    by_cases e : S < b+c
    · exact h.mid a b c d e
    by_cases et : a+b+c+d=n
    · refine late_diagonal (m := m) (S := S) (r := a) (t := d) (f := fun i j => q a i j d) (by omega)
        ?_ ?_ b c (by omega)
      · intro i j hij hi hne
        change q a i j d ≠ q a j i d at hne
        by_cases hq : q a i j d = 0
        · have hg := limits he h hb a j i d (fun ne => hne (hq.trans ne.symm))
          obtain ⟨_,h₁,h₂,h₃,h₄,hu⟩ := hg
          have := hu (min i (min a d)) (by omega) (by omega) (by omega) (by omega)
          omega
        · obtain ⟨_,h₁,h₂,h₃,h₄,hu⟩ := limits he h hb a i j d hq
          have := hu (min i (min a d)) (by omega) (by omega) (by omega) (by omega)
          omega
      · intro hm k hk hk'
        have eq := he (S-k) a k d (by omega)
        rw [z _ _ _ _ (S-max a d+1) (max a d) (by omega) (by omega), L _ _ _ _ (by omega), R _ _ _ _ (by omega),
          show S-k+k=S by omega] at eq
        simpa only [zero_add,add_zero] using eq
    · rw [off _ _ _ _ et, off _ _ _ _ (by omega)]
  · intro a b c d hsum
    by_cases e : S < c+d
    · exact h.right a b c d e
    by_cases et : a+b+c+d=n
    · refine late_diagonal (m := m) (S := S) (r := a) (t := b) (f := fun i j => q a b i j) (by omega)
        ?_ ?_ c d (by omega)
      · intro i j hij hi hne
        change q a b i j ≠ q a b j i at hne
        by_cases hq : q a b i j = 0
        · have hg := limits he h hb a b j i (fun ne => hne (hq.trans ne.symm))
          obtain ⟨_,h₁,h₂,h₃,h₄,hu⟩ := hg
          have := hu (min i (min a b)) (by omega) (by omega) (by omega) (by omega)
          omega
        · obtain ⟨_,h₁,h₂,h₃,h₄,hu⟩ := limits he h hb a b i j hq
          have := hu (min i (min a b)) (by omega) (by omega) (by omega) (by omega)
          omega
      · intro hm k hk hk'
        have eq := he (S-k) a b k (by omega)
        rw [z _ _ _ _ (S-max a b+1) (max a b) (by omega) (by omega), L _ _ _ _ (by omega), M _ _ _ _ (by omega),
          show S-k+k=S by omega] at eq
        simpa only [zero_add,add_zero] using eq
    · rw [off _ _ _ _ et, off _ _ _ _ (by omega)]

theorem late_zero (he : Equation n q) (hb : Box n m q)
    (hs : 5*S+2*m+4 ≤ 3*n) (hl : 2*S < n) (h : Above q S) :
    ∀ a b c d, q a b c d = 0 := by
  have down : ∀ t, t ≤ S → Above q t → Above q 0 := by
    intro t
    induction t with
    | zero => exact fun _ h => h
    | succ t ih =>
      intro h' g
      exact ih (by omega) (peel_late he hb (by omega) (by omega) g)
  have h₀ := down S le_rfl h
  intro a b c d
  by_contra ne
  obtain ⟨ht,_,_,_,_,hu⟩ := limits he h₀ hb a b c d ne
  have := hu 0 (by omega) (by omega) (by omega) (by omega)
  omega

theorem sparse_zero (he : Equation n q) (hb : Box n m q) (hn : n+p=3*m)
    (hz : ∀ a b c, q a b c 0 = 0) (hp : 4*p+2 ≤ m) (edge : SparseEdge q m) :
    ∀ a b c d, q a b c d = 0 :=
  late_zero (S := m+p) he hb (by omega) (by omega)
    (edge_above he hb hn hz (by omega) edge)

#print axioms TasakaFour.Column.late_zero
#print axioms TasakaFour.Column.sparse_zero
end
end TasakaFour.Column
