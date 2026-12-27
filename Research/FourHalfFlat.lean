import FourOuterPair
import FourBalanced

/-!
# The exact half boundary

At total n=2S every bracket that can occur with adjacent
differences confined to sums at most S is supported in three
consecutive indices. The low-input theorem then applies.
-/
namespace TasakaFour.Column
noncomputable section
variable {n m S : ℕ} {q : Tensor}

theorem bracket_at_max (he : Equation n q) (hb : Box n m q) (h : Above q S)
    (hs : n=2*S) {x i j d : ℕ} (ne : bracket q x i j d ≠ 0)
    (hi : i ≤ x) (hj : j ≤ x) (hd : d ≤ x) :
    S/2-1 ≤ x ∧ S/2-1 ≤ i ∧ S/2-1 ≤ j ∧ S/2-1 ≤ d ∧
    x ≤ S/2+1 ∧ i ≤ S/2+1 ∧ j ≤ S/2+1 ∧ d ≤ S/2+1 := by
  have := bracket_limits he hb h ne
  have := outer_half he hb h hs.ge x i j d ne
  have := (bracket_bound hb x i j d ne).1
  omega

/-- Jacobi lets any specified occurrence of the maximum lead. -/
theorem bracket_in_interval {l u : ℕ}
    (p : ∀ x i j d, bracket q x i j d ≠ 0 → i ≤ x → j ≤ x → d ≤ x →
      l ≤ x ∧ l ≤ i ∧ l ≤ j ∧ l ≤ d ∧ x ≤ u ∧ i ≤ u ∧ j ≤ u ∧ d ≤ u)
    {x i j d : ℕ} (ne : bracket q x i j d ≠ 0) :
    l ≤ x ∧ l ≤ i ∧ l ≤ j ∧ l ≤ d ∧ x ≤ u ∧ i ≤ u ∧ j ≤ u ∧ d ≤ u := by
  by_contra bad
  have z (a b c t : ℕ) (e : b ≤ a ∧ c ≤ a ∧ t ≤ a)
      (e' : ¬(l ≤ a ∧ l ≤ b ∧ l ≤ c ∧ l ≤ t ∧ a ≤ u ∧ b ≤ u ∧ c ≤ u ∧ t ≤ u)) :
      bracket q a b c t = 0 := by
    by_contra h
    exact e' (p a b c t h e.1 e.2.1 e.2.2)
  rcases (show (i ≤ x ∧ j ≤ x ∧ d ≤ x) ∨ (x ≤ i ∧ j ≤ i ∧ d ≤ i) ∨
      (x ≤ j ∧ i ≤ j ∧ d ≤ j) ∨ (x ≤ d ∧ i ≤ d ∧ j ≤ d) by omega) with hx|hi|hj|hd
  · exact ne (z _ _ _ _ hx bad)
  · apply ne
    rw [bracket_swap,z i x j d hi (by omega),neg_zero]
  · have e := bracket_rotate q x i j d
    rw [bracket_swap q i j,z j i x d (by omega) (by omega),z j x i d hj (by omega)] at e
    exact ne (by linarith)
  · apply ne
    rw [bracket_last q d x i j,z d j x i (by omega) (by omega),z d j i x (by omega) (by omega),
      z d x i j hd (by omega),z d i x j (by omega) (by omega)]
    ring

theorem half_balanced {w : Rows n} (hq : Vanishes (Z n) w) (h : Above (values w) S)
    (hs : n=2*S) : Balanced (S/2-1) 2 w := by
  have p {x i j d : ℕ} (e : bracket (values w) x i j d ≠ 0) := bracket_in_interval (q := values w) (l := S/2-1) (u := S/2+1)
    (fun _ _ _ _ ne => bracket_at_max (equation_of_column hq) (unbounded_box w) h hs ne) e
  constructor <;> intro i j k a ne <;> rw [allBrackets_values] at ne
  · have := p ne
    omega
  · have := p ne
    have := (bracket_bound (unbounded_box w) _ _ _ _ ne).1
    omega

theorem half_flat {w : Rows n} (hq : Vanishes (Z n) w) (h : Above (values w) S)
    (hs : n=2*S) (hn : 48 ≤ n) : allBrackets n w = 0 :=
  (half_balanced hq h hs).zero hq (by omega)

#print axioms TasakaFour.Column.half_balanced
#print axioms TasakaFour.Column.half_flat
end
end TasakaFour.Column
