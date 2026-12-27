import FourShearColumn
import FourTied

/-!
# Vanishing under the last transposition in the right kernel

A difference of two rows isolates the middle correction term.
The mixed-parity lemma forces the middle transposition and the
two-letter reflection lemma finishes the proof.
-/
namespace TasakaFour.Column
noncomputable section
variable {n u : ℕ} {q : Tensor}

/-- For the middle transposition with first letter b, only the
last transpositions on the relevant diagonals are needed. -/
theorem middle_from_last (he : Equation n q) (b : ℕ)
    (h₁ : ∀ i j c d, i+j+c+d=n → b ≤ i+j → q i j c d = q i j d c)
    (h₂ : ∀ a c d, b+a+c+d=n → q b a c d = q b a d c)
    (i j k : ℕ) (ht : b+i+j+k=n) : q b i j k = q b j i k := by
  refine Mixed.detect_column (n := i+j+k) (q b) ?_ i j k rfl
  intro a c d t
  have p := he a b c d (by omega)
  have r := he a b d c (by omega)
  have e : pair a (a+b) (fun i j => q i j c d) =
      pair a (a+b) (fun i j => q i j d c) := by
    apply Finset.sum_congr rfl
    intro l hl
    have := Finset.mem_range.mp hl
    dsimp only
    rw [h₁ l _ c d (by omega) (by omega)]
  rw [pair_sym (g := fun i j => q b c i j) (fun _ _ _ => h₂ _ _ _ (by omega)),
    h₁ a b c d (by omega) (by omega),e] at p
  rw [pair_sym (g := fun i j => q b d i j) (fun _ _ _ => h₂ _ _ _ (by omega))] at r
  unfold Mixed.tilt
  linear_combination p - r

theorem LastSym.middle (h : LastSym q) (he : Equation n q) (hb : Box n u q) :
    ∀ a b c d, q a b c d = q a c b d := by
  intro a b c d
  by_cases t : a+b+c+d=n
  · exact middle_from_last he a (fun _ _ _ _ _ _ => h _ _ _ _) (fun _ _ _ _ => h _ _ _ _) b c d t
  have z (a b c d : ℕ) (e : a+b+c+d≠n) : q a b c d = 0 :=
    not_not.mp fun ne => e (hb _ _ _ _ ne).1
  rw [z _ _ _ _ t,z a c b d (by omega)]

theorem LastSym.zero (h : LastSym q) (he : Equation n q) (hb : Box n u q) :
    ∀ a b c d, q a b c d = 0 := by
  have p := h.middle he hb
  intro i j k d
  refine two_symmetric_zero (fun a b c => q a b c d) ?_ (fun a b c => p a b c d) i j k
  intro a b c
  rw [two_eq]
  by_cases t : a+b+c+d=n
  · have r := he a b c d t
    rw [pair_sym (g := fun i j => q b i j d) (fun _ _ _ => p _ _ _ _),
      pair_sym (g := fun i j => q b c i j) (fun _ _ _ => h _ _ _ _),add_zero,add_zero] at r
    exact r
  have z (i j : ℕ) (e : i+j=a+b) : q i j c d = 0 := by
    by_contra ne
    have := (hb _ _ _ _ ne).1
    omega
  rw [z a b rfl,pair_sym (g := fun i j => q i j c d)
    (fun i j e => (z i j e).trans (z j i (by omega)).symm),add_zero]

theorem last_sym_zero {w : Rows n} (hw : Vanishes (Z n) w) (h : LastSym (values w)) :
    w = 0 := by
  funext v
  rw [← values_at w v]
  exact h.zero (equation_of_column hw) (unbounded_box w) _ _ _ _

theorem last_difference {w : Rows n} (hw : Vanishes (Z n) w) (hn : w ≠ 0) :
    ∃ a b c d, a+b+c+d=n ∧ c<d ∧ values w a b c d ≠ values w a b d c := by
  by_contra! ne
  apply hn
  apply last_sym_zero hw
  intro a b c d
  by_cases ht : a+b+c+d=n
  · rcases lt_trichotomy c d with lt|rfl|gt
    · exact ne _ _ _ _ ht lt
    · rfl
    · exact (ne a b d c (by omega) gt).symm
  rw [off_weight w _ _ _ _ ht,off_weight w a b d c (by omega)]

#print axioms TasakaFour.Column.middle_from_last
#print axioms TasakaFour.Column.last_sym_zero
#print axioms TasakaFour.Column.last_difference
end
end TasakaFour.Column
