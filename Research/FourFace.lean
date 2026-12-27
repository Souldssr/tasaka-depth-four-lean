import FourFaceSecond

/-! # A large adjacent difference on the last face -/
namespace TasakaFour.Column
noncomputable section
variable {n m : ℕ} {q : Tensor}

/-- Only differences on the faces containing m are tested. Each
transposed pair accounts for at least half of the total n. -/
structure FaceSym (n m : ℕ) (q : Tensor) : Prop where
  start : ∀ b c d, n ≤ 2*(b+m) → q b m c d = q m b c d
  finish : ∀ b c d, n ≤ 2*(c+d) → q b m c d = q b m d c
  middle : ∀ a b d, n ≤ 2*(b+m) → q a b m d = q a m b d
  last : ∀ a b c, n ≤ 2*(c+m) → q a b c m = q a b m c
  first : ∀ a b c, n ≤ 2*(a+b) → q a b c m = q b a c m

theorem recover_faces (he : Equation n q) (hb : Box n m q) (hn : n < 3*m)
    (ha : ∀ a b c d, q a b c d ≠ 0 → a < m)
    (h : FaceSym n m q) : (∀ b c d, q b m c d = 0) ∧
    (∀ a b d, q a b m d = 0) ∧ (∀ a b c, q a b c m = 0) := by
  have u : ∀ b c d, q b m c d = 0 := by
    refine second_recover he hb hn ?_ h.finish
    intro b c d ht
    rw [h.start b c d ht]
    by_contra ne
    exact (lt_irrefl m) (ha m b c d ne)
  have hc (a b c d : ℕ) (e : q a b c d ≠ 0) : b < m ∧ c ≤ m := by
    have t := hb a b c d e
    have hh : b ≠ m := by
      rintro rfl
      exact e (u a c d)
    omega
  have g (a b d : ℕ) : q a b m d = 0 := by
    by_contra ne
    have t := hb a b m d ne
    by_cases hl : n ≤ 2*(b+m)
    · exact ne ((h.middle a b d hl).trans (u a b d))
    exact ne ((third_sym he hc a b d t.1).trans
      ((h.middle b a d (by omega)).trans (u b a d)))
  refine ⟨u,g,?_⟩
  have low (a b c : ℕ) (hl : n ≤ 2*(c+m)) : q a b c m = 0 :=
    (h.last a b c hl).trans (g a b c)
  have ab (a b c : ℕ) : q a b c m = q b a c m := by
    by_cases hl : n ≤ 2*(a+b)
    · exact h.first a b c hl
    have z (a b : ℕ) (h' : 2*(a+b) < n) : q a b c m = 0 := by
      by_contra e
      have := (hb a b c m e).1
      exact e (low a b c (by omega))
    rw [z a b (by omega),z b a (by omega)]
  have bc (a b c : ℕ) (ht : a+b+c+m=n) : q a b c m = q a c b m := by
    refine jump_detect (fun i j => q a i j m) (b+c) ?_ b c rfl
    intro x y hxy
    have eq := last_face he (fun i j k l h' => (hb i j k l h').2.2.2) x a y (by omega)
    rw [g a y x,jump_vanish (g := fun i j => q i j y m) (fun i j _ => ab i j y),
      neg_zero,zero_sub] at eq
    exact neg_eq_zero.mp eq.symm
  intro a b c
  by_contra ne
  have t := hb a b c m ne
  by_cases hl : n ≤ 2*(c+m)
  · exact ne (low a b c hl)
  exact ne ((bc a b c t.1).trans (low a c b (by omega)))

theorem face_obstruction (he : Equation n q) (hb : Box n m q) (hn : n < 3*m)
    (ha : ∀ a b c d, q a b c d ≠ 0 → a < m)
    (h : ∃ a b c, q a b c m ≠ 0) : ¬ FaceSym n m q := by
  obtain ⟨a,b,c,ne⟩ := h
  exact fun hs => ne ((recover_faces he hb hn ha hs).2.2 a b c)

#print axioms TasakaFour.Column.recover_faces
#print axioms TasakaFour.Column.face_obstruction
end
end TasakaFour.Column
