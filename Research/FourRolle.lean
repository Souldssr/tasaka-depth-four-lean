import BrownIndex

/-!
# A discrete zero-counting lemma for Pascal matrices

Count an exact zero at its node, and a strict change of sign at its
left endpoint. Between any two successive such indices there is one
for the forward difference, with no overlap at the right endpoint.
-/
namespace TasakaFour.Pascal
noncomputable section

def mark (f : ℕ → ℚ) (a : ℕ) : Prop :=
  f a = 0 ∨ (0 < f a ∧ f (a+1) < 0) ∨ (f a < 0 ∧ 0 < f (a+1))

def diff (f : ℕ → ℚ) (a : ℕ) : ℚ := f (a+1) - f a

private theorem neg_mark (f : ℕ → ℚ) (a : ℕ) :
    mark (fun x => -f x) a ↔ mark f a := by
  simp only [mark,neg_eq_zero,neg_pos,neg_neg_iff_pos]
  tauto

private theorem positive {f : ℕ → ℚ} {a b : ℕ} (hab : a < b)
    (ha : mark f a) (hb : mark f b)
    (u : 0 < diff f a) (h : ∀ x, a ≤ x → x < b → ¬ mark (diff f) x) : False := by
  have step (x) (hx : a ≤ x) (hy : x < b) (hp : 0 < diff f x) :
      0 ≤ diff f (x+1) := by
    by_contra! hn
    exact h x hx hy (Or.inr (Or.inl ⟨hp,hn⟩))
  have inc (x) (hx : a < x) (hy : x ≤ b) : 0 < f x ∧ 0 ≤ diff f x := by
    induction x, hx using Nat.le_induction with
    | base =>
      refine ⟨?_,step a le_rfl hab u⟩
      unfold diff at u
      rcases ha with hz|⟨hp,hn⟩|⟨hn,hp⟩ <;> linarith
    | succ x hx ih =>
      obtain ⟨hx₁,hx₂⟩ := ih (by omega)
      have hp := lt_of_le_of_ne hx₂ (fun e => h x (by omega) (by omega) (Or.inl e.symm))
      refine ⟨?_,step x (by omega) (by omega) hp⟩
      unfold diff at hp
      linarith
  obtain ⟨hb₁,hb₂⟩ := inc b hab le_rfl
  unfold diff at hb₂
  rcases hb with hz|⟨hp,hn⟩|⟨hn,hp⟩ <;> linarith

theorem rolle {f : ℕ → ℚ} {a b : ℕ} (hab : a < b) (ha : mark f a) (hb : mark f b) :
    ∃ c, a ≤ c ∧ c < b ∧ mark (diff f) c := by
  by_contra! h
  rcases lt_trichotomy 0 (diff f a) with hp|he|hn
  · exact positive hab ha hb hp h
  · exact h a le_rfl hab (Or.inl he.symm)
  · have e : diff (fun x => -f x) = fun x => -diff f x := by
      funext x
      unfold diff
      ring
    apply positive hab ((neg_mark f a).mpr ha) ((neg_mark f b).mpr hb)
    · rw [e]
      exact neg_pos.mpr hn
    · intro x hx hy
      rw [e,neg_mark]
      exact h x hx hy

def Chain (f : ℕ → ℚ) (low count : ℕ) : Prop :=
  ∃ t : ℕ → ℕ, (∀ i < count, low ≤ t i ∧ mark f (t i)) ∧
    ∀ i, i+1 < count → t i < t (i+1)

theorem next {f : ℕ → ℚ} {low count : ℕ} (h : Chain f low (count+1)) :
    Chain (diff f) low count := by
  classical
  obtain ⟨t,ht,hg⟩ := h
  have step (i) (hi : i < count) : ∃ c, t i ≤ c ∧ c < t (i+1) ∧ mark (diff f) c :=
    rolle (hg i (by omega)) (ht i (by omega)).2 (ht (i+1) (by omega)).2
  let c (i) := if hp : i < count then (step i hp).choose else 0
  have hc (i) (hi : i < count) : t i ≤ c i ∧ c i < t (i+1) ∧ mark (diff f) (c i) := by
    simpa only [c,dite_eq_left hi] using (step i hi).choose_spec
  refine ⟨c,fun i hi => ⟨le_trans (ht i (by omega)).1 (hc i hi).1,(hc i hi).2.2⟩,?_⟩
  intro i hi
  exact lt_of_lt_of_le (hc i (by omega)).2.1 (hc (i+1) hi).1

theorem neg_factor {u v : ℚ} (hu : 0 < u) : u * v < 0 ↔ v < 0 := by
  nth_rw 1 [← mul_zero u]
  rw [mul_lt_mul_iff_of_pos_left hu]

theorem pos_factor {u v : ℚ} (hu : 0 < u) : 0 < u * v ↔ 0 < v := by
  nth_rw 1 [← mul_zero u]
  rw [mul_lt_mul_iff_of_pos_left hu]

theorem rescale {f g : ℕ → ℚ} {b low count : ℕ} (hb : b ≤ low)
    (w : ℕ → ℚ) (hw : ∀ x ≥ low, 0 < w x)
    (he : ∀ x ≥ low, f x = w x * g (x-b)) (h : Chain f low count) :
    Chain g (low-b) count := by
  obtain ⟨t,ht,hg⟩ := h
  refine ⟨fun i => t i - b,?_,?_⟩
  · intro i hi
    obtain ⟨hu,hv⟩ := ht i hi
    dsimp only
    refine ⟨by omega,?_⟩
    have hu' : low ≤ t i + 1 := by omega
    unfold mark at hv ⊢
    rw [he _ hu,he _ hu',show t i + 1 - b = t i - b + 1 by omega] at hv
    have sign (x) (hx : low ≤ x) (y : ℚ) :
        (w x * y < 0 ↔ y < 0) ∧ (0 < w x * y ↔ 0 < y) ∧ (w x * y = 0 ↔ y = 0) := by
      exact ⟨neg_factor (hw x hx),pos_factor (hw x hx),
        by simp [mul_eq_zero,(hw x hx).ne']⟩
    simpa only [(sign _ hu _).1,(sign _ hu _).2.1,(sign _ hu _).2.2,
      (sign _ hu' _).1,(sign _ hu' _).2.1] using hv
  · intro i hi
    dsimp only
    have := hg i hi
    have := (ht i (by omega)).1
    omega

#print axioms TasakaFour.Pascal.rolle
end
end TasakaFour.Pascal
