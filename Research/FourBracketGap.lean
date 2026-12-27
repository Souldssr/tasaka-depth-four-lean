import FourBracketPanel

/-! # A sharper obstruction on the last face

If the last active bracket ends far from the commuting boundary,
the previous panel must have a nonzero skew part. Its support has
a gap at both ends. The top panel supplies vanishing binomial
moments for every index in the gap.
-/
namespace TasakaFour.Column
noncomputable section
open Finset
variable {n m S t s u : ℕ} {q : Tensor}

theorem LastBracket.far_bound (p : LastBracket q m t)
    (he : Equation n q) (hb : Box n m q) (h : Above q (m+u))
    (ht : u+2 < t) (hs : m+t+s=n) : 3*s ≤ 4*u := by
  by_contra! bad
  let f := panel q m (t-1)
  have bounds (i j : ℕ) (ne : f i j ≠ 0) : i ≤ u ∧ j ≤ u+1 := by
    have := bracket_limits he hb h (show bracket q m i j (t-1) ≠ 0 from ne)
    omega
  have b : Band f (s+1) (s-u) (s-u-1) := by
    intro i j hij lt ne
    by_cases z : f i j = 0
    · have := bounds j i (fun e => ne (z.trans e.symm))
      omega
    · have := bounds i j z
      omega
  have sym : ∀ i j, i+j=s+1 → f i j = f j i := by
    apply b.initial
    intro k hk
    have z (i j : ℕ) (hi : u+1 < i) : f i j = 0 ∧ f j i = 0 := by
      constructor
      · by_contra ne
        have := bounds i j ne
        omega
      · by_contra ne
        have := bounds j i ne
        omega
    obtain ⟨z₁,z₂⟩ := z (s-k+1) k (by omega)
    have v : bracket q m k (s-k) t = 0 := by
      rw [p.symmetric he hb h (by omega)]
      by_contra ne
      have := bracket_limits he hb h ne
      omega
    have e := jump_flip (s-k+1) k f
    rw [z₁,z₂,zero_add,zero_add,show s-k+1+k=s+1 by omega] at e
    rw [show s+1-k=s-k+1 by omega,e]
    unfold f
    rw [p.preceding he hb h (by omega) (by omega),v,mul_zero]
  obtain ⟨i,j,ne⟩ := p.1
  have := (bracket_bound hb _ _ _ _ ne).1
  have e := p.preceding he hb h (by omega) (by omega) i j
  have z : jump (j+1) i f = 0 := by
    unfold jump
    apply sum_eq_zero
    intro l hl
    have := mem_range.mp hl
    rw [sym (j+1+i-l) l (by omega),sub_self,mul_zero]
  have pos : 0 < bin (j+1) j := by
    unfold bin
    exact_mod_cast Nat.choose_pos (by omega)
  exact (mul_ne_zero pos.ne' ne) (e.symm.trans z)

theorem bracket_obstruction (he : Equation n q) (hb : Box n m q) (h : Above q S)
    (ne : ∃ i j k, bracket q m i j k ≠ 0) :
    n+2*m ≤ 3*S+3 ∨ 3*n+3 ≤ 2*m+4*S := by
  obtain ⟨t,p⟩ := lastBracket_exists hb ne
  obtain ⟨i,j,hi⟩ := p.1
  have := (bracket_bound hb _ _ _ _ hi).1
  have := bracket_limits he hb h hi
  by_cases ht : S+2 < m+t
  · have := p.lt_of_far he hb h (by omega)
    have h' : Above q (m+(S-m)) := by rwa [show m+(S-m)=S by omega]
    have := p.far_bound (s := i+j) he hb h' (by omega) (by omega)
    omega
  omega

theorem LastLayer.sharp_gap {w : Rows n} {A B C D : ℕ}
    (hn : 35 ≤ n) (p : LastLayer w A B C D) (h : Above (values w) S) :
    n+2*D ≤ 3*S+3 ∨ 3*n+3 ≤ 2*D+4*S :=
  bracket_obstruction (equation_of_column p.vanish) p.box h (p.bracket_ne hn)

#print axioms TasakaFour.Column.LastBracket.far_bound
#print axioms TasakaFour.Column.bracket_obstruction
#print axioms TasakaFour.Column.LastLayer.sharp_gap
end
end TasakaFour.Column
