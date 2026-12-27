import BrownCircle

namespace BrownThree
noncomputable section
variable {f : Tri} {x y z : ℂ}

def Unit3 (x y z : ℂ) : Prop := ‖x‖ = 1 ∧ ‖y‖ = 1 ∧ ‖z‖ = 1

private theorem set_third (hz' : ∀ a b c, f a b (-c) = f a b c)
    (h : Unit3 x y z) (ha : 0 ≤ corr x y)
    (hb : |corr y z| ≤ corr x y) (hc : |corr x z| ≤ corr x y) :
    ∃ X Y Z, Unit3 X Y Z ∧ Short X Y Z ∧ f X Y Z = f x y z := by
  rcases h with ⟨hx,hy,hz⟩
  rcases le_total (corr y z) (corr x z) with e|e
  · exact ⟨x,y,z,⟨hx,hy,hz⟩,short_of_corr hx hy hz ha hb hc e,rfl⟩
  · have hn : ‖-z‖ = 1 := by rw [norm_neg,hz]
    refine ⟨x,y,-z,⟨hx,hy,hn⟩,short_of_corr hx hy hn ha ?_ ?_ ?_,hz' x y z⟩
    · rwa [corr_neg_right,abs_neg]
    · rwa [corr_neg_right,abs_neg]
    · rwa [corr_neg_right,corr_neg_right,neg_le_neg_iff]

private theorem set_first (hx' : ∀ a b c, f (-a) b c = f a b c)
    (hz' : ∀ a b c, f a b (-c) = f a b c) (h : Unit3 x y z)
    (hb : |corr y z| ≤ |corr x y|) (hc : |corr z x| ≤ |corr x y|) :
    ∃ X Y Z, Unit3 X Y Z ∧ Short X Y Z ∧ f X Y Z = f x y z := by
  rw [corr_comm z x] at hc
  rcases le_total 0 (corr x y) with ha|ha
  · rw [abs_of_nonneg ha] at hb hc
    exact set_third hz' h ha hb hc
  · rw [abs_of_nonpos ha] at hb hc
    have hn : Unit3 (-x) y z := ⟨by rw [norm_neg,h.1], h.2⟩
    rw [← hx' x y z]
    apply set_third hz' hn
    · rw [corr_neg_left]
      exact neg_nonneg.mpr ha
    · rwa [corr_neg_left]
    · rwa [corr_neg_left,corr_neg_left,abs_neg]

/-- Cyclically permute and change signs without changing the value. -/
theorem arrange (hcyc : ∀ a b c, f a b c = f c a b)
    (hx' : ∀ a b c, f (-a) b c = f a b c)
    (hz' : ∀ a b c, f a b (-c) = f a b c) (h : Unit3 x y z) :
    ∃ X Y Z, Unit3 X Y Z ∧ Short X Y Z ∧ f X Y Z = f x y z := by
  rcases le_total |corr y z| |corr x y| with e|e
  · rcases le_total |corr z x| |corr x y| with a|a
    · exact set_first hx' hz' h e a
    · rw [hcyc x y z]
      exact set_first hx' hz' ⟨h.2.2,h.1,h.2.1⟩ a (e.trans a)
  · rcases le_total |corr z x| |corr y z| with a|a
    · rw [← hcyc y z x]
      exact set_first hx' hz' ⟨h.2.1,h.2.2,h.1⟩ a e
    · rw [hcyc x y z]
      exact set_first hx' hz' ⟨h.2.2,h.1,h.2.1⟩ (e.trans a) a

end
end BrownThree
