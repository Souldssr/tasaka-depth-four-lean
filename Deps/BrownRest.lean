import BrownPoly

/- Alternative to comparing factorial-normalised coefficients.
   The two-variable remainder is forced to vanish on the integer grid. -/
namespace BrownThree
noncomputable section

abbrev PairFun := ℂ → ℂ → ℂ

structure Rest (k : PairFun) : Prop where
  flip : ∀ x y, k (-x) y = k x y
  anti : ∀ x y, k x y + k y x = 0
  rel : ∀ x y z, k (x+y) z + k (x-y) z + (k (y+z) x + k (y-z) x) +
    (k (z+x) y + k (z-x) y) = 0

variable {k : PairFun}

theorem Rest.zero (hk : Rest k) (x : ℂ) : k x 0 = 0 := by
  have h := hk.rel x 0 0
  simp only [add_zero,sub_zero,zero_add,zero_sub,hk.flip] at h
  linear_combination (h - 2 * hk.anti 0 x) / 2

private theorem Rest.row (hk : Rest k) (s : ℕ)
    (ih : ∀ m n : ℕ, m+n < s+2 → k m n = 0) (a b : ℕ) (hab : a+b=s) :
    k ((a:ℂ)+1) ((b:ℂ)+1) = (a+1:ℂ)*k 1 ((s:ℂ)+1) := by
  induction a generalizing b with
  | zero =>
    rw [Nat.zero_add] at hab
    subst s
    simp
  | succ a ha =>
    have h := hk.rel (a+1) 1 (b+1)
    have hu : k (b-a:ℂ) 1 = 0 := by
      rcases le_total a b with he|he
      · simpa [Nat.cast_sub he] using ih (b-a) 1 (by omega)
      · rw [← neg_sub, hk.flip]
        simpa [Nat.cast_sub he] using ih (a-b) 1 (by omega)
    have h1 : k (a:ℂ) (b+1:ℂ) = 0 := by simpa using ih a (b+1) (by omega)
    have h2 : k (b:ℂ) (a+1:ℂ) = 0 := by simpa using ih b (a+1) (by omega)
    have he : (b:ℂ)+1+(a+1) = (s:ℂ)+1 := by
      rw [← hab]
      push_cast
      ring
    rw [add_sub_cancel_right, show (1:ℂ)+(b+1) = b+1+1 by ring,
      show (1:ℂ)-(b+1) = -b by ring,hk.flip,he,
      show (b:ℂ)+1-(a+1) = b-a by ring,h1,h2,hu] at h
    have hc := ha (b+1) (by omega)
    rw [Nat.cast_add,Nat.cast_one] at hc
    rw [Nat.cast_succ]
    linear_combination h + hc - hk.anti ((b:ℂ)+1+1) (a+1) - hk.anti ((s:ℂ)+1) 1

theorem Rest.grid (hk : Rest k) (m n : ℕ) : k m n = 0 := by
  suffices ∀ d m n : ℕ, m+n=d → k m n = 0 from this (m+n) m n rfl
  intro d
  induction d using Nat.strong_induction_on with
  | h d ih =>
    intro a b hab
    cases a with
    | zero =>
      rw [Nat.cast_zero]
      linear_combination hk.anti 0 b - hk.zero b
    | succ a =>
      cases b with
      | zero => rw [Nat.cast_zero]; exact hk.zero _
      | succ b =>
        let s := a+b
        have low (i j : ℕ) (h : i+j<s+2) : k i j = 0 :=
          ih (i+j) (by unfold s at h; omega) i j rfl
        have hc := hk.row s low s 0 (Nat.add_zero s)
        rw [Nat.cast_zero,zero_add] at hc
        have hn : (s:ℂ) + 1 + 1 ≠ 0 := by
          exact_mod_cast (show s+1+1 ≠ 0 by omega)
        have hz : k 1 (s+1:ℂ) = 0 := by
          apply (mul_eq_zero.mp (show ((s:ℂ)+1+1)*k 1 (s+1:ℂ) = 0 by
            linear_combination hk.anti ((s:ℂ)+1) 1 - hc)).resolve_left hn
        rw [Nat.cast_succ,Nat.cast_succ,hk.row s low a b rfl,hz,mul_zero]

theorem Rest.vanish (hk : Rest k)
    (hp : ∀ a b : Four, Poly a → Poly b → Poly (fun x => k (a x) (b x))) :
    ∀ x y, k x y = 0 := by
  have line : ∀ i : Fin 4, Poly1 (fun t => (fun _ : Fin 4 => t) i) :=
    fun _ => ⟨Polynomial.X,fun t => by simp⟩
  intro x y
  have py : Poly1 (fun t => k x t) :=
    (hp _ _ (Poly.cn x) (Poly.var 0)).line (u := fun t _ => t) line
  refine py.naturals (fun n => ?_) y
  have px : Poly1 (fun t => k t n) :=
    (hp _ _ (Poly.var 0) (Poly.cn n)).line (u := fun t _ => t) line
  exact px.naturals (fun m => hk.grid m n) x

end
end BrownThree
