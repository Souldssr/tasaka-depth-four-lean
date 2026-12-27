import FourJumpInterval

/-! # Removing one small letter by consecutive rows of the Pascal matrix -/
namespace TasakaFour.Column
noncomputable section
open Finset
variable {l w t : ℕ}

def shortRow (a b : ℕ) (f : Slice) : ℚ :=
  ∑ i ∈ range a, bin a i * f (a+b-i) i

/-- For a fixed total, test a sum where one index must lie between l
and l+w. Both inputs to every test are strictly less than l. -/
theorem small_rows (f : Slice) (hs : ∀ i j, i+j=t → f i j ≠ 0 → l ≤ i ∧ i ≤ l+w)
    (hl : l ≤ t) (ht : t+w+2 ≤ 2*l)
    (he : ∀ a b, a+b=t → a<l → b<l → l≤a+w+1 → shortRow a b f = 0) :
    ∀ i j, i+j=t → f i j = 0 := by
  let k := t-(l+w)
  let h := t-l-k
  have kh : k+h = t-l ∧ h ≤ w := by unfold h k; omega
  let v (i : ℕ) := f (t-(k+i)) (k+i)
  let A (i : ℕ) := l-1-w+i
  have e (i : ℕ) (hi : i ≤ h) :
      Pascal.series (2*k+2) h v (2*A i+2) = 0 := by
    have ha : A i < l ∧ k+h < A i ∧ t < A i+l := by unfold A; omega
    refine Eq.trans ?_ (he (A i) (t-A i) (by omega) ha.1 (by omega) (by unfold A; omega))
    unfold shortRow
    let F (j : ℕ) := bin (A i) j * f (t-j) j
    let R := (range (h+1)).image (fun x => k+x)
    rw [show A i+(t-A i)=t by omega]
    calc
      _ = ∑ j ∈ R, F j := by
        unfold R Pascal.series
        rw [sum_image (by intro a _ b _; exact Nat.add_left_cancel)]
        apply sum_congr rfl
        intro j _
        unfold F v bin
        rw [show 2*(A i+1)=2*A i+2 by omega,show 2*(k+j+1)=2*k+2+2*j by omega]
      _ = _ := by
        apply sum_subset
        · intro j hj
          obtain ⟨x,hx,rfl⟩ := mem_image.mp hj
          have := mem_range.mp hx
          exact mem_range.mpr (by omega)
        · intro j hj ho
          have := mem_range.mp hj
          have z : f (t-j) j = 0 := by
            by_contra ne
            have := hs (t-j) j (by omega) ne
            apply ho
            apply mem_image.mpr
            unfold k at *
            exact ⟨j-(t-(l+w)),mem_range.mpr (by omega),by omega⟩
          unfold F
          rw [z,mul_zero]
  have ch : Pascal.Chain (Pascal.series (2*k+2) h v) (2*(k+h)+2) (h+1) := by
    refine ⟨fun i => 2*A i+2,?_,?_⟩
    · intro i hi
      exact ⟨by dsimp [A]; omega,Or.inl (e i (by omega))⟩
    · intro i _
      dsimp [A]
      omega
  intro i j hij
  by_contra ne
  have := hs i j hij ne
  have low : k ≤ j := by unfold k; omega
  have z := Pascal.independent (by omega) ch (j-k) (by omega)
  unfold v at z
  rw [show k+(j-k)=j by omega,show t-j=i by omega] at z
  exact ne z

#print axioms TasakaFour.Column.small_rows
end
end TasakaFour.Column
