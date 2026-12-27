import FourPrimitive

/-! # The two outside slots of a row in the four-letter kernel -/
namespace TasakaFour
noncomputable section
open Finset Slots BrownThree
variable {n : ℕ}

private theorem unit_beta (x y : ℕ) :
    BrownThree.beta 0 x y = (if y = 0 then 1 else 0) - (if x = 0 then 1 else 0) := by
  have e (i : ℕ) : ((2*(0+1)).choose (2*(i+1)) : ℚ) = if i = 0 then 1 else 0 := by
    cases i with
    | zero => norm_num
    | succ i => rw [Nat.choose_eq_zero_of_lt (by omega),ite_eq_right (by omega),Nat.cast_zero]
  unfold BrownThree.beta
  rw [e,e]

private theorem branch (p q s : Prop) [Decidable p] [Decidable q] [Decidable s] :
    (if p then ((if q then 1 else 0) - (if s then 1 else 0)) else (0:ℚ)) =
      (if p ∧ q then 1 else 0) - (if p ∧ s then 1 else 0) := by
  by_cases h : p <;> simp [h]

/-- A leading 3 passes through all the other slots. -/
theorem Z_first (u v : Quad n) (h : u.a = 0) :
    Z n u v = if push4 n u = v then 1 else 0 := by
  have := u.total
  have := v.total
  have e0 : u = v ↔ (v.c = u.c ∧ v.d = u.d) ∧ v.a = 0 := by
    constructor
    · rintro rfl
      exact ⟨⟨rfl,rfl⟩,h⟩
    · rintro ⟨⟨a,b⟩,c⟩
      apply Quad.ext <;> omega
  have e1 : ((v.c = u.c ∧ v.d = u.d) ∧ v.b = 0) ↔
      (v.a = u.b ∧ v.d = u.d) ∧ v.b = 0 := by omega
  have e2 : ((v.a = u.b ∧ v.d = u.d) ∧ v.c = 0) ↔
      (v.a = u.b ∧ v.b = u.c) ∧ v.c = 0 := by omega
  have e3 : push4 n u = v ↔ (v.a = u.b ∧ v.b = u.c) ∧ v.d = 0 := by
    constructor
    · rintro rfl
      exact ⟨⟨rfl,rfl⟩,h⟩
    · rintro ⟨⟨a,b⟩,c⟩
      apply Quad.ext <;> dsimp [push4] <;> omega
  simp only [Z,Matrix.of_apply,h,unit_beta,branch,e0,e1,e2,e3]
  ring

theorem Y_second (u v : Quad n) (h : u.b = 0) :
    Y n u v = if tailCycle n u = v then 1 else 0 := by
  have := u.total
  have := v.total
  have e0 : u = v ↔ (v.a = u.a ∧ v.d = u.d) ∧ v.b = 0 := by
    constructor
    · rintro rfl
      exact ⟨⟨rfl,rfl⟩,h⟩
    · rintro ⟨⟨a,b⟩,c⟩
      apply Quad.ext <;> omega
  have e2 : ((v.a = u.a ∧ v.d = u.d) ∧ v.c = 0) ↔
      (v.a = u.a ∧ v.b = u.c) ∧ v.c = 0 := by omega
  have e3 : tailCycle n u = v ↔ (v.a = u.a ∧ v.b = u.c) ∧ v.d = 0 := by
    constructor
    · rintro rfl
      exact ⟨⟨rfl,rfl⟩,h⟩
    · rintro ⟨⟨a,b⟩,c⟩
      apply Quad.ext <;> dsimp [tailCycle] <;> omega
  simp only [Y,Matrix.of_apply,h,unit_beta,branch,e0,e2,e3]
  ring

theorem unit_beta_ne {a : ℕ} (ha : a ≠ 0) : BrownThree.beta a 0 a ≠ 0 := by
  have h : 1 < (2*(a+1)).choose 2 := by
    rw [Nat.choose_two_right]
    have := Nat.mul_le_mul (show 4 ≤ 2*(a+1) by omega) (show 3 ≤ 2*(a+1)-1 by omega)
    omega
  have hq : (1:ℚ) < (2*(a+1)).choose 2 := by exact_mod_cast h
  rw [BrownThree.beta,Nat.choose_self,Nat.cast_one]
  exact sub_ne_zero.mpr hq.ne

theorem outer_detect {r : Rows n} (hz : (Z n).vecMulLinear r = 0)
    (hend : ∀ u, u.a ≠ 0 → u.d ≠ 0 → r u = 0) : r = 0 := by
  have right (i : Quad n) (ha : i.a ≠ 0) : r i = 0 := by
    by_cases hd : i.d = 0
    · have e := congrFun hz (push4 n i)
      change ∑ u, r u * Z n u (push4 n i) = 0 at e
      rw [sum_eq_single i] at e
      · have h : i ≠ push4 n i := fun e => ha ((congrArg Quad.d e.symm).trans hd)
        rw [show Z n i (push4 n i) = BrownThree.beta i.a 0 i.a by
          simp only [Z,Matrix.of_apply,ite_eq_right h]
          change 0 + (if i.d = i.c ∧ i.a = i.d then _ else 0) +
            (if i.b = i.b ∧ i.a = i.d then _ else 0) +
            (if i.b = i.b ∧ i.c = i.c then _ else 0) = _
          simp [hd,ha,push4]] at e
        exact (mul_eq_zero.mp e).resolve_right (unit_beta_ne ha)
      · intro u _ hne
        by_cases h : u.a = 0
        · rw [Z_first u _ h,ite_eq_right ((push4 n).injective.ne hne),mul_zero]
        by_cases hu : u.d = 0
        · have h1 : u ≠ push4 n i := by
            intro e
            exact ha ((congrArg Quad.d e).symm.trans hu)
          have h2 : ¬ (i.b = u.b ∧ i.c = u.c) := by
            have := u.total
            have := i.total
            rintro ⟨a,b⟩
            apply hne
            apply Quad.ext <;> omega
          simp only [Z,Matrix.of_apply,ite_eq_right h1]
          change r u * (0 + (if i.d = u.c ∧ i.a = u.d then _ else 0) +
            (if i.b = u.b ∧ i.a = u.d then _ else 0) +
            (if i.b = u.b ∧ i.c = u.c then _ else 0)) = 0
          simp [h2,hu,ha]
        · rw [hend u h hu,zero_mul]
      · simp
    · exact hend i ha hd
  funext i
  change r i = 0
  by_cases hi : i.a = 0
  · have e := congrFun hz (push4 n i)
    change ∑ u, r u * Z n u (push4 n i) = 0 at e
    rw [sum_eq_single i] at e
    · simpa only [Z_first i _ hi,ite_true,mul_one] using e
    · intro u _ hne
      by_cases h : u.a = 0
      · rw [Z_first u _ h,ite_eq_right ((push4 n).injective.ne hne),mul_zero]
      · rw [right u h,zero_mul]
    · simp
  · exact right i hi

theorem front_two_detect {r : Rows n} (h : C₄ n r = 0)
    (hs : ∀ u, u.a ≠ 0 → u.b ≠ 0 → r u = 0) : C₃tail n r = 0 := by
  have hx (u : Quad n) (ha : u.a ≠ 0) (hb : u.b ≠ 0) : (X n).vecMulLinear r u = 0 := by
    change ∑ v, r v * X n v u = 0
    apply sum_eq_zero
    intro v _
    by_cases he : u.a = v.a ∧ u.b = v.b
    · rw [hs _ (by rwa [← he.1]) (by rwa [← he.2]),zero_mul]
    · have hv : v ≠ u := by rintro rfl; exact he ⟨rfl,rfl⟩
      simp [X,he,hv]
  apply outer_detect h
  intro u ha hd
  change ∑ v, (X n).vecMulLinear r v * Y n v u = 0
  apply sum_eq_zero
  intro v _
  by_cases h1 : v.a = u.a
  · by_cases h2 : v.b = 0
    · have he : tailCycle n v ≠ u := by
        intro he
        exact hd ((congrArg Quad.d he).symm.trans h2)
      rw [Y_second v _ h2,ite_eq_right he,mul_zero]
    · rw [hx v (by rwa [h1]) h2,zero_mul]
  · have he : v ≠ u := fun e => h1 (congrArg Quad.a e)
    simp [Y,he,Ne.symm h1]

theorem first_two_test {r : Rows n} (h : C₄ n r = 0)
    (hs : ∀ u, u.a ≠ 0 → u.b ≠ 0 → r u = 0) : r ∈ relations n :=
  tail_mem (front_two_detect h hs)

#print axioms TasakaFour.outer_detect
#print axioms TasakaFour.first_two_test
end
end TasakaFour
