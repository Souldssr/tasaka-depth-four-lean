import BrownDimension

/- Matrix in the original odd indices. The second exponent of -1 is an
   integer difference, so that negative differences have their usual sign.
   See Dietze--Manai--Nöbel--Wagner, (2.3) and Definitions 2.2 and 2.3. -/
namespace BrownThree
noncomputable section

@[ext] structure OddTriple (N : ℕ) where
  a : ℕ
  b : ℕ
  c : ℕ
  lower : 3 ≤ a ∧ 3 ≤ b ∧ 3 ≤ c
  odd : a%2 = 1 ∧ b%2 = 1 ∧ c%2 = 1
  total : a+b+c=N
  deriving DecidableEq

instance (N : ℕ) : Fintype (OddTriple N) :=
  Fintype.ofInjective (fun u : OddTriple N =>
    (⟨u.a,by have := u.total; omega⟩,⟨u.b,by have := u.total; omega⟩) :
      OddTriple N → Fin (N+1) × Fin (N+1)) (by
        intro u v h
        simp only [Prod.mk.injEq,Fin.mk.injEq] at h
        have := u.total
        have := v.total
        apply OddTriple.ext <;> omega)

def signedBinomial (m i j : ℕ) : ℚ :=
  (-1 : ℚ)^i * ((m-1).choose (i-1) : ℚ) +
    (-1 : ℚ)^((m : ℤ) - j) * ((m-1).choose (j-1) : ℚ)

def E₂ (N : ℕ) : Matrix (OddTriple N) (OddTriple N) ℚ := Matrix.of fun u v =>
  if u.a = v.a then
    (if u.b=v.b ∧ u.c=v.c then 1 else 0) + signedBinomial u.b v.b v.c
  else 0

def E₃ (N : ℕ) : Matrix (OddTriple N) (OddTriple N) ℚ := Matrix.of fun u v =>
  (if u=v then 1 else 0) + (if u.c=v.c then signedBinomial u.a v.a v.b else 0) +
    (if u.b=v.a then signedBinomial u.a v.b v.c else 0)

def C₃ (N : ℕ) : Matrix (OddTriple N) (OddTriple N) ℚ := E₂ N * E₃ N

def oddIndex (n : ℕ) : Idx n ≃ OddTriple (2*n+9) where
  toFun u := ⟨2*u.a+3,2*u.b+3,2*u.c+3,by omega,by omega,by have := u.total; omega⟩
  invFun v := ⟨(v.a-3)/2,(v.b-3)/2,(v.c-3)/2,by
    have := v.lower
    have := v.odd
    have := v.total
    omega⟩
  left_inv u := by apply Idx.ext <;> dsimp <;> omega
  right_inv v := by
    have := v.lower
    have := v.odd
    apply OddTriple.ext <;> dsimp <;> omega

theorem signed_eq_beta (i j k : ℕ) :
    signedBinomial (2*i+3) (2*j+3) (2*k+3) = beta i j k := by
  have s (m : ℕ) : (-1:ℚ)^(2*m+3) = -1 := Odd.neg_one_pow ⟨m+1,by omega⟩
  rw [signedBinomial,zpow_sub₀ (by norm_num : (-1:ℚ) ≠ 0),zpow_natCast,zpow_natCast,s,s,s,
    show 2*i+3-1=2*(i+1) by omega,show 2*j+3-1=2*(j+1) by omega,
    show 2*k+3-1=2*(k+1) by omega,beta]
  ring

theorem E₂_eq {n : ℕ} (u v : Idx n) :
    E₂ (2*n+9) (oddIndex n u) (oddIndex n v) = U n u v := by
  have e : u=v ↔ u.a=v.a ∧ u.b=v.b ∧ u.c=v.c := by
    constructor
    · rintro rfl; exact ⟨rfl,rfl,rfl⟩
    · rintro ⟨a,b,c⟩; exact Idx.ext a b c
  simp only [E₂,U,Matrix.of_apply,oddIndex,Equiv.coe_fn_mk,signed_eq_beta,
    Nat.add_right_cancel_iff,Nat.mul_right_inj (by decide : (2:ℕ) ≠ 0),e]
  by_cases h : u.a=v.a
  · simp [h]
  · simp [h,Ne.symm h]

theorem E₃_eq {n : ℕ} (u v : Idx n) :
    E₃ (2*n+9) (oddIndex n u) (oddIndex n v) = W n u v := by
  simp only [E₃,W,Matrix.of_apply,(oddIndex n).injective.eq_iff]
  simp [oddIndex,signed_eq_beta,eq_comm]

theorem C₃_eq (n : ℕ) :
    (C₃ (2*n+9)).submatrix (oddIndex n) (oddIndex n) = brownC n := by
  ext u v
  rw [Matrix.submatrix_apply,C₃,brownC,Matrix.mul_apply,Matrix.mul_apply,
    ← (oddIndex n).sum_comp
      (fun w => E₂ _ (oddIndex n u) w * E₃ _ w (oddIndex n v))]
  simp only [E₂_eq,E₃_eq]

theorem C₃_rank (n : ℕ) : (C₃ (2*n+9)).rank = (brownC n).rank := by
  rw [← C₃_eq,Matrix.rank_submatrix]

theorem C₃_empty (N : ℕ) (h : N < 9 ∨ N%2 = 0) : (C₃ N).rank = 0 := by
  have hi : IsEmpty (OddTriple N) := by
    constructor
    intro u
    have := u.total
    have := u.lower
    have := u.odd
    omega
  exact Nat.eq_zero_of_le_zero ((C₃ N).rank_le_card_width.trans_eq Fintype.card_eq_zero)

end
end BrownThree
