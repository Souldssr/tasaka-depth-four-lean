import FourEnds

/-! # Eliminating the leading index 5 by symmetrizing the last pair -/
namespace TasakaFour
noncomputable section
open Finset Slots BrownThree
variable {n : ℕ}

private def revEnd (v : Quad n) : Quad n :=
  ⟨v.a,v.b,v.d,v.c,by have := v.total; omega⟩

private theorem betaOne (i j : ℕ) :
    BrownThree.beta 1 i j =
      ((if j = 1 then 1 else 0) - (if i = 1 then 1 else 0)) +
        6 * ((if j = 0 then 1 else 0) - (if i = 0 then 1 else 0)) := by
  have aux (k : ℕ) : ((2 * (1+1)).choose (2 * (k+1)) : ℚ) =
      (if k = 1 then 1 else 0) + 6 * (if k = 0 then 1 else 0) := by
    rcases k with _ | _ | k
    · norm_num [Nat.choose]
    · norm_num [Nat.choose]
    · rw [Nat.choose_eq_zero_of_lt (by omega)]
      simp
  rw [BrownThree.beta,aux,aux]
  ring

private theorem bsplit (x y : ℕ) (p : Prop) [Decidable p] :
    (if p then BrownThree.beta 1 x y else 0) =
    ((if p ∧ y = 1 then 1 else 0) - (if p ∧ x = 1 then 1 else 0)) +
     6 * ((if p ∧ y = 0 then 1 else 0) - (if p ∧ x = 0 then 1 else 0)) := by
  by_cases h : p <;> simp [h,betaOne]

private def remainderOne (u v : Quad n) : ℤ :=
  ((if (v.c = u.c ∧ v.d = u.d) ∧ v.b = 0 then 1 else 0) -
   (if (v.c = u.c ∧ v.d = u.d) ∧ v.a = 0 then 1 else 0)) -
   (if (v.a = u.b ∧ v.d = u.d) ∧ v.b = 0 then 1 else 0)

private theorem Z_one (u v : Quad n) (ha : u.a = 1) (hc : v.c ≠ 0) (hd : v.d ≠ 0) :
    Z n u v = (if push4 n u = v then 1 else 0) + 6 * (remainderOne u v : ℚ) := by
  have := u.total
  have := v.total
  have e₀ : u = v ↔ (v.c = u.c ∧ v.d = u.d) ∧ v.a = 1 := by
    constructor
    · rintro rfl
      exact ⟨⟨rfl,rfl⟩,ha⟩
    · rintro ⟨⟨a,b⟩,c⟩
      apply Quad.ext <;> omega
  have e₁ : ((v.c = u.c ∧ v.d = u.d) ∧ v.b = 1) ↔
      (v.a = u.b ∧ v.d = u.d) ∧ v.b = 1 := by omega
  have e₂ : ((v.a = u.b ∧ v.d = u.d) ∧ v.c = 1) ↔
      (v.a = u.b ∧ v.b = u.c) ∧ v.c = 1 := by omega
  have e₃ : push4 n u = v ↔ (v.a = u.b ∧ v.b = u.c) ∧ v.d = 1 := by
    constructor
    · rintro rfl
      exact ⟨⟨rfl,rfl⟩,ha⟩
    · rintro ⟨⟨a,b⟩,c⟩
      apply Quad.ext <;> dsimp [push4] <;> omega
  simp only [Z,Matrix.of_apply,ha,bsplit,e₀,e₁,e₂,e₃,hc,hd,and_false,ite_false,
      remainderOne,Int.cast_sub,Int.cast_ite,Int.cast_one,Int.cast_zero]
  ring

private theorem paired_zero (u v : Quad n) (h : u.d = 0) (hc : v.c ≠ 0) (hd : v.d ≠ 0) :
    Z n u v + Z n u (revEnd v) = 0 := by
  have h₁ : u ≠ v := fun e => hd ((congrArg Quad.d e).symm.trans h)
  have h₂ : u ≠ revEnd v := fun e => hc ((congrArg Quad.d e).symm.trans h)
  simp only [Z,Matrix.of_apply,ite_eq_right h₁,ite_eq_right h₂]
  simp only [revEnd,h,hc,hd,and_false,ite_false,zero_add,BrownThree.beta]
  by_cases h' : v.a = u.b ∧ v.b = u.c <;> simp [h']

private def orderOne (i : Quad n) : ℕ :=
  if i.c = 0 then 3 else if i.b = 0 then (if i.c = 1 then 2 else 1) else 0

private theorem early (u i v : Quad n) (ha : u.a = 1) (hi : i.a = 1)
    (hb : v.a = i.b) (hc : v.b = i.c) (ht : v.c ≠ 0)
    (hne : u ≠ i) (hle : orderOne i ≤ orderOne u) : remainderOne u v = 0 := by
  have := u.total
  have := i.total
  have := v.total
  have hne' : ¬(u.b = i.b ∧ u.c = i.c) := by
    rintro ⟨b,c⟩
    apply hne
    apply Quad.ext <;> omega
  have h₁ : ¬((v.c = u.c ∧ v.d = u.d) ∧ v.b = 0) := by
    unfold orderOne at hle
    split_ifs at hle <;> omega
  have h₂ : ¬((v.c = u.c ∧ v.d = u.d) ∧ v.a = 0) := by
    unfold orderOne at hle
    split_ifs at hle <;> omega
  have h₃ : ¬((v.a = u.b ∧ v.d = u.d) ∧ v.b = 0) := by
    unfold orderOne at hle
    split_ifs at hle <;> omega
  simp [remainderOne,h₁,h₂,h₃]

private theorem paired_one_ne (i : Quad n) (ha : i.a = 1) (hd : i.d ≠ 0) :
    Z n i (push4 n i) + Z n i (revEnd (push4 n i)) ≠ 0 := by
  have ha' : (push4 n i).d ≠ 0 := by change i.a ≠ 0; omega
  rw [Z_one i (push4 n i) ha hd ha',Z_one i (revEnd (push4 n i)) ha ha' hd,ite_eq_left rfl]
  generalize remainderOne i (push4 n i) = a
  generalize remainderOne i (revEnd (push4 n i)) = b
  split
  · have h : (1 + 6 * a) + (1 + 6 * b) ≠ (0 : ℤ) := by omega
    exact_mod_cast h
  · have h : (1 + 6 * a) + (0 + 6 * b) ≠ (0 : ℤ) := by omega
    exact_mod_cast h

private theorem paired_one_eq_zero (u i : Quad n) (ha : u.a = 1) (hi : i.a = 1)
    (hd : i.d ≠ 0) (hne : u ≠ i) (hle : orderOne i ≤ orderOne u) :
    Z n u (push4 n i) + Z n u (revEnd (push4 n i)) = 0 := by
  have ha' : (push4 n i).d ≠ 0 := by change i.a ≠ 0; omega
  have hn : push4 n u ≠ revEnd (push4 n i) := by
    intro h
    have hb : u.b = i.b := congrArg Quad.a h
    have hc : u.c = i.c := congrArg Quad.b h
    have := i.total
    have := u.total
    apply hne
    apply Quad.ext <;> omega
  rw [Z_one u (push4 n i) ha hd ha',Z_one u (revEnd (push4 n i)) ha ha' hd,ite_eq_right ((push4 n).injective.ne hne),
    ite_eq_right hn,early u i (push4 n i) ha hi rfl rfl hd hne hle,early u i (revEnd (push4 n i)) ha hi rfl rfl ha' hne hle]
  simp

/-- A row in the left kernel of E₄ is determined by its entries with
first odd index at least 7 and last odd index at least 5. -/
theorem outer_detect_five {r : Rows n} (hz : (Z n).vecMulLinear r = 0)
    (hend : ∀ u, 2 ≤ u.a → u.d ≠ 0 → r u = 0) : r = 0 := by
  have hmain (m : ℕ) (i : Quad n) (hi : orderOne i = m) (ha : i.a = 1)
      (hd : i.d ≠ 0) : r i = 0 := by
    induction m using Nat.strong_induction_on generalizing i with
    | h m ih =>
      have ha' : (push4 n i).d ≠ 0 := by change i.a ≠ 0; omega
      have e : ∑ u, r u * (Z n u (push4 n i) + Z n u (revEnd (push4 n i))) = 0 := by
        simp only [mul_add,Finset.sum_add_distrib]
        change (Z n).vecMulLinear r (push4 n i) +
          (Z n).vecMulLinear r (revEnd (push4 n i)) = 0
        simp [hz]
      rw [sum_eq_single i] at e
      · exact (mul_eq_zero.mp e).resolve_right (paired_one_ne i ha hd)
      · intro u _ hne
        by_cases hu : u.d = 0
        · rw [paired_zero u _ hu hd ha',mul_zero]
        by_cases he : u.a = 0
        · have h₁ : push4 n u ≠ push4 n i := (push4 n).injective.ne hne
          have h₂ : push4 n u ≠ revEnd (push4 n i) :=
            fun h => hd ((congrArg Quad.d h).symm.trans he)
          rw [Z_first _ _ he,Z_first _ _ he,ite_eq_right h₁,ite_eq_right h₂,add_zero,mul_zero]
        by_cases hs : 2 ≤ u.a
        · rw [hend _ hs hu,zero_mul]
        have h₁ : u.a = 1 := by omega
        by_cases hlt : orderOne u < m
        · rw [ih _ hlt u rfl h₁ hu,zero_mul]
        rw [paired_one_eq_zero u i h₁ ha hd hne (by omega),mul_zero]
      · simp
  apply outer_detect hz
  intro u ha hd
  by_cases h : 2 ≤ u.a
  · exact hend u h hd
  · exact hmain _ u rfl (by omega) hd


theorem onto_iff_interior (n : ℕ) :
    Onto n ↔ ∀ r : Rows n, (Z n).vecMulLinear r = 0 →
      ∃ a : Rows n, Front a ∧ ∀ i : Quad n, 2 ≤ i.a → i.d ≠ 0 →
        (Z n - 1).vecMulLinear a i = r i := by
  constructor
  · intro ho r hr
    obtain ⟨a,ha,h⟩ := ho r hr
    exact ⟨a,ha,fun i _ _ => congrFun h i⟩
  · intro ho r hr
    obtain ⟨a,ha,h⟩ := ho r hr
    refine ⟨a,ha,sub_eq_zero.mp (outer_detect_five ?_ ?_)⟩
    · rw [map_sub,hr,ha.image,sub_zero]
    · intro i hi hd
      exact sub_eq_zero.mpr (h i hi hd)

#print axioms TasakaFour.onto_iff_interior
#print axioms TasakaFour.outer_detect_five
end
end TasakaFour
