import BrownSplit
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

namespace BrownThree
noncomputable section
open LinearMap Module

/- Counting all positive odd triples of weight 2*n+9. -/
private def triEquiv (n : ℕ) : Idx n ≃ Σ i : Fin (n+1), Fin (i.val+1) where
  toFun u := ⟨⟨u.a+u.b,by have := u.total; omega⟩,⟨u.a,by simp⟩⟩
  invFun v := ⟨v.2.val,v.1.val-v.2.val,n-v.1.val,by omega⟩
  left_inv u := by
    have := u.total
    apply Idx.ext <;> dsimp <;> omega
  right_inv := by
    rintro ⟨⟨i,hi⟩,⟨j,hj⟩⟩
    change j < i+1 at hj
    have eq (p q k : ℕ) (hp : p < n+1) (hq : q < n+1) (a : k < p+1)
        (b : k < q+1) (h : p = q) :
        (⟨⟨p,hp⟩,⟨k,a⟩⟩ : Σ i : Fin (n+1), Fin (i.val+1)) =
          ⟨⟨q,hq⟩,⟨k,b⟩⟩ := by subst q; rfl
    apply eq (j+(i-j)) i j
    omega

theorem count_triples (n : ℕ) : finrank ℚ (Coeff n) = (n+2).choose 2 := by
  unfold Coeff
  rw [finrank_pi,Fintype.card_congr (triEquiv n),Fintype.card_sigma]
  simp only [Fintype.card_fin]
  rw [Fin.sum_univ_eq_sum_range (fun i => i+1),Nat.choose_two_right,
    ← Finset.sum_range_id,Finset.sum_range_succ' (fun i => i) (n+1),add_zero]

/-- Coefficient of O(t) S(t) at weight 2*n+9, counting a+2b+3c+3=n. -/
def countOS (n : ℕ) : ℕ :=
  ∑ b ∈ Finset.range (n+1), ∑ c ∈ Finset.range (n+1),
    if 2*b + 3*c + 3 ≤ n then 1 else 0

/-- Cyclically move the first tensor factor to the end. -/
def move (n : ℕ) : Coeff n →ₗ[ℚ] Coeff n where
  toFun r u := r ((rotate n).symm u)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- On V ⊗ P, this sends v ⊗ p to the commutator [v,p]. -/
def bracket (n : ℕ) : vp n →ₗ[ℚ] Coeff n :=
  (LinearMap.id - move n).domRestrict (vp n)

def pv (n : ℕ) := Submodule.map (move n) (vp n)

theorem bracket_apply {n : ℕ} (p : vp n) :
    bracket n p = p.val - move n p.val := rfl

/-- The ordinary relations corresponding to Brown, (7.4), (7.7), (7.10).
    This record is an intermediate result. BrownComplete.lean constructs
    all three fields for every n in the theorem ordinary_results. -/
structure OrdinaryResults (n : ℕ) : Prop where
  period_dimension : finrank ℚ (vp n) = countOS n
  bracket_injective : Function.Injective (bracket n)
  bracket_exact : inner n = range (bracket n)

theorem rank_plus_relations (n : ℕ) :
    (brownC n).rank + (finrank ℚ (vp n) + finrank ℚ (inner n)) = (n+2).choose 2 := by
  have he := Submodule.finrank_sup_add_finrank_inf_eq (vp n) (inner n)
  rw [(split_disjoint n).eq_bot,← full_split] at he
  simp only [finrank_bot,add_zero] at he
  rw [brown_rank,← he,finrank_range_add_finrank_ker,count_triples]

theorem brown_formula {n : ℕ} (h : OrdinaryResults n) :
    (brownC n).rank + 2 * countOS n = (n+2).choose 2 := by
  have e := rank_plus_relations n
  rw [h.bracket_exact,finrank_range_of_inj h.bracket_injective,
    h.period_dimension,← two_mul] at e
  exact e

theorem brown_period_kernel {n : ℕ} (h : OrdinaryResults n) :
    ker (brownC n).vecMulLinear = vp n ⊔ pv n ∧ Disjoint (vp n) (pv n) := by
  have eq : ker (brownC n).vecMulLinear = vp n ⊔ pv n := by
    rw [brown_kernel,full_split,h.bracket_exact]
    apply le_antisymm
    · refine sup_le le_sup_left ?_
      rintro _ ⟨p,rfl⟩
      rw [bracket_apply]
      exact Submodule.sub_mem _ (Submodule.mem_sup_left p.property)
        (Submodule.mem_sup_right (Submodule.mem_map.mpr ⟨p.val,p.property,rfl⟩))
    · refine sup_le le_sup_left ?_
      intro x hx
      obtain ⟨y,hy,rfl⟩ := Submodule.mem_map.mp hx
      let p : vp n := ⟨y,hy⟩
      rw [show move n y = y - bracket n p from (sub_sub_cancel y _).symm]
      exact Submodule.sub_mem _ (Submodule.mem_sup_left hy)
        (Submodule.mem_sup_right (LinearMap.mem_range_self _ p))
  refine ⟨eq,Submodule.disjoint_def.mpr ?_⟩
  intro x hx hx'
  obtain ⟨y,hy,rfl⟩ := Submodule.mem_map.mp hx'
  let p : vp n := ⟨y,hy⟩
  have t : bracket n p ∈ inner n := by rw [h.bracket_exact]; exact mem_range_self _ _
  have s : bracket n p ∈ vp n := (vp n).sub_mem hy hx
  have b0 := Submodule.disjoint_def.mp (split_disjoint n) _ s t
  have yp : p = 0 := h.bracket_injective (b0.trans (map_zero _).symm)
  have yz : y = 0 := congrArg Subtype.val yp
  rw [yz,map_zero]

end
end BrownThree
