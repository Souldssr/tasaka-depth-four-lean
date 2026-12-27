import FourFlatKernel
import FourDefect
import Mathlib.LinearAlgebra.Dual.Lemmas

/-! # Pairing the depth-four Lie space against the right kernel -/
namespace TasakaFour.Column
noncomputable section
open LinearMap Module Slots BrownThree DisjointPairs
variable {n : ℕ}

private theorem perm_single (e : Quad n ≃ Quad n) (u : Quad n) :
    perm e (Pi.single u 1) = Pi.single (e.symm u) 1 := by
  funext v
  change (Pi.single u 1 : Rows n) (e v) = _
  simp [Pi.single_apply,e.eq_symm_apply]

private theorem nest_eval (w : Rows n) (u : Quad n) :
    nest n (Pi.single u 1) ⬝ᵥ w =
    values w u.a u.b u.c u.d - values w u.c u.a u.b u.d -
    values w u.d u.a u.b u.c + values w u.d u.c u.a u.b := by
  rw [nest_eq]
  change (Pi.single u 1 - perm (push3 n) _ - perm (push4 n) _ +
    perm (half n) (perm (half n) (perm (flip n) (perm (half n) (Pi.single u 1)))) ) ⬝ᵥ w = _
  simp only [perm_single,add_dotProduct,sub_dotProduct,single_dotProduct,one_mul]
  simp only [← values_at w]
  rfl

theorem dynkin_eval (w : Rows n) (u : Quad n) :
    dynkin (Pi.single u 1) ⬝ᵥ w = allBrackets n w u := by
  rw [dynkin_eq,map_sub,sub_dotProduct,A,perm_single,nest_eval,nest_eval]
  change _ = bracket (values w) u.a u.b u.c u.d
  unfold bracket frontComm backComm
  ring!

def testLie (n : ℕ) : lieSpace n →ₗ[ℚ] Module.Dual ℚ (ker (Z n).mulVecLin) where
  toFun r :=
    { toFun := fun q => r.val ⬝ᵥ q.val
      map_add' := fun _ _ => dotProduct_add _ _ _
      map_smul' := fun _ _ => dotProduct_smul _ _ _ }
  map_add' _ _ := LinearMap.ext fun _ => add_dotProduct _ _ _
  map_smul' _ _ := LinearMap.ext fun _ => smul_dotProduct _ _ _

theorem testLie_zero {r : Rows n} (hr : r ∈ range (lieMap n)) :
    ∃ h : r ∈ lieSpace n, (⟨r,h⟩ : lieSpace n) ∈ ker (testLie n) := by
  obtain ⟨u,rfl⟩ := hr
  have h : C₄ n u.val ∈ lieSpace n := by
    obtain ⟨hc,hp⟩ := mem_lie.mp u.property
    exact mem_lie.mpr ⟨by rw [cut_C₄,hc,map_zero],by rw [pairs_C₄,hp,map_zero,map_zero]⟩
  refine ⟨h,mem_ker.mpr ?_⟩
  apply LinearMap.ext
  intro q
  change Matrix.vecMul (C₃tail n u.val) (Z n) ⬝ᵥ q.val = 0
  have hq : Matrix.mulVec (Z n) q.val = 0 := mem_ker.mp q.property
  rw [← Matrix.dotProduct_mulVec,hq,dotProduct_zero]

theorem lieRank_bound (n : ℕ) : lieRank n ≤ finrank ℚ (ker (testLie n)) := by
  let f : range (lieMap n) →ₗ[ℚ] ker (testLie n) :=
    { toFun := fun u => ⟨⟨u.val,(testLie_zero u.property).choose⟩,(testLie_zero u.property).choose_spec⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have inj : Function.Injective f := by
    intro u v h
    exact Subtype.ext (congrArg (fun x => x.val.val) h)
  exact finrank_le_finrank_of_injective inj

theorem coann_flat {q : ker (Z n).mulVecLin}
    (h : q ∈ (range (testLie n)).dualCoannihilator) : q.val ∈ flatSpace n := by
  refine ⟨mem_ker.mpr ?_,q.property⟩
  funext u
  rw [← dynkin_eval]
  let x : lieSpace n := ⟨dynkin (Pi.single u 1),mem_lie.mpr (dynkin_primitive _)⟩
  exact (Submodule.mem_dualCoannihilator q).mp h _ (mem_range_self (testLie n) x)

theorem coann_bound (n : ℕ) :
    finrank ℚ (range (testLie n)).dualCoannihilator ≤ finrank ℚ (flatSpace n) := by
  let f : (range (testLie n)).dualCoannihilator →ₗ[ℚ] flatSpace n :=
    { toFun := fun q => ⟨q.val.val,coann_flat q.property⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have inj : Function.Injective f := by
    intro u v h
    exact Subtype.ext (Subtype.ext (congrArg (fun r : flatSpace n => r.val) h))
  exact finrank_le_finrank_of_injective inj

theorem pair_dimensions (n : ℕ) :
    2 * finrank ℚ (flatSpace n) = countSqr n + countDiag n ∧
    lieRank n = finrank ℚ (ker (testLie n)) := by
  have := coann_bound n
  have := lieRank_bound n
  have := flat_upper n
  have := finrank_range_add_finrank_ker (testLie n)
  have := Subspace.finrank_add_finrank_dualCoannihilator_eq (range (testLie n))
  have e := finrank_range_add_finrank_ker (Z n).mulVecLin
  rw [finrank_pi,card_Quad] at e
  have := dim_lieSpace n
  have h := rank_defect n
  rw [Matrix.rank] at h
  omega

theorem flat_bijective (n : ℕ) : Function.Bijective (toFixed n) := by
  have h := (pair_dimensions n).1
  rw [← dim_nested_kernel,(fixedEquiv n).finrank_eq] at h
  have d : finrank ℚ (flatSpace n) = finrank ℚ (fixed n) := by omega
  exact ⟨toFixed_injective n,(injective_iff_surjective_of_finrank_eq_finrank d).mp
    (toFixed_injective n)⟩

def bracketImage (n : ℕ) := range ((allBrackets n).domRestrict (ker (Z n).mulVecLin))

theorem bracket_balance (n : ℕ) :
    (Z n).rank + finrank ℚ (bracketImage n) + finrank ℚ (flatSpace n) = (n+3).choose 3 := by
  rw [add_assoc,bracketImage,flatSpace,← restrict_nullity,
    finrank_range_add_finrank_ker,Matrix.rank,finrank_range_add_finrank_ker,finrank_pi,card_Quad]

theorem iso_iff_bracketImage (n : ℕ) :
    TasakaSpec.IsomorphismAt (2*n+12) ↔
      finrank ℚ (bracketImage n) ≤ finrank ℚ (lieRelations n) := by
  rw [isomorphism_iff_rank]
  have := bracket_balance n
  have := dim_lieRelations n
  have := (pair_dimensions n).1
  have := upper_bound n
  omega

#print axioms TasakaFour.Column.dynkin_eval
#print axioms TasakaFour.Column.flat_bijective
#print axioms TasakaFour.Column.bracket_balance
#print axioms TasakaFour.Column.iso_iff_bracketImage
#print axioms TasakaFour.Column.pair_dimensions
end
end TasakaFour.Column
