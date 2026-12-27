import FourWordZero
import FourBrownColumn

/-! # Lifting a column orthogonal to the primitive image of the Brown product -/
namespace TasakaFour.Column.Curvature
noncomputable section
open Finset
variable {n : ℕ} {q : Rows n} {f : Tensor}
open BrownThree Module
variable {s t : ℕ}
open FaceConditions Recovery
variable {P W : Triple.Form} {l : ℕ}
variable {F G : Tensor}
variable {A B C D m d r k : ℕ}
open LinearMap

def intoTest (n : ℕ) : range (lieMap n) →ₗ[ℚ] ker (testLie n) where
  toFun u := ⟨⟨u.val,(testLie_zero u.property).choose⟩,(testLie_zero u.property).choose_spec⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem intoTest_bijective (n : ℕ) : Function.Bijective (intoTest n) := by
  have inj : Function.Injective (intoTest n) := by
    intro u v h
    exact Subtype.ext (congrArg (fun x => x.val.val) h)
  have d : finrank ℚ (range (lieMap n)) = finrank ℚ (ker (testLie n)) :=
    (pair_dimensions n).2
  refine ⟨inj,?_⟩
  have v := LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (K:=ℚ) (V:=↥(range (lieMap n))) (V₂:=↥(ker (testLie n))) d (f := intoTest n)
  exact v.mp inj

theorem lift_column (w : Rows n) (z : allBrackets n (brownColumn n w) = 0) :
    ∃ q : Rows n, Vanishes (Z n) q ∧ allBrackets n q = allBrackets n w := by
  let φ : Module.Dual ℚ (lieSpace n) :=
    { toFun := fun x => x.val ⬝ᵥ w
      map_add' := fun _ _ => add_dotProduct _ _ _
      map_smul' := fun _ _ => smul_dotProduct _ _ _ }
  have m : φ ∈ range (testLie n).dualMap := by
    rw [range_dualMap_eq_dualAnnihilator_ker]
    apply (Submodule.mem_dualAnnihilator φ).mpr
    intro x hx
    obtain ⟨u,hu⟩ := (intoTest_bijective n).2 ⟨x,hx⟩
    have e : x.val ∈ range (lieMap n) := by
      have h : u.val = x.val := congrArg (fun r => r.val.val) hu
      exact h ▸ u.property
    obtain ⟨v,hv⟩ := e
    obtain ⟨c,p⟩ := mem_lie.mp v.property
    have f : dynkin v.val = (4:ℚ) • v.val := by
      rw [dynkin,c,p,map_zero,map_zero]; simp
    have e := dynkin_pair v.val (brownColumn n w)
    rw [z,f,smul_dotProduct,brown_pair,dotProduct_zero,smul_eq_mul] at e
    change x.val ⬝ᵥ w = 0
    rw [← hv]
    change C₄ n v.val ⬝ᵥ w = 0
    linarith
  obtain ⟨ψ,hψ⟩ := m
  let t := (Module.evalEquiv ℚ (ker (Z n).mulVecLin)).symm ψ
  refine ⟨t.val,vanishes_iff.mpr (mem_ker.mp t.property),?_⟩
  funext u
  let x : lieSpace n :=
    ⟨dynkin (Pi.single u 1),mem_lie.mpr (dynkin_primitive _)⟩
  rw [← dynkin_eval,← dynkin_eval]
  change testLie n x t = φ x
  rw [Module.apply_evalEquiv_symm_apply]
  exact LinearMap.congr_fun hψ x

#print axioms TasakaFour.Column.Curvature.intoTest_bijective
#print axioms TasakaFour.Column.Curvature.lift_column
end
end TasakaFour.Column.Curvature
