import FourAudit
import FourIsoStatement
import FourReconstruct
import FourCriterion

/-!
# Isomorphism and primitive criterion for the literal Ihara matrix

Both changes of coordinates are bijective. In particular no assertion about
the dimension of a space of exceptional polynomials is used here.
-/
namespace TasakaSpec
noncomputable section
open TasakaFour LinearMap
variable {N : ℕ}

def toPeriod (N : ℕ) : periodSpace N ≃ₗ[ℚ] W₄ N where
  toFun p := ⟨coeffs p.val ∘ index N,period p.property⟩
  invFun r := ⟨fromRow r.val,mem_fromRow r.property⟩
  left_inv p := Subtype.ext (fromRow_row p.property)
  right_inv r := Subtype.ext (row_fromRow r.val)
  map_add' p q := by
    apply Subtype.ext
    funext i
    exact DFunLike.congr_fun (AddMonoidAlgebra.coeff_add p.val q.val) (powers (index N i))
  map_smul' c p := by
    apply Subtype.ext
    funext i
    exact MvPolynomial.coeff_smul _ _ _

def toKernel (N : ℕ) : leftKernel N ≃ₗ[ℚ] ker (E₄ N).vecMulLinear where
  toFun r := ⟨r.val ∘ index N,by
    rw [mem_ker,← action,show Matrix.vecMul r.val (E N) = 0 from r.property]
    rfl⟩
  invFun r := ⟨r.val ∘ (index N).symm,by
    have hh : (r.val ∘ (index N).symm) ∘ index N = r.val := by
      funext u
      exact congrArg r.val ((index N).symm_apply_apply u)
    have e := action (r.val ∘ (index N).symm)
    rw [hh,mem_ker.mp r.property] at e
    change Matrix.vecMul _ _ = 0
    funext i
    obtain ⟨u,rfl⟩ := (index N).surjective i
    exact congrFun e u⟩
  left_inv r := by
    apply Subtype.ext
    funext i
    exact congrArg r.val ((index N).apply_symm_apply i)
  right_inv r := by
    apply Subtype.ext
    funext i
    exact congrArg r.val ((index N).symm_apply_apply i)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def polyMap (N : ℕ) : periodSpace N →ₗ[ℚ] leftKernel N :=
  (toKernel N).symm.toLinearMap.comp ((tasakaMap N).comp (toPeriod N).toLinearMap)

theorem polyMap_apply (p : periodSpace N) :
    (polyMap N p).val = imageRow N p.val := by
  funext i
  obtain ⟨u,rfl⟩ := (index N).surjective i
  change (E₄ N - 1).vecMulLinear (coeffs p.val ∘ index N)
    ((index N).symm (index N u)) = _
  rw [(index N).symm_apply_apply,← imageRow_eq]
  rfl

theorem polyMap_injective (N : ℕ) : Function.Injective (polyMap N) :=
  (toKernel N).symm.injective.comp ((tasakaMap_injective N).comp (toPeriod N).injective)

theorem polyMap_surj_iff (N : ℕ) :
    Function.Surjective (polyMap N) ↔ Function.Surjective (tasakaMap N) := by
  constructor
  · intro h v
    obtain ⟨p,hp⟩ := h ((toKernel N).symm v)
    exact ⟨toPeriod N p,(toKernel N).symm.injective hp⟩
  · intro h
    exact (toKernel N).symm.surjective.comp (h.comp (toPeriod N).surjective)

theorem iso_iff_surj (N : ℕ) :
    IsomorphismAt N ↔ Function.Surjective (polyMap N) := by
  constructor
  · intro h v
    obtain ⟨p,⟨hp,e⟩,_⟩ := h.2 v.val v.property
    exact ⟨⟨p,hp⟩,Subtype.ext ((polyMap_apply _).trans e)⟩
  · intro h
    refine ⟨well_defined,?_⟩
    intro v hv
    obtain ⟨p,hp⟩ := h ⟨v,hv⟩
    have e : imageRow N p.val = v := (polyMap_apply p).symm.trans (congrArg Subtype.val hp)
    refine ⟨p.val,⟨p.property,e⟩,?_⟩
    rintro q ⟨hq,hv'⟩
    exact injective N hq p.property (hv'.trans e.symm)

def linearIso (h : IsomorphismAt N) : periodSpace N ≃ₗ[ℚ] leftKernel N :=
  LinearEquiv.ofBijective (polyMap N) ⟨polyMap_injective N,(iso_iff_surj N).mp h⟩

theorem linearIso_apply (h : IsomorphismAt N) (p : periodSpace N) :
    (linearIso h p).val = imageRow N p.val := polyMap_apply p

theorem iso_iff_primitive (N : ℕ) :
    IsomorphismAt N ↔ ∀ n, N = 2*n+12 → PrimitiveTest n :=
  (iso_iff_surj N).trans ((polyMap_surj_iff N).trans (surj_iff_primitive N))

theorem iso_iff_brown (n : ℕ) :
    IsomorphismAt (2*n+12) ↔ ker (C₄ n) = relations n :=
  (iso_iff_surj _).trans ((polyMap_surj_iff _).trans
    ((surj_compressed n).trans (onto_iff_brown n)))

theorem global_iff : IsomorphismClaim ↔ ∀ n, PrimitiveTest n := by
  constructor
  · exact fun h n => (iso_iff_primitive _).mp (h (2*n+12)) n rfl
  · exact fun h N => (iso_iff_primitive N).mpr (fun n _ => h n)

theorem linear_iff : LinearClaim ↔ IsomorphismClaim := by
  constructor
  · intro h N
    obtain ⟨e,he⟩ := h N
    apply (iso_iff_surj N).mpr
    intro v
    obtain ⟨p,rfl⟩ := e.surjective v
    exact ⟨p,Subtype.ext ((polyMap_apply p).trans (he p).symm)⟩
  · exact fun h N => ⟨linearIso (h N),linearIso_apply _⟩

#print axioms TasakaSpec.iso_iff_brown
#print axioms TasakaSpec.global_iff
#print axioms TasakaSpec.linear_iff
end
end TasakaSpec
