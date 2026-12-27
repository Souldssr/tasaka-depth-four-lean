import FourLieRelations
import Mathlib.LinearAlgebra.Trace

/-! # The degree-four Witt count, by tracing the Dynkin projection -/
namespace TasakaFour
noncomputable section
open Slots LinearMap Module Finset
variable {n : ℕ}

def dynkinOp (n : ℕ) : Module.End ℚ (Rows n) :=
  (nest n).comp (LinearMap.id - A n)

theorem dynkinOp_apply (r : Rows n) : dynkinOp n r = dynkin r := (dynkin_eq r).symm

theorem dynkin_projection (n : ℕ) :
    IsProj (lieSpace n) ((4⁻¹:ℚ) • dynkinOp n) where
  map_mem r := (lieSpace n).smul_mem _ (by
    rw [dynkinOp_apply]; exact dynkin_primitive r)
  map_id r hr := by
    obtain ⟨h₁,h₂⟩ := mem_lie.mp hr
    rw [LinearMap.smul_apply,dynkinOp_apply,dynkin,h₁,h₂]
    simp [inv_smul_smul₀]

private theorem diag_dynkin (u : Quad n) :
    (dynkinOp n (Pi.single u 1)) u =
      1 - (if u.a = u.b then 1 else 0) - (if u.a = u.b ∧ u.b = u.c then 1 else 0) +
      (if u.a = u.c then 1 else 0) + (if u.a = u.c ∧ u.c = u.d then 1 else 0) -
      (if u.a = u.d ∧ u.b = u.c then 1 else 0) := by
  have e (v : Quad n) :
      v = u ↔ v.a = u.a ∧ v.b = u.b ∧ v.c = u.c ∧ v.d = u.d := by
    constructor
    · rintro rfl; exact ⟨rfl,rfl,rfl,rfl⟩
    · rintro ⟨ha,hb,hc,hd⟩
      exact Quad.ext ha hb hc hd
  rw [dynkinOp_apply,dynkin_eq,nest_eq]
  simp only [Pi.add_apply,Pi.sub_apply,A_apply,moveThird_apply,rot_apply,halfTurn_apply,
    lastFlip_apply,Pi.single_apply,e,flip,push3,push4,half,Equiv.coe_fn_mk]
  simp only [true_and,and_true]
  have h₁ : (u.b = u.a ∧ u.c = u.b ∧ u.a = u.c) ↔ u.a = u.b ∧ u.b = u.c := by omega
  have h₂ : (u.c = u.a ∧ u.a = u.c) ↔ u.a = u.c := by omega
  have h₃ : (u.c = u.a ∧ u.d = u.c ∧ u.a = u.d) ↔ u.a = u.c ∧ u.c = u.d := by omega
  have h₄ : (u.d = u.a ∧ u.c = u.b ∧ u.b = u.c ∧ u.a = u.d) ↔ u.a = u.d ∧ u.b = u.c := by omega
  have h₅ : (u.b = u.a ∧ u.c = u.b ∧ u.d = u.c ∧ u.a = u.d) ↔
      u.c = u.a ∧ u.d = u.b ∧ u.b = u.c ∧ u.a = u.d := by omega
  have h₀ : (u.b = u.a ∧ u.a = u.b) ↔ u.a = u.b := by omega
  simp only [h₀,h₁,h₂,h₃,h₄,h₅,ite_true]
  ring

def countPal (n : ℕ) := if n % 2 = 0 then n/2+1 else 0

theorem sum_pal (n : ℕ) :
    (∑ u : Quad n, if u.a = u.d ∧ u.b = u.c then (1:ℚ) else 0) = countPal n := by
  rw [Finset.sum_boole]
  suffices h : #{u : Quad n | u.a = u.d ∧ u.b = u.c} = countPal n by exact_mod_cast h
  unfold countPal
  split
  next h =>
    rw [← card_range (n/2+1)]
    apply card_bij (fun (u : Quad n) _ => u.a)
    · intro u hu
      obtain ⟨a,b⟩ := (mem_filter.mp hu).2
      have := u.total
      rw [mem_range]
      omega
    · intro u hu v hv he
      obtain ⟨a,b⟩ := (mem_filter.mp hu).2
      obtain ⟨c,d⟩ := (mem_filter.mp hv).2
      have := u.total
      have := v.total
      apply Quad.ext <;> omega
    · intro i hi
      rw [mem_range] at hi
      exact ⟨⟨i,n/2-i,n/2-i,i,by omega⟩,mem_filter.mpr ⟨mem_univ _,rfl,rfl⟩,rfl⟩
  next h =>
    rw [card_eq_zero,eq_empty_iff_forall_notMem]
    intro u hu
    obtain ⟨a,b⟩ := (mem_filter.mp hu).2
    have := u.total
    omega

theorem trace_entries {ι : Type} [Fintype ι] [DecidableEq ι] (f : Module.End ℚ (ι → ℚ)) :
    trace ℚ _ f = ∑ i : ι, f (Pi.single i 1) i := by
  have h := Matrix.trace_toLin'_eq (toMatrix' f)
  change trace ℚ _ (toMatrix'.symm (toMatrix' f)) = _ at h
  rw [LinearEquiv.symm_apply_apply] at h
  rw [h,Matrix.trace]
  simp only [Matrix.diag_apply,toMatrix'_apply]

theorem trace_dynkin (n : ℕ) :
    trace ℚ (Rows n) (dynkinOp n) = ((n+3).choose 3 : ℚ) - countPal n := by
  have e₁ : (∑ u : Quad n, if u.a = u.b then (1:ℚ) else 0) =
      ∑ u : Quad n, if u.a = u.c then (1:ℚ) else 0 :=
    Fintype.sum_equiv (switch23 n) _ _ (fun _ => rfl)
  have e₂ : (∑ u : Quad n, if u.a = u.b ∧ u.b = u.c then (1:ℚ) else 0) =
      ∑ u : Quad n, if u.a = u.c ∧ u.c = u.d then (1:ℚ) else 0 :=
    Fintype.sum_equiv (tailCycle n).symm _ _ (fun _ => rfl)
  rw [trace_entries]
  simp only [diag_dynkin,sum_sub_distrib,sum_add_distrib,
    sum_pal,e₁,e₂,sum_const,card_univ,card_Quad,nsmul_eq_mul,mul_one]
  ring

theorem dim_lieSpace (n : ℕ) :
    4 * finrank ℚ (lieSpace n) + countPal n = (n+3).choose 3 := by
  have h := (dynkin_projection n).trace
  rw [map_smul,smul_eq_mul,trace_dynkin] at h
  have h' : (4:ℚ) * finrank ℚ (lieSpace n) + countPal n = (n+3).choose 3 := by linarith
  exact_mod_cast h'

#print axioms TasakaFour.dim_lieSpace
end
end TasakaFour
