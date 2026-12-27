import Weights.W028
import Weights.W030
import Weights.W032
import Weights.W034
import Weights.W036
import Weights.W038
import Weights.W040
import Weights.W042
import Weights.W044
import Weights.W046
import Weights.W048
import Weights.W050
import Weights.W052
import Weights.W054
import Weights.W056
import Weights.W058
import Weights.W060
import Weights.W062
import Weights.W064
import Weights.W066
import Weights.W068
import Weights.W070
import Weights.W072
import Weights.W074
import Weights.W076
import Weights.W078
import Weights.W080
import Weights.W082
import Weights.W084
import Weights.W086
import Weights.W088
import Weights.W090
import Weights.W092
import Weights.W094
import Weights.W096
import Weights.W098
import Weights.W100
import Weights.W102
import Weights.W104
import Weights.W106
import Weights.W108
import Mathlib.Tactic.IntervalCases

/-! # Individual instances, using the same specification as the general problem -/
namespace TasakaSpec
noncomputable section
open TasakaFour

theorem empty_weight (N : ℕ) (h : N < 12 ∨ N % 2 = 1) : IsomorphismAt N :=
  (iso_iff_primitive N).mpr (fun _ _ => by omega)

theorem checked (N : ℕ) (h : N ≤ 109 ∨ N % 2 = 1) : IsomorphismAt N := by
  by_cases e : ∃ n, N = 2*n+12
  · obtain ⟨n,rfl⟩ := e
    have : n ≤ 48 := by omega
    interval_cases n
    · exact Packed.N012.iso
    · exact Packed.N014.iso
    · exact Packed.N016.iso
    · exact Packed.N018.iso
    · exact Packed.N020.iso
    · exact Packed.N022.iso
    · exact Packed.N024.iso
    · exact Packed.N026.iso
    · exact Packed.N028.iso
    · exact Packed.N030.iso
    · exact Packed.N032.iso
    · exact Packed.N034.iso
    · exact Packed.N036.iso
    · exact Packed.N038.iso
    · exact Packed.N040.iso
    · exact Packed.N042.iso
    · exact Packed.N044.iso
    · exact Packed.N046.iso
    · exact Packed.N048.iso
    · exact Packed.N050.iso
    · exact Packed.N052.iso
    · exact Packed.N054.iso
    · exact Packed.N056.iso
    · exact Packed.N058.iso
    · exact Packed.N060.iso
    · exact Packed.N062.iso
    · exact Packed.N064.iso
    · exact Packed.N066.iso
    · exact Packed.N068.iso
    · exact Packed.N070.iso
    · exact Packed.N072.iso
    · exact Packed.N074.iso
    · exact Packed.N076.iso
    · exact Packed.N078.iso
    · exact Packed.N080.iso
    · exact Packed.N082.iso
    · exact Packed.N084.iso
    · exact Packed.N086.iso
    · exact Packed.N088.iso
    · exact Packed.N090.iso
    · exact Packed.N092.iso
    · exact Packed.N094.iso
    · exact Packed.N096.iso
    · exact Packed.N098.iso
    · exact Packed.N100.iso
    · exact Packed.N102.iso
    · exact Packed.N104.iso
    · exact Packed.N106.iso
    · exact Packed.N108.iso
  · exact (iso_iff_primitive N).mpr (fun n k => (e ⟨n,k⟩).elim)

def checkedEquiv (N : ℕ) (h : N ≤ 109 ∨ N % 2 = 1) :
    periodSpace N ≃ₗ[ℚ] leftKernel N := linearIso (checked N h)

theorem checkedEquiv_apply {N : ℕ} (h : N ≤ 109 ∨ N % 2 = 1) (P : periodSpace N) :
    (checkedEquiv N h P).val = imageRow N P.val := linearIso_apply _ _

theorem checked_surjective {N : ℕ} (h : N ≤ 109 ∨ N % 2 = 1) :
    Function.Surjective (tasakaMap N) :=
  (polyMap_surj_iff N).mp ((iso_iff_surj N).mp (checked N h))

#print axioms TasakaSpec.checked
#print axioms TasakaSpec.checkedEquiv_apply
#print axioms TasakaSpec.checked_surjective
end
end TasakaSpec
