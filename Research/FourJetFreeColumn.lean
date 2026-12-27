import FourJetTrim

/-! The column T V^2 U^(k-7) has a nonzero coefficient in the first recovered equation. -/
namespace TasakaFour.EvenRows.Graph.EdgeOrder
noncomputable section
open Finset BrownThree Polynomial
variable {f g : Tri}

namespace Probe
namespace Elimination
open Drift
variable {q r m j : ℕ}

namespace Layer
variable {k n a b i : ℕ}

namespace Jet

def spare : Vec
  | 2 => [-933679498752000, -88921857024000]
  | 3 => [-52835275164672000, -5031930968064000]
  | 4 => [49070480659200000, 1210688519040000, -209227898880000, 21794572800000]
  | 5 => [4402678062182400000, -82174257285120000, -42525570447360000, 1569209241600000]
  | 6 => [196250538451968000, 440440070521651200, 52919402215680000, 3060284939712000, 382385779776000, 8848596556800]
  | 7 => [158033435974622208000, 125559491205615667200, 15788541028740480000, 1069486712566272000, 105785843619456000, 2860232555980800]
  | 8 => [10875036407806771200000, 6842953010877984000000, 877868507038723200000, 62888250711686400000, 5691788902800000000, 162859945248000000]
  | 9 => [-5385669961351680000, -1568940031923264000, 1302460779267648000, 220542851024496000, 14603998368960000, 1963936198224000, 85325752512000, 1043025984000]
  | 10 => [-1479951469184348160000, 959364213121746432000, 1050528658083480576000, 177494857547559552000, 15490376016635520000, 1490084989481088000, 67829723305344000, 944493758208000]
  | 11 => [-36903704418637056000000, 177223880088634579200000, 113397696354406464000000, 19151406340336670400000, 1789059597316992000000, 157392289007553600000, 7207672273401600000, 106044607468800000]
  | 12 => [-1820539024432128000, -30739515212281075200, -13852519755509635200, 1428921168295420800, 464202576553716000, 21187260974880000, 4347550506499200, 316944158731200, 8124640524000, 72403531200]
  | 13 => [-20540313176035580928000, -32823628614381199795200, -5858136532138085395200, 3567085043283022060800, 853127344960666776000, 78352930064288880000, 8803821228861859200, 599062839466291200, 16836465109464000, 164586473251200]
  | 14 => [-4257862188240537676800000, -4384118049148035918720000, -15919695148418661600000, 749693004775865710560000, 166615812564437035800000, 17320198227475263120000, 1757049927088856400000, 115568754645183840000, 3360120645281400000, 33991472314800000]
  | 15 => [-246212310849651283737600000, -199808538611831992402560000, 26167499214526592002080000, 44886319145659637886240000, 9695763631354877196120000, 1053945156351772404720000, 103063926382061364720000, 6667079249143272960000, 196889123738787480000, 2024035588214640000]
  | _ => []

set_option maxRecDepth 16000 in
set_option maxHeartbeats 32000000 in
theorem spare_ok : every (fun l => certify 1 2 (point l) (order l) (spare l)) 16 = true := by
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 15000000 in
theorem spare_pos : pos (dot comb0 spare 16) = true := by
  decide +kernel

theorem spare_read (l : ℕ) (b : l < 16) (n : ℕ) :
    readMode n l 1 2 = horner (spare l) (n:ℂ) := by
  have e : modes (n+9) 1 2 = mode 1 2 n := by
    simp only [mode,modes,show n+9-(1+3*2)=9-(1+3*2)+n by omega]
  rw [readMode,e]
  exact certify_sound (get_every spare_ok b) n

def factor (n : ℕ) : ℂ := horner (dot comb0 spare 16) (n:ℂ)

theorem factor_ne (n : ℕ) : factor n ≠ 0 := positive spare_pos n

def amend (A : Coeff) (z : ℂ) : Coeff :=
  fun i j => A i j + if i=1 ∧ j=2 then z else 0

theorem amend_obs (n : ℕ) (A : Coeff) (z : ℂ) :
    obstruction n (amend A z) = obstruction n A + factor n*z := by
  have eq (l : ℕ) (b : l < 16) :
      reading n l (rest (amend A z)) = reading n l (rest A) + horner (spare l) (n:ℂ)*z := by
    have r (i j : ℕ) : rest (amend A z) i j =
        rest A i j + if i=1 ∧ j=2 then z else 0 := by
      by_cases t : i=1 ∧ j=2
      · obtain ⟨rfl,rfl⟩ := t
        simp only [rest,amend,ite_eq_left (show Omit 1 2 by decide)]
      simp [rest,amend,t]
    simp only [reading,r,mul_add,sum_add_distrib,mul_ite,mul_zero]
    rw [single (show 1+3*2 ≤ n+9 by omega) (fun i j => readMode n l i j*z),spare_read l b n]
  rw [obstruction,obstruction,factor,dot_eval,sum_mul,← sum_add_distrib]
  apply sum_congr rfl
  intro l b
  rw [eq l (mem_range.mp b),mul_add,mul_assoc]

#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.Elimination.Layer.Jet.spare_ok
#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.Elimination.Layer.Jet.spare_pos
#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.Elimination.Layer.Jet.spare_read
#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.Elimination.Layer.Jet.factor_ne
#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.Elimination.Layer.Jet.amend_obs
end Jet
end Layer
end Elimination
end Probe

end
end TasakaFour.EvenRows.Graph.EdgeOrder
