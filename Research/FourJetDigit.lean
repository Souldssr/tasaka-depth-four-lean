import FourJetPack

/-! Signed coefficient reading. Round to the nearest integer after shifting,
then take the symmetric representative modulo the radix. -/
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

variable {A L : ℤ} {F : ℂ → ℂ}

theorem base_pos : 1 < radix := by decide +kernel

theorem unpack (p : Pack A F L) (s : ℕ) : ∃ c q d : ℤ,
    extract s F = c ∧ A = (c+q*radix)*radix^s + d ∧
    |c| ≤ L ∧ |d| * radix ≤ L*radix^s := by
  have hp := base_pos
  induction p with
  | term a i =>
    rw [mono_read]
    rcases lt_trichotomy i s with l|l|l
    · refine ⟨0,0,a*radix^i,by simp [l.ne'],by ring,by simp,?_⟩
      rw [abs_mul,abs_of_pos (by positivity : 0 < radix^i),mul_assoc,← pow_succ]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hp.le l) (abs_nonneg _)
    · subst i
      exact ⟨a,0,0,by simp,by ring,le_rfl,by simp; positivity⟩
    refine ⟨0,a*radix^(i-(s+1)),0,by simp [l.ne],?_,by simp,by simp; positivity⟩
    rw [zero_add,add_zero,mul_assoc a,← pow_succ,mul_assoc,← pow_add,
      show i-(s+1)+1+s=i by omega]
  | @add a b f g h k _ _ i j =>
    obtain ⟨c,q,d,u,v,w,z⟩ := i
    obtain ⟨c',q',d',u',v',w',z'⟩ := j
    refine ⟨c+c',q+q',d+d',by rw [read_plus,u,u',Int.cast_add],by rw [v,v']; ring,
      (abs_add_le _ _).trans (add_le_add w w'),?_⟩
    apply (mul_le_mul_of_nonneg_right (abs_add_le d d') (by omega : 0 ≤ radix)).trans
    rw [add_mul,add_mul]
    exact add_le_add z z'
  | mono _ l ih =>
    obtain ⟨c,q,d,u,v,w,z⟩ := ih
    exact ⟨c,q,d,u,v,w.trans l,z.trans (mul_le_mul_of_nonneg_right l (by positivity))⟩

def digit (a : ℤ) (s : ℕ) : ℤ :=
  (((2*a+radix^s)/(2*radix^s) + radix/2) % radix) - radix/2

theorem digit_eq (p : Pack A F L) (u : 2*L+2 < radix) (s : ℕ) :
    extract s F = (digit A s : ℂ) := by
  obtain ⟨c,q,d,e,w,z,v⟩ := unpack p s
  have r := base_pos
  have n : 0 < radix^s := by positivity
  have l : 2*|d| < radix^s := by
    apply lt_of_mul_lt_mul_right _ (by omega : 0 ≤ radix)
    linarith only [v,mul_lt_mul_of_pos_right u n,n]
  have b := abs_le.mp z
  have lo : -(radix^s) < 2*d := by linarith only [l,neg_le_abs d]
  have hi : 2*d < radix^s := by linarith only [l,le_abs_self d]
  have a : (2*A+radix^s)/(2*radix^s) = c+q*radix := by
    rw [Int.ediv_eq_iff_of_pos (by positivity : 0 < 2*radix^s)]
    constructor <;> linarith only [w,lo,hi]
  rw [digit,a,show c+q*radix+radix/2 = c+radix/2+q*radix by ring,
    Int.add_mul_emod_self_right,Int.emod_eq_of_lt (by omega) (by omega),add_sub_cancel_right]
  exact e

#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.Elimination.Layer.Jet.unpack
#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.Elimination.Layer.Jet.digit_eq
end Jet
end Layer
end Elimination
end Probe

end
end TasakaFour.EvenRows.Graph.EdgeOrder
