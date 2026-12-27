import FourDoubleTransfer

/-! The quotient by double commutators can be tested by the symmetrization
in the last two letters. Its period correction uses only symmetric tails. -/
namespace TasakaFour.EvenRows.Graph
noncomputable section
open Finset BrownThree Slots
variable {n : ℕ} {v : Rows n}

def tailSum (n : ℕ) : Module.End ℚ (Rows n) := LinearMap.id + lastFlip n

theorem tailSum_apply (r : Rows n) : tailSum n r = r + lastFlip n r := rfl

theorem double_tail (r : Rows n) : tailSum n (doubleRow r) = 0 := by
  funext i
  simp only [tailSum_apply,double_split,alternating,lastFlip_apply,A_apply,halfTurn_apply,
    Pi.sub_apply,Pi.add_apply,Pi.zero_apply,flip,half,Equiv.coe_fn_mk]
  ring!

theorem primitive_tail (h : Primitive v) (e : tailSum n v = 0) :
    ∃ r : Rows n, v = doubleRow r := by
  have a : lastFlip n v = -v := eq_neg_of_add_eq_zero_right e
  have b : dynkin v = (4:ℚ) • v := by simp [dynkin,h.1,h.2]
  use (8⁻¹:ℚ) • v
  rw [doubleRow,map_smul,a,smul_neg,sub_neg_eq_add,dynkin_add,dynkin_smul,b,
    smul_smul,← add_smul]
  norm_num

theorem tail_iff_double (h : Primitive v) :
    tailSum n v = 0 ↔ ∃ r : Rows n, v = doubleRow r :=
  ⟨primitive_tail h,by rintro ⟨r,rfl⟩; exact double_tail _⟩

theorem tail_nest_flip (r : Rows n) (p : Front r) :
    tailSum n (nest n (lastFlip n r)) = tailSum n (nest n r) := by
  have a := double_tail r
  have s : A n (r - lastFlip n r) = -(r-lastFlip n r) := by
    rw [map_sub,show A n r = -r from p.skew,
      show A n (lastFlip n r) = -lastFlip n r from p.swap_last.skew]
    abel
  rw [doubleRow,dynkin_eq,s,sub_neg_eq_add,map_add,map_add] at a
  have e : tailSum n (nest n (r-lastFlip n r)) = 0 := by
    rw [← two_smul ℚ,smul_eq_zero] at a
    exact a.resolve_left (by norm_num)
  rw [map_sub,map_sub] at e
  exact (sub_eq_zero.mp e).symm

def Matched (v : Rows n) : Prop :=
  ∃ a : Rows n, Front a ∧ lastFlip n a = a ∧ tailSum n (nest n a) = tailSum n v

theorem matched_of_period (h : Primitive v) (e : v ∈ relations n) : Matched v := by
  obtain ⟨a,p,rfl⟩ := mem_lieRelations_iff.mp ⟨mem_lie.mpr h,e⟩
  refine ⟨(2⁻¹:ℚ) • (a + lastFlip n a),?_,?_,?_⟩
  · apply first_zero_iff.mp
    rw [map_smul,map_add,first_zero_iff.mpr p,first_zero_iff.mpr p.swap_last,
      zero_add,smul_zero]
  · rw [map_smul,map_add,show lastFlip n (lastFlip n a) = a from rfl,add_comm]
  rw [map_smul,map_add,map_smul,map_add,tail_nest_flip a p,← two_smul ℚ,
    inv_smul_smul₀ (by norm_num)]

theorem matched_split (h : Primitive v) (e : Matched v) :
    ∃ a r : Rows n, Front a ∧ lastFlip n a = a ∧ v = nest n a + doubleRow r := by
  obtain ⟨a,p,t,s⟩ := e
  have b : Primitive (v - nest n a) :=
    mem_lie.mp ((lieSpace n).sub_mem (mem_lie.mpr h) p.nest_mem.1)
  obtain ⟨r,j⟩ := primitive_tail b (by rw [map_sub,s,sub_self])
  exact ⟨a,r,p,t,(sub_eq_iff_eq_add'.mp j)⟩

#print axioms TasakaFour.EvenRows.Graph.tail_iff_double
#print axioms TasakaFour.EvenRows.Graph.matched_of_period
#print axioms TasakaFour.EvenRows.Graph.matched_split
end
end TasakaFour.EvenRows.Graph
