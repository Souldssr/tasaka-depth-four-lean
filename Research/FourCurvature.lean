import FourBianchi

/-!
# A test with exactly the conjectured number of coordinates

The four-letter equations are split into pair symmetry, Bianchi,
and symmetry on the line q(0,0,c,d). All indices below range over
arbitrary natural numbers, using the zero extension of a column.
-/
namespace TasakaFour.Column.Curvature
noncomputable section
open Finset LinearMap
variable {n : ℕ} {q : Rows n} {f : Tensor}

def Line (f : Tensor) : Prop := ∀ i j, f 0 0 i j = f 0 0 j i

structure Conditions (q : Rows n) : Prop where
  eqn : Vanishes (Z n) q
  pair : PairZero (values q)
  cyclic : Bianchi (values q)
  line : Line (values q)

section
variable (hz : Vanishes (Z n) q) (r : ReadZero q)
include hz r

theorem read_pair : PairZero (values q) := by
  apply cross_complete hz
  intro a b i j h l
  have e (x y : ℕ) (t : x < y) : cross (values q) x y i j = 0 := by
    rcases le_total x i with c|c
    · exact order_cross r _ _ _ _ t l c h
    rw [cross_swap,order_cross r _ _ _ _ l t c (by omega),neg_zero]
  rcases lt_trichotomy a b with t|t|t
  · exact e a b t
  · subst b
    exact neg_eq_self.mp (cross_first (values q) a a i j).symm
  rw [cross_first,e _ _ t,neg_zero]

theorem read_bianchi : Bianchi (values q) := by
  apply bianchi_sorted (read_pair hz r)
  intro a b c d ab bc cd
  by_cases h : a+b+c+d=n
  · have e := r ⟨a,b,c,d,h⟩ bc cd
    simpa only [read,LinearMap.coe_mk,AddHom.coe_mk,ite_eq_left ab] using e
  rw [cycle,both_off h,both_off (by omega),both_off (by omega),add_zero,add_zero]

theorem read_line : Line (values q) := by
  apply complete _ (last_initial (equation_of_column hz) (unbounded_box q) 0 0)
  intro i j hi l
  by_cases h : i+j=n
  · have e := r ⟨0,0,i,j,by omega⟩ hi l
    apply sub_eq_zero.mp
    simpa only [read,LinearMap.coe_mk,AddHom.coe_mk,ite_eq_right (lt_irrefl 0),
      ite_eq_right (by omega : ¬ j≤0),ite_true] using e
  rw [off_weight _ _ _ _ _ (by omega),off_weight _ 0 0 j i (by omega)]

theorem conditions : Conditions q :=
  ⟨hz,read_pair hz r,read_bianchi hz r,read_line hz r⟩

end

theorem Conditions.read_zero (p : Conditions q) : ReadZero q := by
  intro u _ _
  simp only [read,LinearMap.coe_mk,AddHom.coe_mk]
  split
  · exact p.cyclic _ _ _ _
  split
  · exact (pair_iff _).mp p.pair _ _ _ _
  split
  · exact sub_eq_zero.mpr (p.line _ _)
  exact (pair_iff _).mp p.pair _ _ _ _

theorem sufficient (h : ∀ q : Rows n, Conditions q → q = 0) :
    TasakaSpec.IsomorphismAt (2*n+12) :=
  order_sufficient (read n) fun q hz r => h q (conditions hz r)

theorem failure (h : ¬TasakaSpec.IsomorphismAt (2*n+12)) :
    ∃ q : Rows n, Conditions q ∧ q ≠ 0 := by
  by_contra! t
  exact h (sufficient t)

#print axioms TasakaFour.Column.Curvature.conditions
#print axioms TasakaFour.Column.Curvature.sufficient
#print axioms TasakaFour.Column.Curvature.failure

end
end TasakaFour.Column.Curvature
