import FourLocalFaces

/-! # One row of the observations can serve both extremal tests -/
namespace TasakaFour.Column.Curvature
noncomputable section
open Finset LinearMap
variable {n : ℕ} {q : Rows n} {f : Tensor}
open BrownThree Module
variable {s t : ℕ}
open FaceConditions Recovery
variable {P W : Triple.Form} {l : ℕ}
variable {F G : Tensor}
variable {A B C D m d r k : ℕ}

def blockPrice (n m : ℕ) := max (headPrice (n-m) m) (bill 3 n m + bill 9 n (m+1))
abbrev Block (n m : ℕ) := Fin (blockPrice n m) → ℚ
abbrev JointData (n : ℕ) := (m : Fin (n+1)) → Block n m.val
def jointPrice (n : ℕ) := ∑ m ∈ range (n+1), blockPrice n m

theorem joint_dim (n : ℕ) : finrank ℚ (JointData n) = jointPrice n := by
  rw [Module.finrank_pi_fintype]
  simp only [Block,finrank_pi,Fintype.card_fin]
  exact Fin.sum_univ_eq_sum_range (blockPrice n) (n+1)

theorem share (n m : ℕ) : ∃ a : Rows n →ₗ[ℚ] Block n m,
    ∀ q, a q = 0 → (readHead n m q = 0 ↔ readTail n m q = 0) := by
  obtain ⟨x,hx⟩ : ∃ x : HeadData (n-m) m →ₗ[ℚ] Block n m, Function.Injective x := by
    apply finrank_le_iff_exists_linearMap.mp
    rw [head_dim,finrank_pi,Fintype.card_fin]
    exact le_max_left _ _
  obtain ⟨y,hy⟩ : ∃ y : TailData n m →ₗ[ℚ] Block n m, Function.Injective y := by
    apply finrank_le_iff_exists_linearMap.mp
    rw [tail_dim,finrank_pi,Fintype.card_fin]
    exact le_max_right _ _
  refine ⟨x.comp (readHead n m) - y.comp (readTail n m),?_⟩
  intro q z
  have e : x (readHead n m q) = y (readTail n m q) := sub_eq_zero.mp z
  constructor
  · intro u
    exact hy (e.symm.trans (by rw [u,map_zero,map_zero]))
  intro u
  exact hx (e.trans (by rw [u,map_zero,map_zero]))

def joint (n : ℕ) : Rows n →ₗ[ℚ] JointData n :=
  LinearMap.pi fun m => (share n m.val).choose

structure JointRead (q : Rows n) : Prop where
  eqn : Vanishes (Z n) q
  sym : PairZero (values q)
  shared : ∀ m, m ≤ n → (readHead n m q = 0 ↔ readTail n m q = 0)
  edge : EdgeRead q

structure JointWitness (q : Rows n) : Prop extends JointRead q where
  zero : project n q = 0
  live : ¬ LieZero (values q)

theorem joint_failure_of_price (fit : jointPrice n + 1 ≤ Fintype.card (Grid n))
    (bad : ¬TasakaSpec.IsomorphismAt (2*n+12)) :
    ∃ (q : Rows n) (A B C D : ℕ), JointWitness q ∧ Peaks q A B C D := by
  by_contra! h
  apply bad
  obtain ⟨l,hl⟩ : ∃ l : (JointData n × ℚ) →ₗ[ℚ] (Grid n → ℚ), Function.Injective l := by
    apply finrank_le_iff_exists_linearMap.mp
    rw [finrank_prod,joint_dim,finrank_self,finrank_pi]
    exact fit
  apply grid_sufficient (l.comp ((joint n).prod (edgePoint n)))
  intro q hz sym p z
  have pair : (joint n q,edgePoint n q) = (0,0) := hl (z.trans (map_zero l).symm)
  have j : joint n q = 0 := congrArg Prod.fst pair
  have s (m : ℕ) (t : m ≤ n) := (share n m).choose_spec q
    (congrFun j ⟨m,by omega⟩)
  have extra := edge_zero (show edgePoint n q = 0 from congrArg Prod.snd pair)
  by_contra live
  obtain ⟨a,b,c,d,t⟩ := has_peaks (q:=q) (fun w => live (by
    intro i j k r
    simp [w,bracket,frontComm,backComm,values]))
  exact h q a b c d ⟨⟨hz,sym,s,extra⟩,p,live⟩ t

namespace JointRead
variable (u : JointRead q) (p : Peaks q A B C D)
include u p

theorem last : max A B ≤ D := by
  by_contra! h
  have ab := (strict_head p u.eqn u.sym h).1
  have := (p.caps u.eqn).2
  obtain ⟨v,hv,w⟩ := p.first
  rw [← values_at q v] at hv
  have := (unbounded_box q) _ _ _ _ hv
  exact strict_detect p u.eqn u.sym h
    ((u.shared A (by omega)).mpr (tail_zero_of_above p (by omega)))

theorem marked (h : A < m) : LocalFace q m := by
  by_cases lt : m ≤ n
  · exact local_face p h ((u.shared m lt).mp (above_first p h))
  intro k r sm
  omega

theorem upper (h : A+1 < d) : LocalUpper q d := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show d ≠ 0 by omega)
  by_cases lt : m ≤ n
  · exact local_upper ((u.shared m lt).mp (above_first p (by omega)))
  intro k r sm
  omega

end JointRead
#print axioms TasakaFour.Column.Curvature.joint_dim
#print axioms TasakaFour.Column.Curvature.joint_failure_of_price
#print axioms TasakaFour.Column.Curvature.JointRead.last
#print axioms TasakaFour.Column.Curvature.JointRead.marked
#print axioms TasakaFour.Column.Curvature.JointRead.upper
end
end TasakaFour.Column.Curvature
