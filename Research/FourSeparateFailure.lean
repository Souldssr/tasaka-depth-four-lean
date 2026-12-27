import FourSeparateRead

/-! # Local observations from the first and second positions separately -/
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

structure SeparateRead (q : Rows n) : Prop where
  eqn : Vanishes (Z n) q
  sym : PairZero (values q)
  shared : ∀ m, m ≤ n → TwoRead q m
  edge : EdgeRead q
  endPt : terminal n q = 0

structure SeparateWitness (q : Rows n) : Prop extends SeparateRead q where
  zero : project n q = 0
  live : ¬ LieZero (values q)

theorem separate_failure (hn : 48 ≤ n) (bad : ¬TasakaSpec.IsomorphismAt (2*n+12)) :
    ∃ (q : Rows n) (A B C D : ℕ), SeparateWitness q ∧ Peaks q A B C D := by
  by_contra! h
  apply bad
  obtain ⟨l,hl⟩ : ∃ l : (JointData n × ℚ × ℚ) →ₗ[ℚ] (Grid n → ℚ), Function.Injective l := by
    apply finrank_le_iff_exists_linearMap.mp
    rw [finrank_prod,joint_dim,finrank_prod,finrank_self,finrank_pi]
    have := joint_reserve hn
    omega
  apply grid_sufficient (l.comp ((separate n).prod ((edgePoint n).prod (terminal n))))
  intro q hz sym p z
  have pair : (separate n q,edgePoint n q,terminal n q) = (0,0,0) := hl (z.trans (map_zero l).symm)
  have j : separate n q = 0 := congrArg Prod.fst pair
  have s (m : ℕ) (t : m ≤ n) := (two_share n m).choose_spec q
    (congrFun j ⟨m,by omega⟩)
  have endpoints : (edgePoint n q,terminal n q)=(0,0) := congrArg Prod.snd pair
  have extra := edge_zero (show edgePoint n q = 0 from congrArg Prod.fst endpoints)
  by_contra live
  obtain ⟨a,b,c,d,t⟩ := has_peaks (q:=q) (fun w => live (by
    intro i j k r
    simp [w,bracket,frontComm,backComm,values]))
  exact h q a b c d ⟨⟨hz,sym,s,extra,congrArg Prod.snd endpoints⟩,p,live⟩ t

theorem local_marked (p : Peaks q A B C D) (h : A < m) (v : readMarked n m q = 0) :
    LocalFace q m := by
  have z (a b c : ℕ) : values q m a b c = 0 := by
    by_contra ne
    have := p.val _ _ _ _ ne
    omega
  have f : face (values q) m = justFront (values q) m := by
    funext i j k
    simp only [face,justFront,bracket,backComm,z,sub_zero,add_zero]
  intro k r t pos kd hr
  have l : r-startR n m-1 < stopR 3 n m - startR n m := by unfold stopR startR; omega
  have w := congrFun v ⟨_,l⟩
  let i := startR n m + (r-startR n m-1) + 1
  change stamp i (level (justFront (values q) m) (n-m-i)) = 0 at w
  rwa [show i = r by unfold i startR; omega,show n-m-r=k by omega,← f] at w


namespace SeparateRead
variable (w : SeparateRead q) (p : Peaks q A B C D)
include w p

theorem last : max A B ≤ D := by
  by_contra! h
  obtain ⟨ab,t,_⟩ := strict_head p w.eqn w.sym h
  have := (p.caps w.eqn).2
  obtain ⟨v,hv,u⟩ := p.first
  have := v.total
  have r : max C D < A := by omega
  exact strict_detect p w.eqn w.sym h
    ((w.shared A (by omega)).2.2 t (congrArg Prod.fst (tail_zero_of_above p r)) (above_raised p r))

theorem marked (h : A < m) : LocalFace q m := by
  by_cases lt : m ≤ n
  · exact local_marked p h ((w.shared m lt).1 (above_first p h))
  intro k r sm
  omega

theorem ledge (h : B < m) (t : m ≤ n) : raised n (m+1) q = 0 :=
  (w.shared m t).2.1 (above_second p h)

theorem upper (h : B+1 < d) : LocalUpper q d := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show d ≠ 0 by omega)
  by_cases lt : m+1 ≤ n
  · exact raised_local (w.ledge p (by omega) (by omega)) (w.ledge p (by omega) lt) w.endPt
  intro k r sm
  omega

theorem axis (b : B+2≤D) (t : k+D=n) (l : k+2≤D) : values q 0 0 k D = 0 := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show D ≠ 0 by omega)
  exact raised_axis (w.ledge p (by omega) (by omega)) w.endPt t l

end SeparateRead

#print axioms TasakaFour.Column.Curvature.separate_failure
#print axioms TasakaFour.Column.Curvature.SeparateRead.last
#print axioms TasakaFour.Column.Curvature.SeparateRead.axis
end
end TasakaFour.Column.Curvature
