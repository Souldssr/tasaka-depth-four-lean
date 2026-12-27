import FourRaisedRow

/-! # A common linear test with different readings in the first two positions -/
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

theorem joint_reserve (hn : 48 ≤ n) : jointPrice n + 7 ≤ Fintype.card (Grid n) := by
  rcases lt_or_ge n 144 with h|h
  · exact JointCost.initial_extra hn h
  obtain ⟨v,rfl⟩ : ∃ v, n=v+144 := ⟨n-144,by omega⟩
  nlinarith only [JointCost.upper (show 144≤v+144 by omega),JointCost.lower (v+144),
    Nat.zero_le v,Nat.zero_le (v^2),Nat.zero_le (v^3)]


def TwoRead (q : Rows n) (m : ℕ) : Prop :=
  (readHead n m q = 0 → readMarked n m q = 0) ∧
  (readSecond n m q = 0 → raised n (m+1) q = 0) ∧
  (Head (values q) m → readMarked n m q = 0 → raised n (m+1) q = 0 → readHead n m q = 0)

theorem two_share (n m : ℕ) : ∃ a : Rows n →ₗ[ℚ] Block n m,
    ∀ q, a q = 0 → TwoRead q m := by
  obtain ⟨x,hx⟩ : ∃ x : HeadData (n-m) m →ₗ[ℚ] Block n m, Function.Injective x := by
    apply finrank_le_iff_exists_linearMap.mp
    rw [head_dim,finrank_pi,Fintype.card_fin]
    exact le_max_left _ _
  obtain ⟨y,hy⟩ : ∃ y : TailData n m →ₗ[ℚ] Block n m, Function.Injective y := by
    apply finrank_le_iff_exists_linearMap.mp
    rw [tail_dim,finrank_pi,Fintype.card_fin]
    exact le_max_right _ _
  let t := y.leftInverse
  have ty (w : TailData n m) : t (y w) = w :=
    leftInverse_apply_of_inj (LinearMap.ker_eq_bot.mpr hy) w
  let x₁ := x.comp (readHead n m)
  let x₂ := x.comp (readSecond n m)
  let z : Rows n →ₗ[ℚ] TailData n m :=
    ((0 : Rows n →ₗ[ℚ] OnFace 3 n m).prod ((LinearMap.snd _ _ _).comp (t.comp (x₂-x₁))))
  let y₁ := (readMarked n m).prod (raised n (m+1))
  refine ⟨x₁+y.comp z-y.comp y₁,?_⟩
  intro q e
  have a : x₁ q+y (z q) = y (y₁ q) := sub_eq_zero.mp e
  have b := congrArg t a
  rw [map_add,ty,ty] at b
  have c : z q = (0,(t (x₂ q)-t (x₁ q)).2) := by
    change (0,(t (x₂ q-x₁ q)).2) = _
    rw [map_sub]
  rw [c] at b
  refine ⟨?_,?_,?_⟩
  · intro v
    have r : x₁ q=0 := by rw [show x₁ q=x (readHead n m q) from rfl,v,map_zero]
    rw [r,map_zero,zero_add] at b
    exact congrArg Prod.fst b.symm
  · intro v
    have r : x₂ q=0 := by rw [show x₂ q=x (readSecond n m q) from rfl,v,map_zero]
    rw [r,map_zero,zero_sub] at b
    have d := congrArg Prod.snd b.symm
    change raised n (m+1) q = (t (x₁ q)).2 + -(t (x₁ q)).2 at d
    rwa [add_neg_cancel] at d
  intro h u v
  have r : x₂ q=x₁ q := congrArg x h.second
  have w : y₁ q=0 := Prod.ext u v
  rw [c,r,sub_self,show ((0 : OnFace 3 n m),(0 : TailData n m).2)=(0 : TailData n m)
    from rfl,map_zero,add_zero,w] at a
  exact hx (a.trans ((map_zero y).trans (map_zero x).symm))

def separate (n : ℕ) : Rows n →ₗ[ℚ] JointData n :=
  LinearMap.pi fun m => (two_share n m.val).choose

#print axioms TasakaFour.Column.Curvature.joint_reserve
#print axioms TasakaFour.Column.Curvature.two_share
end
end TasakaFour.Column.Curvature
