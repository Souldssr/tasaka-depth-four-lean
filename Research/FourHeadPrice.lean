import FourGridQuadratic

/-! # Uniform and truncated estimates for the size of the first test -/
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
namespace JointCost

private def full (s : ℕ) := ∑ i ∈ range s, (s-5*i)/2

private theorem step (s : ℕ) : full (s+10) = full s + (s+7) := by
  unfold full
  rw [show s+10=2+(s+8) by omega,sum_range_add]
  have u : (∑ i ∈ range 2, (2+(s+8)-5*i)/2) = s+7 := by
    simp only [sum_range_succ,sum_range_zero]; omega
  rw [u,sum_range_add]
  have a (i : ℕ) : (2+(s+8)-5*(2+i))/2=(s-5*i)/2 := by omega
  have b (i : ℕ) : (s-5*(s+i))/2=0 := by omega
  simp only [a,b,sum_const_zero,add_zero]
  omega

private theorem full_est (s : ℕ) : 20*full s ≤ s^2+4*s+8 := by
  induction s using Nat.strong_induction_on with
  | h s ih =>
    by_cases t : s<10
    · interval_cases s <;> decide
    obtain ⟨v,rfl⟩ : ∃ v, s=v+10 := ⟨s-10,by omega⟩
    rw [step]
    nlinarith only [ih v (by omega)]

theorem head_full (s m : ℕ) : 20*headPrice s m ≤ s^2+4*s+8 := by
  refine le_trans (Nat.mul_le_mul_left 20 ?_) (full_est s)
  apply sum_le_sum
  intro i _
  unfold lengthAt headStart
  omega

private theorem active (t : s+m=n) (l : 0 < lengthAt s m d) :
    3*s-4*m+2 ≤ 3*d+2 ∧ 5*d+2 ≤ s ∧ 4*lengthAt s m d+3*n ≤ 8*m := by
  unfold lengthAt headStart at *
  omega

theorem head_short (hn : 144≤n) (h : 12*m≤5*n) :
    100*headPrice (n-m) m ≤ n*(10*m-3*n) := by
  let s := n-m
  have t : s+m=n := by unfold s; omega
  let I := (range s).filter fun d => 0 < lengthAt s m d
  have u : headPrice s m = ∑ d ∈ I, lengthAt s m d := by
    unfold headPrice I
    rw [sum_filter]
    apply sum_congr rfl
    intro i _
    split <;> omega
  change 100*headPrice s m ≤ _
  rw [u]
  rcases I.eq_empty_or_nonempty with e|⟨i,hi⟩
  · simp [e]
  have a := active t (mem_filter.mp hi).2
  let x := 8*m-3*n
  have b : 4*(∑ d ∈ I, lengthAt s m d) ≤ I.card*x := by
    rw [Finset.mul_sum,← smul_eq_mul,← sum_const]
    apply sum_le_sum
    intro j hj
    have := active t (mem_filter.mp hj).2
    unfold x
    omega
  have c : 15*I.card ≤ 4*x+20 := by
    have sub : I ⊆ Ico ((3*s-4*m)/3) ((s+3)/5) := by
      intro j hj
      have := active t (mem_filter.mp hj).2
      rw [mem_Ico]
      omega
    have e := card_le_card sub
    rw [Nat.card_Ico] at e
    unfold x
    omega
  have d : 3*x ≤ n := by unfold x; omega
  have f : 3*x ≤ 10*m-3*n := by unfold x; omega
  nlinarith only [b,Nat.mul_le_mul_right x c,Nat.mul_le_mul_right x hn,
    Nat.mul_le_mul_left x d,Nat.mul_le_mul_left n f,Nat.zero_le x]

#print axioms TasakaFour.Column.Curvature.JointCost.head_full
#print axioms TasakaFour.Column.Curvature.JointCost.head_short
end JointCost
end
end TasakaFour.Column.Curvature
