import FourLayerRank
import FourFringeLast

/-! # A strict lower bound for the largest adjacent difference

On a surviving high layer the second-index test kills all the
two-letter kernels that could occur in the formulas for the last face.
-/
namespace TasakaFour.Column
noncomputable section
open Finset BrownThree
open LinearMap (range)
variable {l m n u g A B C D S : ℕ} {q : Rows n}

theorem kill_U {r : ℕ} {x : Coeff r} (h : x ∈ range (U r).vecMulLinear)
    (z : ∀ a, ∑ v, U r a v * x v = 0) (v : Idx r) : x v = 0 := by
  obtain ⟨f,hf⟩ := h
  have norm : ∑ i, x i * x i = 0 := by
    calc
      _ = ∑ i, (∑ a, f a * U r a i) * x i :=
        sum_congr rfl (fun i _ => congrArg (· * x i) (congrFun hf.symm i))
      _ = ∑ a, f a * ∑ i, U r a i * x i := by
        simp only [sum_mul,mul_sum,mul_assoc]
        rw [sum_comm]
      _ = 0 := by simp [z]
  have e := (sum_eq_zero_iff_of_nonneg (fun _ _ => mul_self_nonneg _)).mp norm v (mem_univ v)
  exact (mul_eq_zero.mp e).elim id id

theorem kill_second {h : l ≤ n} (hx : testSecond h q) (hm : n-l ≤ m)
    (z : ∀ a b d, a+b+m+d=n → two (fun i j => values q b m i j) a d = 0) :
    ∀ a b c, values q a m b c = 0 := by
  intro a b c
  by_cases ht : a+m+b+c=n
  · let i : Head l := ⟨m-(n-l),by omega⟩
    have ei : n-l+i.val=m := by dsimp [i]; omega
    let r := l-i.val
    have er : r+m=n := by unfold r; omega
    let x := q ∘ secondIn h i
    have at_q (t : Idx r) : x t = values q t.a m t.b t.c := by
      have eq := (values_at q (secondIn h i t)).symm
      simpa only [x,Function.comp_apply,secondIn,ei] using eq
    let v : Idx r := ⟨a,b,c,by omega⟩
    have ev : values q a m b c = x v := (at_q v).symm
    rw [ev]
    refine kill_U (x := x) (hx i) ?_ v
    intro w
    have ew := w.total
    have e := z w.b w.a w.c (by omega)
    rw [two_eq] at e
    refine Eq.trans ?_ e
    simp only [U,Matrix.of_apply,add_mul,ite_mul,one_mul,zero_mul,sum_add_distrib,
      sum_ite_eq,mem_univ,ite_true]
    rw [at_q w,add_right_inj,← sum_filter]
    unfold pair
    refine sum_bij (fun t _ => t.b) ?_ ?_ ?_ ?_
    · intro t h'
      have := (mem_filter.mp h').2
      have := t.total
      rw [mem_range]
      omega
    · intro t ht t' ht' e
      have := (mem_filter.mp ht).2
      have := (mem_filter.mp ht').2
      have := t.total
      have := t'.total
      apply Idx.ext <;> omega
    · intro j hj
      have := mem_range.mp hj
      exact ⟨⟨w.a,j,w.b+w.c-j,by omega⟩,mem_filter.mpr ⟨mem_univ _,rfl⟩,rfl⟩
    · intro t h'
      have ta := (mem_filter.mp h').2
      have := t.total
      rw [at_q t,ta,show w.b+w.c-t.b=t.c by omega]
  simp [values,ht]

theorem LastLayer.not_fringe (hn : 35 ≤ n) (p : LastLayer q A B C D)
    (hs : n+g=2*S) (hg : 2*D+7*g+12 ≤ n) : ¬ Above (values q) S := by
  intro above
  have hp : Fringe n D (S-D) g (values q) := by
    refine ⟨equation_of_column p.vanish,boxed ?_,?_,by omega,by omega⟩
    · intro v hv
      have := p.top v hv
      have := p.a_lt
      have := p.b_le
      have := p.c_le
      omega
    · rwa [show D+(S-D)=S by omega]
  have cut := p.below
  obtain ⟨_,_,eq,_⟩ := parameters hn
  obtain ⟨_,hb,_⟩ := tests_zero (h := first_ok n) (hr := last_ok n) p.tested
  have z := kill_second (m := D) hb (by omega) hp.second_two
  obtain ⟨v,hv,he⟩ := p.last
  have eq' := hp.last (by unfold cutoff at cut; omega) v.a v.b v.c
  rw [z,z,z,← he,values_at] at eq'
  exact hv (by simpa using eq')

/-- The improved cutoff depends on the position of the last maximum. -/
theorem LastLayer.gap (hn : 35 ≤ n) (p : LastLayer q A B C D)
    (hs : Above (values q) S) : 8*n < 14*S+2*D+12 := by
  by_cases e : n ≤ 2*S
  · have h : ¬ 2*D+7*(2*S-n)+12 ≤ n := fun h =>
      p.not_fringe (g := 2*S-n) hn (by omega) h hs
    omega
  exact (p.large_swap hn (hs.faces (by omega) D)).elim

#print axioms TasakaFour.Column.kill_second
#print axioms TasakaFour.Column.LastLayer.gap
end
end TasakaFour.Column
