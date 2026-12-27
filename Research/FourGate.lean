import FourLast

/-!
# Two tests for large prefix indices

Above a cutoff, test the first-index slice against the right kernel
of W and the second-index slice against the right kernel of U. These
tests use different slices, with exactly countOOS l conditions each.
-/
namespace TasakaFour.Column
noncomputable section
open Finset LinearMap Module BrownThree
variable {l n : ℕ}

def firstIn (h : l ≤ n) (i : Head l) (u : Idx (l-i.val)) : Quad n :=
  ⟨n-l+i.val,u.a,u.b,u.c,by have := u.total; have := i.isLt; omega⟩

def secondIn (h : l ≤ n) (i : Head l) (u : Idx (l-i.val)) : Quad n :=
  ⟨u.a,n-l+i.val,u.b,u.c,by have := u.total; have := i.isLt; omega⟩

def testFirst (h : l ≤ n) (q : Rows n) : Prop :=
  ∀ i : Head l, q ∘ firstIn h i ∈ range (W (l-i.val)).vecMulLinear

def testSecond (h : l ≤ n) (q : Rows n) : Prop :=
  ∀ i : Head l, q ∘ secondIn h i ∈ range (U (l-i.val)).vecMulLinear

private theorem sliced_zero {k : ℕ} (M : Matrix (Quad n) (Quad n) ℚ)
    (N : Matrix (Idx k) (Idx k) ℚ) (p : Idx k → Quad n)
    (inj : Function.Injective p)
    (block : ∀ a b, M (p a) (p b) = N a b)
    (supp : ∀ a v, M (p a) v ≠ 0 → ∃ b, p b = v)
    {q : Rows n} (row : q ∘ p ∈ range N.vecMulLinear)
    (zero : ∀ a, ∑ v, M (p a) v * q v = 0) (b : Idx k) : q (p b) = 0 := by
  have sum0 (a : Idx k) : ∑ i, N a i * q (p i) = 0 := by
    calc
      _ = ∑ v ∈ univ.image p, M (p a) v * q v := by
        rw [sum_image inj.injOn]
        simp only [block]
      _ = _ := by
        refine Eq.trans (sum_subset (subset_univ _) ?_) (zero a)
        intro v _ hv
        have z : M (p a) v = 0 := by
          by_contra ne
          obtain ⟨i,hi⟩ := supp a v ne
          exact hv (mem_image.mpr ⟨i,mem_univ _,hi⟩)
        rw [z,zero_mul]
  obtain ⟨f,hf⟩ := row
  have norm : ∑ i, q (p i) * q (p i) = 0 := by
    calc
      _ = ∑ i, (∑ a, f a * N a i) * q (p i) :=
        sum_congr rfl (fun i _ => congrArg (· * q (p i)) (congrFun hf.symm i))
      _ = ∑ a, f a * ∑ i, N a i * q (p i) := by
        simp only [sum_mul,mul_sum,mul_assoc]
        rw [sum_comm]
      _ = 0 := by simp [sum0]
  have e := (sum_eq_zero_iff_of_nonneg (fun _ _ => mul_self_nonneg _)).mp norm b (mem_univ b)
  exact (mul_eq_zero.mp e).elim id id

theorem first_excluded {q : Rows n} {h : l ≤ n} (hz : Vanishes (Z n) q)
    (ha : testFirst h q) (u : Quad n) (hu : n-l ≤ u.a)
    (hp : ∀ v, q v ≠ 0 → v.a ≤ u.a ∧ v.b ≤ u.a) : q u = 0 := by
  have := u.total
  let i : Head l := ⟨u.a-(n-l),by omega⟩
  have ei : n-l+i.val = u.a := by dsimp [i]; omega
  let v : Idx (l-i.val) := ⟨u.b,u.c,u.d,by omega⟩
  have e : firstIn h i v = u := by apply Quad.ext <;> simp [v,firstIn,ei]
  rw [← e]
  refine sliced_zero (Y n) (W (l-i.val)) (firstIn h i) ?_ ?_ ?_ (ha i) ?_ v
  · intro a b hb
    exact Idx.ext (congrArg Quad.b hb) (congrArg Quad.c hb) (congrArg Quad.d hb)
  · intro a b
    have eq : firstIn h i a = firstIn h i b ↔ a=b :=
      ⟨fun he => Idx.ext (congrArg Quad.b he) (congrArg Quad.c he) (congrArg Quad.d he),
        congrArg _⟩
    simp only [Y,W,Matrix.of_apply,eq]
    simp [firstIn]
  · intro a w hw
    have et := w.total
    have hw' : w.a = n-l+i.val := by
      by_contra ne
      have hne : firstIn h i a ≠ w := fun he => ne (congrArg Quad.a he.symm)
      simp [Y,hne,show w.a ≠ (firstIn h i a).a from ne] at hw
    refine ⟨⟨w.b,w.c,w.d,by omega⟩,?_⟩
    apply Quad.ext <;> simp [firstIn,hw']
  · intro a
    apply at_first hz
    intro w hw
    change w.a ≤ n-l+i.val ∧ w.b ≤ n-l+i.val
    rw [ei]
    exact hp w hw

theorem second_excluded {q : Rows n} {h : l ≤ n} (hz : Vanishes (Z n) q)
    (hb : testSecond h q) (u : Quad n) (hu : n-l ≤ u.b)
    (hp : ∀ v, q v ≠ 0 → v.b ≤ u.b ∧ v.c < u.b) : q u = 0 := by
  have := u.total
  let i : Head l := ⟨u.b-(n-l),by omega⟩
  have ei : n-l+i.val = u.b := by dsimp [i]; omega
  let v : Idx (l-i.val) := ⟨u.a,u.c,u.d,by omega⟩
  have e : secondIn h i v = u := by apply Quad.ext <;> simp [v,secondIn,ei]
  rw [← e]
  refine sliced_zero (X n) (U (l-i.val)) (secondIn h i) ?_ ?_ ?_ (hb i) ?_ v
  · intro a b he
    exact Idx.ext (congrArg Quad.a he) (congrArg Quad.c he) (congrArg Quad.d he)
  · intro a b
    have eq : secondIn h i a = secondIn h i b ↔ a=b :=
      ⟨fun he => Idx.ext (congrArg Quad.a he) (congrArg Quad.c he) (congrArg Quad.d he),
        congrArg _⟩
    simp only [X,U,Matrix.of_apply,eq]
    simp [secondIn]
  · intro a w hw
    have et := w.total
    have hw' : w.b = n-l+i.val := by
      by_contra ne
      have hne : secondIn h i a ≠ w := fun he => ne (congrArg Quad.b he.symm)
      simp [X,hne,show w.b ≠ (secondIn h i a).b from ne] at hw
    refine ⟨⟨w.a,w.c,w.d,by omega⟩,?_⟩
    apply Quad.ext <;> simp [secondIn,hw']
  · intro a
    apply at_second hz
    intro w hw
    change w.b ≤ n-l+i.val ∧ w.c < n-l+i.val
    rw [ei]
    exact hp w hw

#print axioms TasakaFour.Column.first_excluded
#print axioms TasakaFour.Column.second_excluded
end
end TasakaFour.Column
