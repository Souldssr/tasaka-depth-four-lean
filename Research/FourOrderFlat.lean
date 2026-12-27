import FourTailOrder

/-!
# The tail order tests are injective on the whole flat part

For a symmetric pair of two-letter null vectors we induct on the
first letter. Reversing the two pairs gives vanishing below the
current index. A triangular row gives the reverse order too.
-/
namespace TasakaFour.Column
noncomputable section
variable {n m : ℕ} {q p : Tensor}

theorem PairTensor.flat_order (hp : PairTensor p)
    (hb : Box n m (weave p)) (h : TailOrder (weave p)) :
    ∀ a b i j, p a b i j = 0 := by
  intro a
  induction a using Nat.strong_induction_on with
  | h a ih =>
    intro b
    have lo (i j : ℕ) (hi : i<a) : p a b i j = 0 :=
      (hp.sym a b i j).trans (ih i hi j a b)
    have rev (i j : ℕ) (hi : i<a) : p a b j i = 0 := by
      induction i using Nat.strong_induction_on generalizing j with
      | h i prev =>
        have v := hp.eqn a b i j
        have u : jump i j (fun x y => p a b x y) = 0 := by
          apply jump_low
          intro t ht
          rw [prev t ht _ (by omega),lo t _ (by omega)]
        rwa [two,u,add_zero] at v
    have init (i j : ℕ) (hi : i<a) : weave p a b i j = weave p a b j i := by
      apply sub_eq_zero.mp
      exact (hp.right i j a b).trans (by rw [lo i j hi,rev i j hi,sub_zero])
    have sym (i j : ℕ) : p a b i j = p a b j i := by
      apply sub_eq_zero.mp
      rw [← hp.right, diffR,h.extend (hp.equation n) hb init i j,sub_self]
    intro i j
    have e := hp.eqn a b j i
    rwa [two,jump_vanish (fun x y _ => sym x y),add_zero] at e

theorem TailOrder.flat (h : TailOrder q) (he : Equation n q) (hb : Box n m q)
    (hz : LieZero q) : ∀ a b c d, q a b c d = 0 := by
  obtain ⟨p,⟨hp,rfl⟩,_⟩ := (lie_zero_iff he hb).mp hz
  have z := hp.flat_order hb h
  intro a b c d
  simp only [weave,z,add_zero]

theorem TailOrder.half {w : Rows n} (h : TailOrder (values w))
    (hq : Vanishes (Z n) w) (ha : Above (values w) (n/2)) (hn : 48≤n) :
    w = 0 := by
  have he := equation_of_column hq
  have hb := unbounded_box w
  funext u
  rw [← values_at w u]
  by_cases e : n=2*(n/2)
  · exact h.flat he hb ((allBrackets_zero w).mp (half_flat hq ha e hn)) _ _ _ _
  exact half_zero he hb ha (by omega) _ _ _ _

#print axioms TasakaFour.Column.TailOrder.flat
#print axioms TasakaFour.Column.TailOrder.half
end
end TasakaFour.Column
