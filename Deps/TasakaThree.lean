import BrownComplete

/-!
# The depth-three Tasaka map

We use the row convention of BrownThree. In the notation of J. Li,
arXiv:1710.06135v4, §7.2, U = E^{(2)}_{N,3}, W = E_{N,3} and C = U W.
The space pv consists of restricted even period polynomials in slots 1,2
with a free odd index in slot 3. The weight is N = 2*n + 9.

Main results:
* xi_bijective uses the sign of Li, Conjecture 7.3.
* sign_on_pv and tasakaMap_bijective use the sign of Dietze et al.,
  arXiv:1708.07210v2, Conjecture 3.3 and Lemma 4.9.
* tasaka_depth_three states existence and uniqueness with the polynomial
  equation and the matrix W - 1 written explicitly.
* tasaka_all_weights restates the equivalence for E₃ with the original
  odd indices and covers empty weights as well.

From a built brown-depth-three-lean checkout run:
  lake env lean -DwarningAsError=true ../math-notes/Tasaka-depth-three/TasakaThree.lean
-/

namespace BrownThree.Tasaka
noncomputable section
open Finset LinearMap
variable {n : ℕ}

/-- The two nonidentity terms of the (1,2)-unshuffle. -/
def tail (r : Coeff n) : Coeff n :=
  fun v => r (exchange n v) + r (rotate n v)

theorem delta_eq (r : Coeff n) : delta n r = r + tail r := by
  funext v
  exact add_assoc _ _ _

private theorem ite_sub_zero (p : Prop) [Decidable p] (a b : ℚ) :
    (if p then a - b else 0) = (if p then a else 0) - (if p then b else 0) := by
  split <;> simp

private theorem symm_row (u v : Idx n) :
    U n u (exchange n v) + U n u (rotate n v) =
      (if u = exchange n v then 1 else 0) + (if u = rotate n v then 1 else 0) := by
  dsimp only [U, Matrix.of_apply, beta, exchange, rotate, Equiv.coe_fn_mk]
  simp +instances only [ite_sub_zero]
  ring!

private theorem split_row (u v : Idx n) :
    W n u v + W n u (exchange n v) + W n u (rotate n v) =
      (if u = v then 1 else 0) +
        (U n ((exchange n).symm u) v + U n ((rotate n).symm u) v) := by
  simp only [U, W, Matrix.of_apply, Equiv.symm_apply_eq]
  have cancel (a b c i j k : ℕ) (l m o : ℚ) :
      l + (if c = k then beta i a b else 0) + (if a = j then beta i b c else 0)
      + (m + (if c = k then beta i b a else 0) + (if b = j then beta i a c else 0))
      + (o + (if a = k then beta i b c else 0) + (if b = j then beta i c a else 0)) =
      l + (m + (if a = j then beta i b c else 0) + (o + (if a = k then beta i b c else 0))) := by
    simp only [beta, ite_sub_zero]
    ring
  exact cancel v.a v.b v.c u.a u.b u.c
    (if u = v then 1 else 0) (if u = exchange n v then 1 else 0)
    (if u = rotate n v then 1 else 0)

theorem tail_U (r : Coeff n) : tail ((U n).vecMulLinear r) = tail r := by
  funext v
  simp only [tail, Matrix.vecMulLinear_apply, Matrix.vecMul, dotProduct,
    ← sum_add_distrib, ← mul_add, symm_row]
  simp [mul_add, mul_ite, sum_add_distrib]

private theorem reindex (r : Coeff n) (e : Idx n ≃ Idx n) (v : Idx n) :
    (∑ u, r (e u) * U n u v) = ∑ u, r u * U n (e.symm u) v := by
  simpa only [Equiv.symm_apply_apply] using
    e.sum_comp (fun u => r u * U n (e.symm u) v)

/-- Unshuffling after W gives the identity plus U on the two other terms. -/
theorem split_W (r : Coeff n) :
    delta n ((W n).vecMulLinear r) = r + (U n).vecMulLinear (tail r) := by
  funext v
  change (W n).vecMulLinear r v + (W n).vecMulLinear r (exchange n v) +
    (W n).vecMulLinear r (rotate n v) = r v + (U n).vecMulLinear (tail r) v
  simp only [Matrix.vecMulLinear_apply, Matrix.vecMul, dotProduct, tail, add_mul,
    sum_add_distrib, reindex]
  simp only [← sum_add_distrib, ← mul_add, split_row]
  simp [mul_add, mul_ite, sum_add_distrib]

/-- An explicit lift to the row space of U, without a dimension argument. -/
theorem lift_W {r : Coeff n} (h : r ∈ ker (W n).vecMulLinear) :
    (U n).vecMulLinear (-tail r) = r := by
  have e := split_W r
  rw [mem_ker.mp h, map_zero] at e
  rw [map_neg]
  exact (eq_neg_of_add_eq_zero_left e.symm).symm

theorem ker_W_le_range_U (n : ℕ) :
    ker (W n).vecMulLinear ≤ range (U n).vecMulLinear :=
  fun r hr => ⟨-tail r, lift_W hr⟩

theorem mul_C (r : Coeff n) :
    (brownC n).vecMulLinear r = (W n).vecMulLinear ((U n).vecMulLinear r) :=
  (Matrix.vecMul_vecMul r (U n) (W n)).symm

theorem split_C (r : Coeff n) :
    delta n ((brownC n).vecMulLinear r) = (U n).vecMulLinear (delta n r) := by
  rw [mul_C, split_W, tail_U, delta_eq r, map_add]

theorem ker_U (n : ℕ) : ker (U n).vecMulLinear = vp n := by
  ext r
  constructor
  · intro h
    have hU := mem_ker.mp h
    have hc : r ∈ ker (brownC n).vecMulLinear := by
      rw [mem_ker, mul_C, hU, map_zero]
    rw [brown_kernel] at hc
    have t := tail_U r
    rw [hU] at t
    have tz : tail (0 : Coeff n) = 0 := by funext v; simp [tail]
    have d : delta n r = r := by rw [delta_eq, ← t, tz, add_zero]
    change pair n r = 0
    rw [← d, ← split_full, mem_ker.mp hc]
    funext x y z
    simp [split3]
  · intro h
    have hc : r ∈ ker (brownC n).vecMulLinear := by
      rw [brown_kernel]
      exact full_vp n h
    have e := split_C r
    rw [mem_ker.mp hc, map_zero, delta_vp h] at e
    exact mem_ker.mpr e.symm

/-- Li's map ξ̃ using period polynomials in the first two slots. -/
def xi (n : ℕ) : pv n →ₗ[ℚ] ker (W n).vecMulLinear :=
  ((U n).vecMulLinear.domRestrict (pv n)).codRestrict _ (by
    intro p
    have hc : p.val ∈ ker (brownC n).vecMulLinear := by
      rw [(depth_three_kernel n).1]
      exact Submodule.mem_sup_right p.property
    rw [mem_ker, mul_C] at hc
    exact hc)

theorem xi_apply (p : pv n) :
    (xi n p).val = (U n).vecMulLinear p.val := rfl

theorem xi_injective (n : ℕ) : Function.Injective (xi n) := by
  intro a b h
  have e : (U n).vecMulLinear a.val = (U n).vecMulLinear b.val :=
    congrArg Subtype.val h
  have k : a.val - b.val ∈ vp n := by
    rw [← ker_U, mem_ker, map_sub, e, sub_self]
  exact Subtype.ext (sub_eq_zero.mp (Submodule.disjoint_def.mp
    (depth_three_kernel n).2 _ k ((pv n).sub_mem a.property b.property)))

theorem xi_surjective (n : ℕ) : Function.Surjective (xi n) := by
  intro r
  have e := lift_W r.property
  have k : -tail r.val ∈ ker (brownC n).vecMulLinear := by
    rw [mem_ker, mul_C, e]
    exact r.property
  rw [(depth_three_kernel n).1] at k
  obtain ⟨a, ha, b, hb, eq⟩ := Submodule.mem_sup.mp k
  rw [← ker_U, mem_ker] at ha
  rw [← eq, map_add, ha, zero_add] at e
  exact ⟨⟨b, hb⟩, Subtype.ext e⟩

/-- The depth-three case of Tasaka's isomorphism conjecture. -/
theorem xi_bijective (n : ℕ) : Function.Bijective (xi n) :=
  ⟨xi_injective n, xi_surjective n⟩

def tasakaEquiv (n : ℕ) : pv n ≃ₗ[ℚ] ker (W n).vecMulLinear :=
  LinearEquiv.ofBijective (xi n) (xi_bijective n)

theorem tasakaEquiv_apply (p : pv n) :
    (tasakaEquiv n p).val = (U n).vecMulLinear p.val := rfl

/- The matrix in Dietze–Manai–Nöbel–Wagner (3.1) is W - 1.
   Its restriction to the same space is the negative of Li's map. -/
private theorem decompose_row (u v : Idx n) :
    W n u v = U n ((rotate n).symm u) ((rotate n).symm v) +
        U n ((exchange n).symm u) v - (if u = exchange n v then 1 else 0) := by
  simp only [W, U, Matrix.of_apply, Equiv.symm_apply_eq, Equiv.apply_symm_apply]
  dsimp only [exchange, rotate, Equiv.coe_fn_mk, Equiv.coe_fn_symm_mk]
  ring!

private theorem decompose_W (z : Coeff n) :
    (W n).vecMulLinear (move n z) = move n ((U n).vecMulLinear z) +
      (U n).vecMulLinear ((move n z) ∘ exchange n) - (move n z) ∘ exchange n := by
  funext v
  have first :
      (∑ u, move n z u * U n ((rotate n).symm u) ((rotate n).symm v)) =
        move n ((U n).vecMulLinear z) v :=
    (rotate n).symm.sum_comp (fun u => z u * U n u ((rotate n).symm v))
  simp only [Pi.add_apply, Pi.sub_apply, Function.comp_apply, Matrix.vecMulLinear_apply,
    Matrix.vecMul, dotProduct, decompose_row, mul_sub, mul_add, sum_add_distrib,
    sum_sub_distrib, mul_ite, mul_one, mul_zero, sum_ite_eq', mem_univ, ite_true, reindex]
  rw [first]
  rfl

theorem sign_on_pv {r : Coeff n} (hr : r ∈ pv n) :
    (W n - 1).vecMulLinear r = -(U n).vecMulLinear r := by
  obtain ⟨z, hz, rfl⟩ := Submodule.mem_map.mp hr
  have hs : (move n z) ∘ exchange n = -(move n z) := by
    funext v
    exact (skewTail_iff z).mp (vp_skew n hz) ((rotate n).symm v)
  rw [← ker_U, mem_ker] at hz
  have h : (W n - 1).vecMulLinear (move n z) =
      (W n).vecMulLinear (move n z) - move n z := by
    simp only [Matrix.vecMulLinear_apply, Matrix.vecMul_sub, Matrix.vecMul_one]
  rw [h, decompose_W, hs, hz, map_zero, map_neg]
  abel

/-- The map of Dietze et al., Conjecture 3.3, at depth 3. -/
def tasakaMap (n : ℕ) : pv n →ₗ[ℚ] ker (W n).vecMulLinear := -xi n

theorem tasakaMap_apply (p : pv n) :
    (tasakaMap n p).val = (W n - 1).vecMulLinear p.val :=
  (sign_on_pv p.property).symm

theorem tasakaMap_bijective (n : ℕ) : Function.Bijective (tasakaMap n) := by
  constructor
  · intro a b h
    exact xi_injective n (neg_injective (show -(xi n a) = -(xi n b) from h))
  · intro r
    obtain ⟨p, hp⟩ := xi_surjective n (-r)
    exact ⟨p, show -(xi n p) = r by rw [hp, neg_neg]⟩

theorem ker_W_dimension (n : ℕ) :
    Module.finrank ℚ (ker (W n).vecMulLinear) = countOS n := by
  have e : pv n = range ((move n).domRestrict (vp n)) := by
    ext r
    constructor
    · rintro ⟨z, hz, rfl⟩
      exact ⟨⟨z, hz⟩, rfl⟩
    · rintro ⟨z, rfl⟩
      exact ⟨z.val, z.property, rfl⟩
  have hi : Function.Injective ((move n).domRestrict (vp n)) := by
    intro a b h
    apply Subtype.ext
    funext v
    have t : a.val ((rotate n).symm (rotate n v)) =
        b.val ((rotate n).symm (rotate n v)) := congrFun h (rotate n v)
    simpa only [Equiv.symm_apply_apply] using t
  rw [← (tasakaEquiv n).finrank_eq, e, finrank_range_of_inj hi, period_dimension]

/-- The defining polynomial equation for W_{N,3}, Dietze et al., §2.1. -/
def Period (p : Coeff n) : Prop := ∀ x y z : ℂ,
  encode n p x y z = encode n p (y-x) y z - encode n p (y-x) x z

theorem period_iff (p : Coeff n) : Period p ↔ p ∈ pv n := by
  have shift (q : Coeff n) (x y z a : ℂ) :
      encode n q z (x-y) a = encode n q z (y-x) a := by
    simp only [encode, combine_eval, mon, powE_swap _ x y]
  constructor
  · intro hp
    let q : Coeff n := p ∘ rotate n
    have h : move n q = p := by
      funext u
      exact congrArg p ((rotate n).apply_symm_apply u)
    refine Submodule.mem_map.mpr ⟨q, ?_, h⟩
    change pair n q = 0
    rw [← h] at hp
    funext z x y
    have e := hp x y z
    simp only [encode_move] at e
    rw [pair_eval, shift q x y z x, shift q x y z y]
    change _ = (0 : ℂ)
    linear_combination e
  · rintro ⟨q, hq, rfl⟩ x y z
    have h : pair n q = 0 := hq
    have e := pair_eval q z x y
    rw [h, shift q x y z x, shift q x y z y] at e
    simp only [Pi.zero_apply] at e
    simp only [encode_move]
    linear_combination -e

/-- Every left annihilator of E_{N,3} has a unique preimage satisfying
    the literal period equation under right multiplication by E_{N,3} - I. -/
theorem tasaka_depth_three (r : Coeff n) (h : (W n).vecMulLinear r = 0) :
    ∃! p : Coeff n, Period p ∧ (W n - 1).vecMulLinear p = r := by
  obtain ⟨p, hp⟩ := (tasakaMap_bijective n).2 ⟨r, h⟩
  refine ⟨p.val, ⟨(period_iff _).2 p.property, ?_⟩, ?_⟩
  · rw [← tasakaMap_apply p, hp]
  · rintro q ⟨hq, he⟩
    let t : pv n := ⟨q, (period_iff _).1 hq⟩
    have eq : tasakaMap n t = tasakaMap n p := by
      rw [hp]
      apply Subtype.ext
      rw [tasakaMap_apply]
      exact he
    exact congrArg Subtype.val ((tasakaMap_bijective n).1 eq)

/- Restatement with the actual weight N and odd indices, including
   the weights with no admissible triple. -/
variable {N : ℕ}

def oddForm (p : OddTriple N → ℚ) (x y z : ℂ) : ℂ :=
  ∑ i, (p i : ℂ) * (x^(i.a-1) * (y^(i.b-1) * z^(i.c-1)))

def OddPeriod (p : OddTriple N → ℚ) : Prop := ∀ x y z : ℂ,
  oddForm p x y z = oddForm p (y-x) y z - oddForm p (y-x) x z

private theorem odd_period (p : OddTriple (2*n+9) → ℚ) :
    OddPeriod p ↔ Period (p ∘ oddIndex n) := by
  have h : oddForm p = encode n (p ∘ oddIndex n) := by
    funext x y z
    rw [oddForm, ← (oddIndex n).sum_comp (fun i => (p i : ℂ) *
      (x^(i.a-1) * (y^(i.b-1) * z^(i.c-1))))]
    simp only [encode, combine_eval, mon, powE, oddIndex, Equiv.coe_fn_mk,
      Function.comp_apply, show ∀ a : ℕ, 2*a+3-1=2*(a+1) by intro a; omega]
  unfold OddPeriod Period
  rw [h]

private theorem odd_action (r : OddTriple (2*n+9) → ℚ) :
    (E₃ (2*n+9)).vecMulLinear r ∘ oddIndex n =
      (W n).vecMulLinear (r ∘ oddIndex n) := by
  funext v
  simp only [Function.comp_apply, Matrix.vecMulLinear_apply, Matrix.vecMul, dotProduct]
  rw [← (oddIndex n).sum_comp (fun i => r i * E₃ _ i (oddIndex n v))]
  simp only [E₃_eq]

/-- All weights. The left kernel is exactly the image of the restricted
    period space, with a unique preimage for each left annihilator. -/
theorem tasaka_all_weights (N : ℕ) (r : OddTriple N → ℚ) :
    (E₃ N).vecMulLinear r = 0 ↔
      ∃! p : OddTriple N → ℚ, OddPeriod p ∧ (E₃ N - 1).vecMulLinear p = r := by
  by_cases hN : ∃ n, N = 2*n+9
  · obtain ⟨k,rfl⟩ := hN
    have inj : Function.Injective (fun p : OddTriple (2*k+9) → ℚ => p ∘ oddIndex k) := by
      intro a b hab
      funext i
      obtain ⟨v,rfl⟩ := (oddIndex k).surjective i
      exact congrFun hab v
    have matchF (p : OddTriple (2*k+9) → ℚ) :
        (E₃ (2*k+9) - 1).vecMulLinear p = r ↔
          (W k - 1).vecMulLinear (p ∘ oddIndex k) = r ∘ oddIndex k := by
      have eq : (E₃ (2*k+9) - 1).vecMulLinear p ∘ oddIndex k =
          (W k - 1).vecMulLinear (p ∘ oddIndex k) := by
        have t := odd_action p
        simp only [Matrix.vecMulLinear_apply] at t
        simp only [Matrix.vecMulLinear_apply, Matrix.vecMul_sub, Matrix.vecMul_one]
        funext v
        exact congrArg (fun a => a - p (oddIndex k v)) (congrFun t v)
      rw [← eq]
      exact inj.eq_iff.symm
    have test : (E₃ (2*k+9)).vecMulLinear r = 0 ↔
        (W k).vecMulLinear (r ∘ oddIndex k) = 0 := by
      rw [← odd_action]
      exact inj.eq_iff.symm
    rw [test]
    constructor
    · intro hr
      obtain ⟨p, ⟨hp, he⟩, hu⟩ := tasaka_depth_three _ hr
      let q := p ∘ (oddIndex k).symm
      have hq : q ∘ oddIndex k = p := by
        funext v
        simp only [q, Function.comp_apply, Equiv.symm_apply_apply]
      refine ⟨q, ⟨(odd_period _).2 (hq.symm ▸ hp), (matchF _).2 (by rw [hq, he])⟩, ?_⟩
      rintro s ⟨hs, hsr⟩
      apply inj
      exact (hu _ ⟨(odd_period _).1 hs, (matchF _).1 hsr⟩).trans hq.symm
    · rintro ⟨p, ⟨hp, he⟩, _⟩
      let q : pv k := ⟨p ∘ oddIndex k, (period_iff _).1 ((odd_period _).1 hp)⟩
      rw [← (matchF _).1 he, ← tasakaMap_apply q]
      exact (tasakaMap k q).property
  · have : IsEmpty (OddTriple N) := by
      constructor
      intro u
      have := u.total
      have := u.lower
      have := u.odd
      exact hN ⟨(N-9)/2, by omega⟩
    refine iff_of_true (Subsingleton.elim _ _) ⟨0, ⟨?_, Subsingleton.elim _ _⟩, ?_⟩
    · intro x y z
      simp [oddForm]
    · exact fun _ _ => Subsingleton.elim _ _

#print axioms BrownThree.Tasaka.ker_W_le_range_U
#print axioms BrownThree.Tasaka.ker_U
#print axioms BrownThree.Tasaka.xi_bijective
#print axioms BrownThree.Tasaka.tasakaMap_apply
#print axioms BrownThree.Tasaka.tasakaMap_bijective
#print axioms BrownThree.Tasaka.ker_W_dimension
#print axioms BrownThree.Tasaka.tasaka_depth_three
#print axioms BrownThree.Tasaka.tasaka_all_weights

end
end BrownThree.Tasaka
