import FourTripleSep

/-! # Vanishing in the separated three-letter case -/
namespace TasakaFour.Column.Triple
noncomputable section
open Finset
variable {m t u : ℕ} {F : Form}

/-- The endpoint with the largest possible mixed sum needs only the
first row of the two-letter system. -/
theorem Separated.edge (p : Separated t m u F) (h : Eqn t F) (k : ℕ) :
    comm F u m k = 0 := by
  by_contra ne
  have facts := p.bounds u m k ne
  have e := sub_eqn h (m+u) 0 k (by omega)
  have zero : F (m+u) k 0 = 0 := by
    have w := end_eqn h 0 (m+u) k (by omega)
    simpa [jump] using w
  have cancel : pair (m+u) (m+u+k) (fun i j => cut F i j 0) = 0 := by
    apply pair_sym
    intro i j _
    apply sub_eq_zero.mp
    change comm F i j 0 = 0
    by_contra bad
    have := p.bounds _ _ _ bad
    omega
  rw [cancel,p.endpt h _ _ (by omega) le_rfl,zero,Nat.add_zero,sub_zero,sub_zero,zero_add] at e
  apply ne
  refine sub_eq_zero.mpr (diagonal (fun i j => cut F i j k) (m+u) ?_ u m (by omega))
  intro x hx
  have card : ((range (m+u+1)).filter fun i =>
      i < m+u-i ∧ cut F i (m+u-i) k ≠ cut F (m+u-i) i k).card ≤ 1 := by
    refine le_trans (card_le_card (t := {u}) ?_) (by simp)
    intro i hi
    obtain ⟨_,hl,hd⟩ := mem_filter.mp hi
    have := p.bounds i (m+u-i) k (sub_ne_zero.mpr hd)
    rw [mem_singleton]
    omega
  have : x=0 := by omega
  simpa only [this,Nat.sub_zero] using e

/-- At a fixed small index the iterated commutator is constant along
the high pair. Moving one unit at a time reaches zero off the support,
or the preceding endpoint. -/
theorem Separated.all_comm (p : Separated t m u F) (h : Eqn t F) :
    ∀ i j k, comm F i j k = 0 := by
  have small (i : ℕ) (hi : i ≤ u) : ∀ j k, comm F i j k = 0 := by
    induction i using Nat.strong_induction_on with
    | h i ih =>
      have lower (x y z : ℕ) (hx : x < i) : comm F x y z = 0 :=
        ih x hx (by omega) y z
      have down (k : ℕ) : ∀ j, comm F i j k = 0 := by
        induction k using Nat.strong_induction_on with
        | h k step =>
          intro j
          by_contra ne
          have facts := p.bounds i j k ne
          have := p.gap
          by_cases hk : u+1 < k
          · have tr := shift h i (k-1) j (by omega) (p.left _ _ _ (by omega) (by omega)) lower
            rw [show k-1+1=k by omega,step (k-1) (by omega) (j+1)] at tr
            exact ne ((p.sym i j k (by omega) (by omega)).trans tr)
          · have e : i=u := by omega
            have f : j=m := by omega
            rw [e,f,p.edge h] at ne
            exact ne rfl
      exact fun j k => down k j
  intro i j k
  by_contra ne
  have facts := p.bounds i j k ne
  by_cases hi : i ≤ u
  · exact ne (small i hi j k)
  · exact ne (by rw [flip,small j (by omega) i k,neg_zero])

theorem separated_zero (h : Eqn t F) (p : Separated t m u F) : ∀ i j k, F i j k = 0 :=
  comm_zero h (fun i j k e => (p.supp i j k e).1) (p.all_comm h)

#print axioms TasakaFour.Column.Triple.Separated.edge
#print axioms TasakaFour.Column.Triple.separated_zero
end
end TasakaFour.Column.Triple
