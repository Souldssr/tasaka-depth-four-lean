import FourLayer

/-! # Exact rank still needed in the interval for the last maximum -/
namespace TasakaFour.Column
noncomputable section
open LinearMap Module
variable {n : ℕ}

def lowDim (n : ℕ) := finrank ℚ (boundedSpace n (cutoff n))
def used (n : ℕ) := finrank ℚ (range (screening n)) + lowDim n
def need (n : ℕ) := countOOS n - used n
def layerRank (n : ℕ) := finrank ℚ (range (layer n))

theorem used_le (hn : 35 ≤ n) : used n ≤ countOOS n := by
  have h₁ : finrank ℚ (range (screening n)) ≤
      2*countOOS (prefixPart n) + (endPart n+3).choose 3 :=
    (Submodule.finrank_le (range (screening n))).trans_eq
      (dim_target (prefixPart n) (endPart n))
  obtain ⟨ep,hp,_⟩ := parameters hn
  exact (Nat.add_le_add h₁ (bounded_dim ep hp)).trans (edge_cost hn)

theorem layer_identity (hn : 35 ≤ n) :
    (Z n).rank + used n + layerRank n = (n+3).choose 3 := by
  have t := finrank_range_add_finrank_ker (Z n).mulVecLin
  rw [finrank_pi,card_Quad] at t
  unfold layerRank used lowDim
  rw [add_assoc (Z n).rank,add_assoc (finrank ℚ (range (screening n))),add_comm (finrank ℚ (boundedSpace n (cutoff n))),
    layer_dimension hn,finrank_range_add_finrank_ker]
  exact t

theorem need_le (hn : 35 ≤ n) : need n ≤ layerRank n := by
  have := layer_identity hn
  have := upper_bound n
  unfold need
  omega

theorem layer_iff (hn : 35 ≤ n) :
    TasakaSpec.IsomorphismAt (2*n+12) ↔ layerRank n ≤ need n := by
  rw [isomorphism_iff_rank]
  have := layer_identity hn
  have := upper_bound n
  have := used_le hn
  unfold need
  omega

/-- A nonzero point of the last projection has a representative with
last maximum D, strictly bigger than the first maximum A. -/
structure LastLayer (q : Rows n) (A B C D : ℕ) : Prop extends Peaks q A B C D where
  vanish : Vanishes (Z n) q
  tested : screen n q = 0
  below : cutoff n < D
  above : D+3*n/7 ≤ n+1
  a_lt : A < D
  b_le : B ≤ D
  c_le : C ≤ D
  cap : B ≤ A+1
  front : cutoff n < A → B=A+1
  middle : cutoff n < B → B ≤ C

theorem lift_layer (hn : 35 ≤ n) (v : range (layer n)) (ne : v ≠ 0) :
    ∃ (q : Rows n) (A B C D : ℕ), LastLayer q A B C D ∧ high n q = v.val := by
  obtain ⟨q,h⟩ := v.property
  have hv : high n q.val = v.val := h
  have hq : high n q.val ≠ 0 := fun he => ne (Subtype.ext (hv.symm.trans he))
  have qne : q.val ≠ 0 := fun e => hq (by rw [e,map_zero])
  obtain ⟨A,B,C,D,p⟩ := has_peaks qne
  have hz := vanishes_iff.mpr (mem_ker.mp q.property.2)
  have ht := mem_ker.mp q.property.1
  obtain ⟨h₁,h₂,ha,hb,hd⟩ := p.prefix_caps hn hz ht
  have lo : cutoff n < D := by
    by_contra! h'
    exact hq ((high_zero hn _).mpr fun u hu => le_trans (p.top u hu).2.2.2 h')
  exact ⟨q.val,A,B,C,D,⟨p,hz,ht,lo,hd,by omega,by omega,h₂,h₁,ha,hb⟩,hv⟩

theorem layer_test (hn : 35 ≤ n) {ι : Type} [Fintype ι]
    (f : Rows (prefixPart n) →ₗ[ℚ] (ι → ℚ)) (hf : Fintype.card ι ≤ need n)
    (h : ∀ (q : Rows n) (A B C D : ℕ), LastLayer q A B C D → f (high n q) = 0 →
      ∀ v : Quad n, v.d = D → q v = 0) : TasakaSpec.IsomorphismAt (2*n+12) := by
  let t := f.domRestrict (range (layer n))
  have inj : Function.Injective t := by
    intro x y hxy
    apply sub_eq_zero.mp
    by_contra ne
    obtain ⟨q,A,B,C,D,p,eq⟩ := lift_layer hn (x-y) ne
    have he : f (high n q) = 0 := by
      rw [eq]
      exact (map_sub f x.val y.val).trans (sub_eq_zero.mpr hxy)
    obtain ⟨u,hu,e⟩ := p.last
    exact hu (h _ _ _ _ _ p he u e)
  apply (layer_iff hn).mpr
  have b := finrank_le_finrank_of_injective inj
  rw [finrank_pi] at b
  exact b.trans hf

theorem LastLayer.large_swap (hn : 35 ≤ n) {q : Rows n} {A B C D : ℕ}
    (p : LastLayer q A B C D) : ¬ FaceSym n D (values q) := by
  have ha : ∀ i j k l, values q i j k l ≠ 0 → i < D := by
    intro i j k l ne
    unfold values at ne
    split at ne
    next ht => exact lt_of_le_of_lt (p.top ⟨i,j,k,l,ht⟩ ne).1 p.a_lt
    next => exact (ne rfl).elim
  have hb : Box n D (values q) := by
    apply boxed
    intro v hv
    have := p.top v hv
    have := p.a_lt
    have := p.b_le
    have := p.c_le
    omega
  have hD : n < 3*D := by
    have := p.below
    unfold cutoff at this
    omega
  refine face_obstruction (equation_of_column p.vanish) hb hD ha ?_
  obtain ⟨v,hv,e⟩ := p.last
  exact ⟨v.a,v.b,v.c,by rw [← e,values_at]; exact hv⟩

theorem swap_test (hn : 35 ≤ n) {ι : Type} [Fintype ι]
    (f : Rows (prefixPart n) →ₗ[ℚ] (ι → ℚ)) (hf : Fintype.card ι ≤ need n)
    (h : ∀ (q : Rows n) (A B C D : ℕ), LastLayer q A B C D → f (high n q) = 0 →
      FaceSym n D (values q)) : TasakaSpec.IsomorphismAt (2*n+12) :=
  layer_test hn f hf (fun _ _ _ _ _ p he => (p.large_swap hn (h _ _ _ _ _ p he)).elim)

#print axioms TasakaFour.Column.LastLayer.large_swap
#print axioms TasakaFour.Column.swap_test
#print axioms TasakaFour.Column.used_le
#print axioms TasakaFour.Column.layer_identity
#print axioms TasakaFour.Column.layer_iff
#print axioms TasakaFour.Column.lift_layer
#print axioms TasakaFour.Column.layer_test
end
end TasakaFour.Column
