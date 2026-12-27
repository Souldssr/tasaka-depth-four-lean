import FourBracketPanel

/-!
# The outer pair of a left-normed bracket

A pair above the cutoff by at least two may occur only in
opposite positions. At the largest such sum the middle entries
are interchangeable. The outer entries are then skew.
-/
namespace TasakaFour.Column
noncomputable section
open Finset
variable {n m S t : ℕ} {q : Tensor}

theorem outer_skew (he : Equation n q) (hb : Box n m q) (h : Above q S)
    {x d : ℕ} (hd : S+1 < x+d) (i j : ℕ) :
    bracket q x i j d = -bracket q d j i x := by
  have z : bracket q x i d j = 0 := by
    by_contra ne
    exact hd.not_ge (bracket_limits he hb h ne).2.2
  have z' : bracket q d j x i = 0 := by
    by_contra ne
    have := bracket_limits he hb h ne
    omega
  simpa only [z,z',sub_zero,zero_sub] using bracket_cross q x i j d

def OuterBound (q : Tensor) (t : ℕ) : Prop :=
  ∀ x i j d, bracket q x i j d ≠ 0 → x+d ≤ t

theorem outer_symmetric (he : Equation n q) (hb : Box n m q) (h : Above q S)
    {x d : ℕ} (hd : S+1 < x+d) (top : OuterBound q (x+d)) (i j : ℕ) :
    bracket q x i j d = bracket q x j i d := by
  refine jump_detect (panel q x d) (i+j) ?_ i j rfl
  intro a b _
  have f : frontComm q x b d a = 0 := by
    by_contra ne
    exact hd.not_ge (comm_limits he hb h ne).2.2
  have u : jump a x (fun y z => doubleCut q y z b d) = 0 := by
    apply jump_vanish
    intro y z hy
    apply sub_eq_zero.mp
    rw [doubleCut_diff]
    by_contra ne
    have := top y z b d ne
    omega
  have v : jump a d (fun y z => bracket q x b y z) = 0 := by
    apply jump_vanish
    intro y z hy
    have l : bracket q x b y z = 0 := by
      by_contra ne
      have := bracket_limits he hb h ne
      omega
    have r : bracket q x b z y = 0 := by
      by_contra ne
      have := top x b z y ne
      omega
    exact l.trans r.symm
  have e := bracket_move he hb x b d a
  rw [f,u,v,zero_add,zero_add,add_zero] at e
  exact e

theorem outer_exists (hb : Box n m q) (hp : ∃ x i j d, bracket q x i j d ≠ 0 ∧ t < x+d) :
    ∃ x i j d, bracket q x i j d ≠ 0 ∧ t < x+d ∧ OuterBound q (x+d) := by
  classical
  let V := (range (n+1)).filter fun u => ∃ x i j d, bracket q x i j d ≠ 0 ∧ x+d=u
  have mem {x i j d : ℕ} (ne : bracket q x i j d ≠ 0) : x+d ∈ V := by
    have := bracket_bound hb x i j d ne
    exact mem_filter.mpr ⟨mem_range.mpr (by omega),x,i,j,d,ne,rfl⟩
  obtain ⟨x,i,j,d,ne,e⟩ := hp
  have hn : V.Nonempty := ⟨_,mem ne⟩
  obtain ⟨x',i',j',d',ne',eq⟩ := (mem_filter.mp (max'_mem V hn)).2
  refine ⟨x',i',j',d',ne',?_,?_⟩
  · exact eq.symm ▸ e.trans_le (le_max' _ _ (mem ne))
  · intro a b c d h
    rw [eq]
    exact le_max' _ _ (mem h)

theorem outer_half (he : Equation n q) (hb : Box n m q) (h : Above q S) (hs : 2*S ≤ n) :
    OuterBound q (S+1) := by
  by_contra! bad
  obtain ⟨x,i,j,d,ne,hd,top⟩ := outer_exists hb (t := S+1) (by
    unfold OuterBound at bad
    push Not at bad
    exact bad)
  have ht := (bracket_bound hb x i j d ne).1
  have sm := outer_symmetric he hb h hd top i j
  have o := outer_skew he hb h hd i j
  have r : bracket q d j i x ≠ 0 := neg_ne_zero.mp (o ▸ ne)
  have s : bracket q x j i d ≠ 0 := sm ▸ ne
  have r' : bracket q d i j x ≠ 0 := neg_ne_zero.mp (outer_skew he hb h hd j i ▸ s)
  have a := bracket_limits he hb h ne
  have b := bracket_limits he hb h r
  have c := bracket_limits he hb h s
  have e := bracket_limits he hb h r'
  have xd : x=d := by omega
  subst d
  exact ne (by linarith)

#print axioms TasakaFour.Column.outer_symmetric
#print axioms TasakaFour.Column.outer_half
end
end TasakaFour.Column
