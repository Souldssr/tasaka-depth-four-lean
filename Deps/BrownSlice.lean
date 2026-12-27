import BrownAlternate
import BrownLie

/- Group the rows of the depth-two bracket by weight. -/
namespace BrownThree
noncomputable section
open Finset Polynomial
variable {n k : ℕ}

theorem Alternates.sum {ι : Type} (s : Finset ι) (a : ι → ℂ) (f : ι → Bi)
    (h : ∀ i ∈ s, Alternates k (f i)) :
    Alternates k (fun x y => ∑ i ∈ s, a i * f i x y) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [sum_empty]
    exact ⟨fun _ _ => (neg_zero).symm,fun _ _ => (neg_zero).symm,
      fun _ _ _ => (mul_zero _).symm,0,by simp,fun x => eval_zero⟩
  | @insert i s hi ih =>
    have g := h i (mem_insert_self _ _)
    have b := ih (fun j hj => h j (mem_insert_of_mem hj))
    simp only [sum_insert hi]
    constructor
    · intro x y
      rw [g.swap,b.swap]
      ring
    · intro x y
      rw [g.flip,b.flip]
      ring
    · intro t x y
      rw [g.scale,b.scale]
      ring
    · obtain ⟨p,hp,ep⟩ := g.degree
      obtain ⟨q,hq,eq⟩ := b.degree
      refine ⟨C (a i)*p+q,?_,?_⟩
      · apply (natDegree_add_le _ _).trans
        refine max_le (natDegree_mul_le.trans ?_) hq
        rwa [natDegree_C,zero_add]
      · intro x
        rw [eval_add,eval_mul,eval_C,ep,eq]

def sliceSet (n k : ℕ) := univ.filter (fun u : Idx n => u.b+u.c=k)
def piece (r : Coeff n) (k : ℕ) : Bi := fun y z =>
  ∑ u ∈ sliceSet n k, (r u : ℂ) * iharaTwo u.b u.c y z

theorem piece_alt (r : Coeff n) (k : ℕ) : Alternates (k+2) (piece r k) :=
  Alternates.sum (sliceSet n k) (fun u => r u) (fun u => iharaTwo u.b u.c)
    (fun u hu => alternating_ihara _ _ _ (by rw [(mem_filter.mp hu).2]))

theorem piece_sum (r : Coeff n) (x y z : ℂ) :
    pair n r x y z - pair n (r ∘ back n) x y z =
      ∑ k ∈ range (n+1), powE (n-k) x * piece r k y z := by
  have m : ∀ u ∈ (univ : Finset (Idx n)), u.b+u.c ∈ range (n+1) := by
    intro u _
    rw [mem_range]
    have := u.total
    omega
  have t := sum_fiberwise_of_maps_to (g := fun u : Idx n => u.b+u.c) m
    (fun u => (r u : ℂ) * (powE u.a x * iharaTwo u.b u.c y z))
  calc
    _ = ∑ u, (r u : ℂ) * (powE u.a x * iharaTwo u.b u.c y z) := by
      rw [pair,combine_eval,combine_eval,← (back n).sum_comp
        (fun u => ((r ∘ back n) u : ℂ) * pairRow u x y z),← sum_sub_distrib]
      apply sum_congr rfl
      intro u _
      change (r u : ℂ) * (powE u.a x * two u.b u.c y z) -
        (r u : ℂ) * (powE u.a x * two u.c u.b y z) = _
      rw [iharaTwo,mul_sub,mul_sub]
    _ = _ := by
      rw [← t]
      apply sum_congr rfl
      intro k _
      rw [piece,mul_sum]
      apply sum_congr rfl
      intro u hu
      have := (mem_filter.mp hu).2
      have := u.total
      rw [show n-k=u.a by omega]
      ring

theorem skewTail_iff (r : Coeff n) :
    r ∈ skewTail n ↔ ∀ u, r (back n u) = -r u := by
  change symTail n r = 0 ↔ _
  constructor
  · intro h u
    have a : r u + r (back n u) = 0 := congrFun h u
    linear_combination a
  · intro h
    funext u
    exact (congrArg (r u + ·) (h u)).trans (add_neg_cancel _)

theorem vp_of_piece {r : Coeff n} (hs : r ∈ skewTail n)
    (h : ∀ k ∈ range (n+1), piece r k = 0) : r ∈ vp n := by
  have e : r ∘ back n = -r := funext ((skewTail_iff r).mp hs)
  change pair n r = 0
  funext x y z
  have a := piece_sum r x y z
  rw [e,map_neg,sum_eq_zero (fun k hk => by rw [h k hk]; exact mul_zero _)] at a
  simp only [Pi.neg_apply] at a
  change pair n r x y z = 0
  linear_combination a/2

end
end BrownThree
