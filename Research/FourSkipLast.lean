import FourTailOrder

/-!
# The smallest nonzero last index

Every zero slice at the end supplies a moment for every diagonal of
the last two entries. With the ordered tests the moments also detect
all swaps in slices with small first entry.
-/
namespace TasakaFour.Column
noncomputable section
open Finset
variable {n m p : ℕ} {q : Tensor}

def SkipLast (p : ℕ) (q : Tensor) : Prop :=
  ∀ a b c d, d ≤ p → q a b c d = 0

theorem skip_zero (he : Equation n q) (hb : Box n m q) : SkipLast 0 q := by
  intro a b c d hd
  rw [show d=0 by omega]
  simpa [jump] using move_all he hb 0 a b c

namespace SkipLast
variable (z : SkipLast p q)
include z

theorem moment (he : Equation n q) (hb : Box n m q) (a b s k : ℕ)
    (hk : k ≤ p) (hs : k ≤ s) : pair (s-k) s (fun i j => q a b i j) = 0 := by
  have v (i j t : ℕ) := z i j t k hk
  have e := move_all he hb (s-k) a b k
  have l : jump (s-k) a (fun i j => q i j b k) = 0 :=
    jump_vanish (fun i j _ => (v i j b).trans (v j i b).symm)
  have r : jump (s-k) b (fun i j => q a i j k) = 0 :=
    jump_vanish (fun i j _ => (v a i j).trans (v a j i).symm)
  rw [l,r,add_zero,add_zero] at e
  have t := jump_flip (s-k) k (fun i j => q a b i j)
  rw [v,show s-k+k=s by omega,zero_add] at t
  exact t.trans e

theorem swap (he : Equation n q) (hb : Box n m q) (a b i j : ℕ)
    (h : ∀ x y, x+y=i+j → x<y → p<x → q a b x y = q a b y x) :
    q a b i j = q a b j i := by
  let w := min p (i+j)
  have u : Band (fun x y => q a b x y) (i+j) 0 w := by
    intro x y ht lt ne
    have : x ≤ p := le_of_not_gt (fun g => ne (h x y ht lt g))
    unfold w
    omega
  refine u.initial ?_ i j rfl
  intro k hk
  unfold w at hk
  exact z.moment he hb a b (i+j) k (by omega) (by omega)

theorem small_sum (he : Equation n q) (hb : Box n m q) (a b i j : ℕ)
    (hs : i+j ≤ 2*p+2) : q a b i j = q a b j i :=
  z.swap he hb a b i j (fun _ _ _ _ _ => by omega)

theorem next_low (he : Equation n q) (hb : Box n m q) (a b c : ℕ)
    (hc : c ≤ p) : q a b c (p+1) = 0 :=
  (z.small_sum he hb a b c (p+1) (by omega)).trans (z a b _ _ hc)

theorem ordered_swap (he : Equation n q) (hb : Box n m q) (h : TailOrder q)
    (a b i j : ℕ) (ha : a ≤ p) : q a b i j = q a b j i :=
  z.swap he hb a b i j (fun _ _ _ _ _ => h _ _ _ _ (by omega) (by omega))

theorem next_row (he : Equation n q) (hb : Box n m q) (h : TailOrder q)
    (a b c : ℕ) (ha : a ≤ p) (ht : b+a+c+(p+1)=n) :
    q b a c (p+1) + pair b (b+a) (fun i j => q i j c (p+1)) +
      pair b (b+c) (fun i j => q a i j (p+1)) = 0 := by
  have e := he b a c (p+1) ht
  rwa [pair_sym (g := fun i j => q a c i j)
    (fun i j _ => z.ordered_swap he hb h a c i j ha) b,add_zero] at e

theorem next_moment (he : Equation n q) (hb : Box n m q) (h : TailOrder q)
    (a s k : ℕ) (ha : a ≤ p) (hk : k ≤ p) (hs : k ≤ s) (ht : a+s+(p+1)=n) :
    pair (s-k) s (fun i j => q a i j (p+1)) = 0 := by
  have e := z.next_row he hb h a (s-k) k ha (by omega)
  have g (i j : ℕ) := z.next_low he hb i j k hk
  rw [g,pair_sym (g := fun i j => q i j k (p+1)) (fun i j _ => (g i j).trans (g j i).symm),
    zero_add,zero_add,show s-k+k=s by omega] at e
  exact e

end SkipLast
#print axioms TasakaFour.Column.SkipLast.moment
#print axioms TasakaFour.Column.SkipLast.next_low
#print axioms TasakaFour.Column.SkipLast.ordered_swap
#print axioms TasakaFour.Column.SkipLast.next_moment
end
end TasakaFour.Column
