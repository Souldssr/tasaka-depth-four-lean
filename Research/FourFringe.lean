import FourHalf
import FourOuter
import FourNarrow
import FourJumpInterval

/-! # The first three faces in a band about half the total

The first face vanishes. On the third face only a short interval
can contribute to the first swap. On the second face the last swap
vanishes outside a complementary interval. The two facts together
give enough zero rows to make the third face symmetric.
-/
namespace TasakaFour.Column
noncomputable section
open Finset
variable {m u g n : ℕ} {q : Tensor}

structure Fringe (n m u g : ℕ) (q : Tensor) : Prop where
  eqn : Equation n q
  box : Box n m q
  high : Above q (m+u)
  total : n+g = 2*(m+u)
  room : 4*g+6 ≤ u

namespace Fringe

theorem small (p : Fringe n m u g q) (a b c : ℕ) (hl : u<a) (hm : u<b) (hr : u<c) :
    q m a b c = 0 ∧ q a m b c = 0 ∧ q a b m c = 0 ∧ q a b c m = 0 := by
  by_cases ht : m+a+b+c=n
  · exact large_entry p.eqn p.high m a b c ht (by omega) (by omega) (by omega)
  have off (a b c d : ℕ) (h : a+b+c+d≠n) : q a b c d = 0 :=
    not_not.mp fun e => h (p.box _ _ _ _ e).1
  exact ⟨off _ _ _ _ ht,off _ _ _ _ (by omega),off _ _ _ _ (by omega),off _ _ _ _ (by omega)⟩

theorem first (p : Fringe n m u g q) : ∀ a b c, q m a b c = 0 := by
  have := p.total
  have := p.room
  have v : Triple.Narrow (n-m) m u g (q m) := by
    refine ⟨by omega,by omega,?_,compatibleR p.eqn p.box p.high m,
      top_eqn p.eqn p.box (by omega)⟩
    intro a b c ne
    have := p.box m a b c ne
    refine ⟨by omega,by omega,by omega,by omega,?_⟩
    by_contra! bad
    exact ne (p.small _ _ _ bad.1 bad.2.1 bad.2.2).1
  exact v.zero

theorem second_big (p : Fringe n m u g q) {b : ℕ} (h : u<b) (a d : ℕ) :
    q b m a d = 0 := (p.high.left b m a d (by omega)).trans (p.first _ _ _)

theorem band (p : Fringe n m u g q) (i j d : ℕ) (ne : q i j m d ≠ q j i m d) :
    i+j+m+d=n ∧ d ≤ m ∧ m ≤ d+g+1 ∧
      u ≤ i+g+1 ∧ i ≤ u+1 ∧ u ≤ j+g+1 ∧ j ≤ u+1 := by
  have e : Triple.comm (triL q d) i j m ≠ 0 := by
    simpa only [Triple.comm,Triple.cut,triL,p.first,sub_zero,ne_eq,sub_eq_zero] using ne
  have := (compatibleL p.eqn p.box p.high d).limits _ _ _ e
  have := p.total
  have ij : i≠j := by rintro rfl; exact ne rfl
  by_cases h : q i j m d = 0
  · have := p.box j i m d (fun he => ne (h.trans he.symm))
    omega
  have := p.box i j m d h
  omega

theorem main (p : Fringe n m u g q) (a b d : ℕ) (ht : a+b+m+d=n)
    (hb : b+g < u) : q b m a d = -jump a b (fun i j => q i j m d) := by
  have t := second_face p.eqn (fun _ _ _ _ ne => (p.box _ _ _ _ ne).2.2) a b d ht
  have := p.total
  rwa [pair_sym (g := fun i j => q b m i j)
    (fun i j _ => p.high.right b m i j (by omega)),add_zero] at t

theorem empty (p : Fringe n m u g q) (a b d : ℕ) (ht : a+b+m+d=n)
    (hb : b+g < u) (hd : d+g+1 < m ∨ m < d) : q b m a d = 0 := by
  rw [p.main _ _ _ ht hb]
  have sym (i j : ℕ) : q i j m d = q j i m d := by
    by_contra ne
    have := p.band i j d ne
    omega
  rw [jump_vanish (g := fun i j => q i j m d) (fun i j _ => sym i j),neg_zero]

theorem third_symm (p : Fringe n m u g q) (i j d : ℕ) : q i j m d = q j i m d := by
  by_contra ne
  have := p.total
  have := p.room
  have h := p.band i j d ne
  let T := i+j
  let A := fun k => if u+g+2+k+g+1 < m then u+g+2+k else u+g+2+k+(g+2)
  have z : ∀ i j, i+j=T → q i j m d = q j i m d := by
    refine jump_interval (l := u-g-1) (h := g+2) (f := fun x y => q x y m d) ?_ A ?_ ?_
    · intro x y _ hn
      have := p.band x y d hn
      omega
    · intro k hk
      have ha : u+g+2 ≤ A k ∧ A k ≤ u+3*g+6 ∧ (A k+g+1<m ∨ m<A k) := by
        unfold A
        split <;> omega
      have ht : 2*u ≤ T+g ∧ T ≤ 2*u+1 := by
        unfold T
        have ij : i≠j := by rintro rfl; exact ne rfl
        omega
      refine ⟨by omega,by omega,?_⟩
      have ht' : A k+(T-A k)+m+d=n := by have : T=i+j := rfl; omega
      have e := p.main (A k) (T-A k) d ht' (by omega)
      rw [p.high.right (T-A k) m (A k) d (by omega),p.empty d (T-A k) (A k) (by omega) (by omega) ha.2.2] at e
      exact neg_eq_zero.mp e.symm
    · intro k _
      unfold A
      split <;> split <;> omega
  exact ne (z _ _ rfl)

theorem second_two (p : Fringe n m u g q) (a b d : ℕ) (ht : a+b+m+d=n) :
    two (fun i j => q b m i j) a d = 0 := by
  rw [two_eq,second_face p.eqn (fun _ _ _ _ ne => (p.box _ _ _ _ ne).2.2) a b d ht,
    jump_vanish (g := fun i j => q i j m d) (fun i j _ => p.third_symm i j d),neg_zero]

theorem second_small (p : Fringe n m u g q) {b : ℕ} (hb : b+g < u) (a d : ℕ) :
    q b m a d = 0 := by
  by_contra ne
  have h := p.box b m a d ne
  rw [p.main a b d (by omega) hb,jump_vanish (g := fun i j => q i j m d)
    (fun i j _ => p.third_symm i j d),neg_zero] at ne
  exact ne rfl

end Fringe
#print axioms TasakaFour.Column.Fringe.first
#print axioms TasakaFour.Column.Fringe.third_symm
#print axioms TasakaFour.Column.Fringe.second_two
end
end TasakaFour.Column
