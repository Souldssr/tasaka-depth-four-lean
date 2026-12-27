import FourFringe
import FourClosed

/-! # Exact face formulas near half the total

All four faces containing the largest label m are determined by
the two-letter kernel on the second face. In particular both triple
commutators vanish when the fixed end letter is m.
-/
namespace TasakaFour.Column
noncomputable section
open Finset
variable {m u g n : ℕ} {q : Tensor}

theorem jump_eq {a b : ℕ} {f h : Slice}
    (s : ∀ i j, i+j=a+b → f i j - f j i = h i j - h j i) :
    jump a b f = jump a b h := by
  unfold jump
  apply sum_congr rfl
  intro i hi
  have := mem_range.mp hi
  rw [s _ _ (by omega)]

namespace Fringe

theorem closed (p : Fringe n m u g q) : Triple.Closed (n-m) m u g (triL q m) := by
  have := p.total
  have := p.room
  refine ⟨by omega,by omega,?_,compatibleL p.eqn p.box p.high m,?_⟩
  · intro i j k ne
    change q i j k m ≠ 0 at ne
    have := p.box i j k m ne
    refine ⟨by omega,?_⟩
    by_contra! bad
    exact ne (p.small _ _ _ bad.1 bad.2.1 bad.2.2).2.2.2
  intro a b c
  have e := outerL p.eqn p.box a b c m
  have z : two (diffL q b c) a m = 0 := by
    unfold two
    rw [jump_vanish (g := diffL q b c) ?_,add_zero]
    · exact sub_eq_zero.mpr (p.third_symm b c a)
    intro i j hi
    have l (a b c d : ℕ) (h : m<c ∨ m<d) : q a b c d = 0 := by
      by_contra ne
      have := p.box _ _ _ _ ne
      omega
    unfold diffL
    rw [l b c i j (by omega),l c b i j (by omega),l b c j i (by omega),l c b j i (by omega)]
  rw [z,zero_add] at e
  exact sub_eq_zero.mp e

theorem equal_delta (p : Fringe n m u g q) (i j c : ℕ) :
    q i j c m - q j i c m = q c i j m - q c j i m := by
  have e := p.closed.all c i j
  unfold Triple.comm Triple.cut triL at e
  linear_combination e

theorem swap (p : Fringe n m u g q) (hm : u+g+2 ≤ m) (i j c : ℕ) :
    q i j c m - q j i c m = q c m i j - q c m j i := by
  by_cases ht : i+j+c+m=n
  · by_cases hc : u < c
    · rw [p.high.right i j c m (by omega),p.high.right j i c m (by omega),
        p.third_symm i j c,p.second_big hc,p.second_big hc,sub_self,sub_self]
    let f : Slice := fun x y => q x y c m - q c m x y
    have e : f i j = f j i := by
      refine jump_half f (i+j) ?_ i j rfl
      intro a b he hl
      have := p.total
      have h : u < b := by omega
      have t := last_face p.eqn (fun _ _ _ _ ne => (p.box _ _ _ _ ne).2.2.2) a b c (by omega)
      have eq : jump a c (fun x y => q b x y m) = 0 := by
        refine jump_vanish (fun x y _ => ?_)
        apply sub_eq_zero.mp
        rw [← p.equal_delta x y b,p.high.right x y b m (by omega),
          p.high.right y x b m (by omega),p.third_symm x y b,sub_self]
      rw [eq,sub_zero,p.third_symm b c a,p.high.mid c b m a (by omega)] at t
      have v := p.second_two a c b (by omega)
      unfold two at v
      unfold f
      rw [jump_sub]
      linear_combination t - v
    unfold f at e
    linear_combination e
  have z (a b c d : ℕ) (h : a+b+c+d ≠ n) : q a b c d = 0 :=
    not_not.mp fun ne => h (p.box _ _ _ _ ne).1
  rw [z i j c m (by omega),z j i c m (by omega),z c m i j (by omega),z c m j i (by omega)]

theorem third (p : Fringe n m u g q) (hm : u+g+2 ≤ m) (i j k : ℕ) :
    q i j m k = q i m j k + q j m i k := by
  by_cases ht : k+i+j+m=n
  · have t := last_face p.eqn (fun _ _ _ _ ne => (p.box _ _ _ _ ne).2.2.2) k i j ht
    have e := p.second_two k j i (by omega)
    have v := p.second_two k i j (by omega)
    unfold two at e v
    rw [jump_eq (a := k) (b := i) (fun x y _ => p.swap hm x y j),
      jump_eq (a := k) (b := j) (f := fun x y => q i x y m)
        (h := fun x y => q i m x y)
        (fun x y _ => (p.equal_delta x y i).symm.trans (p.swap hm x y i))] at t
    linear_combination t - e - v
  have z (a b c d : ℕ) (h : a+b+c+d ≠ n) : q a b c d = 0 :=
    not_not.mp fun ne => h (p.box _ _ _ _ ne).1
  rw [z i j m k (by omega),z i m j k (by omega),z j m i k (by omega),zero_add]

theorem last (p : Fringe n m u g q) (hm : u+g+2 ≤ m) (i j k : ℕ) :
    q i j k m = q i m j k + q j m i k + q k m i j := by
  have hi (a b c : ℕ) (hc : u < c) : q a b c m = q a m b c + q b m a c + q c m a b := by
    rw [p.high.right a b c m (by omega),p.third hm,p.second_big hc,add_zero]
  have step (a b c : ℕ) :
      q a c b m = q a m c b + q c m a b + q b m a c →
      q a b c m = q a m b c + q b m a c + q c m a b := by
    intro h
    linear_combination h - p.equal_delta b c a + p.swap hm b c a
  by_cases hk : u < k
  · exact hi i j k hk
  by_cases hj : u < j
  · exact step i j k (hi i k j hj)
  by_cases he : u < i
  · linear_combination step j i k (hi j k i he) + p.swap hm i j k
  have z (a b c d : ℕ) (h : a+b+c+d<n) : q a b c d = 0 := by
    by_contra ne
    exact h.ne (p.box _ _ _ _ ne).1
  have := p.total
  rw [z i j k m (by omega),z i m j k (by omega),z j m i k (by omega),z k m i j (by omega)]
  ring

end Fringe
#print axioms TasakaFour.Column.Fringe.last
end
end TasakaFour.Column
