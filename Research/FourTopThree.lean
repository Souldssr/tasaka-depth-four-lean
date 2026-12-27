import FourTwoMoments
import FourSumRecover

/-!
# Applying the polynomial identity to three orders of the large index

Here t is the fixed complementary index. The other two indices of
an input row are u,k ≤ 3. The leading index is larger
than m, and its pair with t lies in one of the commuting diagonals.
-/
namespace TasakaFour.Column.SumGrid
noncomputable section
variable {n m t : ℕ} {q : Tensor}

private theorem scaled {g h : ℕ → Slice}
    (H : ∀ a k u, m < a → a+k+u=2*m-3 → k ≤ 3 → u ≤ 3 →
      pair a (a+u) (g k) + pair a (a+k) (h u) = 0)
    (hm : 10 ≤ m) : Coupled m g h := by
  intro k u hk hu
  let a := 2*m-3-k-u
  have e := H a k u (by unfold a; omega) (by unfold a; omega) hk hu
  unfold momentRow
  rw [show 2*m-3-u-k=a by unfold a; omega]
  change pair a (2*m-3-k) (g k) / Moments.scale a + pair a (2*m-3-u) (h u) / Moments.scale a = 0
  rw [show 2*m-3-k=a+u by unfold a; omega,show 2*m-3-u=a+k by unfold a; omega,
    ← add_div,e,zero_div]

private theorem bd (g : ℕ → Slice) (h : ∀ k i j, g k i j ≠ 0 → i ≤ m ∧ j ≤ m) :
    Grid.Bounded m g := by
  intro k i j ne
  by_cases e : g k i j = 0
  · have := h k j i (fun z => ne (e.trans z.symm))
    omega
  · exact h k i j e

theorem third_zero (he : Equation n q) (hb : Box n m q) (hz : ∀ a b c, q a b c 0 = 0)
    (hm : 10 ≤ m) (ht : 7 ≤ t) (hn : n+3=2*m+t)
    (hl : ∀ i j, i+j=2*m-3 → q i j 0 t = q j i 0 t) (i j : ℕ) (hij : i+j=2*m-3) :
    q 0 i j t = q 0 j i t ∧ q 0 t i j = q 0 t j i ∧ q t 0 i j = q t 0 j i := by
  have hi := top_two he hb hz (by omega)
  have z (a b c d : ℕ) (ha : m < a) : q a b c d = 0 := by
    by_contra bad
    have := hb a b c d bad
    omega
  refine ⟨?_,?_,?_⟩
  · refine coupled (g := fun k x y => q x y k t) (h := fun k x y => q k x y t)
      hm (bd _ (fun k x y ne => ?_)) (bd _ (fun k x y ne => ?_))
      hl (scaled ?_ hm) i j hij
    · have := hb x y k t ne
      omega
    · have := hb k x y t ne
      omega
    · intro a k u ha hsum hk hu
      have e := he a u k t (by omega)
      rw [z _ _ _ _ ha,pair_sym (g := fun x y => q u k x y)
        (fun x y _ => hi.right u k x y (by omega)),zero_add,add_zero] at e
      exact e
  · refine coupled (g := fun k x y => q x y t k) (h := fun k x y => q k t x y)
      hm (bd _ (fun k x y ne => ?_)) (bd _ (fun k x y ne => ?_))
      (fun x y _ => (hz _ _ _).trans (hz _ _ _).symm) (scaled ?_ hm) i j hij
    · have := hb x y t k ne
      omega
    · have := hb k t x y ne
      omega
    · intro a k u ha hsum hk hu
      have e := he a u t k (by omega)
      rw [z _ _ _ _ ha,pair_sym (g := fun x y => q u x y k)
        (fun x y _ => hi.mid u x y k (by omega)),zero_add,add_zero] at e
      exact e
  · refine coupled (g := fun k x y => q t x y k) (h := fun k x y => q t k x y)
      hm (bd _ (fun k x y ne => ?_)) (bd _ (fun k x y ne => ?_))
      (fun x y _ => (hz _ _ _).trans (hz _ _ _).symm) (scaled ?_ hm) i j hij
    · have := hb t x y k ne
      omega
    · have := hb t k x y ne
      omega
    · intro a k u ha hsum hk hu
      have e := he a t u k (by omega)
      rw [z _ _ _ _ ha,pair_sym (g := fun x y => q x y u k)
        (fun x y _ => hi.left x y u k (by omega)),zero_add,zero_add] at e
      exact e

end
end TasakaFour.Column.SumGrid

namespace TasakaFour.Column
noncomputable section
variable {n m : ℕ} {q : Tensor}

theorem top_three (he : Equation n q) (hb : Box n m q) (hz : ∀ a b c, q a b c 0 = 0)
    (hm : 10 ≤ m) (hn : 2*m+5 ≤ n) : Above q (2*m-4) := by
  have top := top_two he hb hz (by omega)
  have same (i j r t : ℕ) (hs : 2*m-4 < i+j) :
      q i j r t = q j i r t ∧ q r i j t = q r j i t ∧ q r t i j = q r t j i := by
    by_cases h : 2*m-3 < i+j
    · exact ⟨top.left _ _ _ _ h,top.mid _ _ _ _ h,top.right _ _ _ _ h⟩
    have hsum : i+j=2*m-3 := by omega
    by_cases et : i+j+r+t=n
    · have z (u : ℕ) (ht : i+j+u=n) :
          q i j 0 u = q j i 0 u ∧ q 0 i j u = q 0 j i u ∧
          q 0 u i j = q 0 u j i ∧ q u 0 i j = q u 0 j i := by
        have first (x y : ℕ) (hxy : x+y=2*m-3) : q x y 0 u = q y x 0 u := by
          refine fill_zero he hz x y u (by omega) ?_
          intro a b ha hb' _
          exact (third_positive he hb hz hm hn x y a b hxy (by omega) ha hb').1
        exact ⟨first i j hsum,SumGrid.third_zero (t := u) he hb hz hm
          (by omega) (by omega) first i j hsum⟩
      by_cases e : r=0
      · subst r
        obtain ⟨a,b,c,_⟩ := z t (by omega)
        exact ⟨a,b,c⟩
      by_cases e' : t=0
      · subst t
        rw [hz,hz,hz,hz]
        exact ⟨rfl,rfl,(z r (by omega)).2.2.2⟩
      exact third_positive he hb hz hm hn i j r t hsum et (by omega) (by omega)
    · have off (a b c d : ℕ) (h' : a+b+c+d≠n) : q a b c d = 0 :=
        not_not.mp fun ne => h' (hb _ _ _ _ ne).1
      rw [off i j r t (by omega),off j i r t (by omega),off r i j t (by omega),
        off r j i t (by omega),off r t i j (by omega),off r t j i (by omega)]
      exact ⟨rfl,rfl,rfl⟩
  exact ⟨fun i j r t h => (same i j r t h).1,fun r i j t h => (same i j r t h).2.1,
    fun r t i j h => (same i j r t h).2.2⟩

#print axioms TasakaFour.Column.top_three
end
end TasakaFour.Column
