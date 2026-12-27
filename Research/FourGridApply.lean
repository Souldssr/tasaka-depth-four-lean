import FourTopTwo
import FourCoupled

/-!
# Applying the polynomial identity to three orders of the large index

Here t is the fixed complementary index. The other two indices of
an input row are u,k ≤ 4 with u+k ≤ 7. The leading index is larger
than m, and its pair with t lies in one of the commuting diagonals.
-/
namespace TasakaFour.Column.Grid
noncomputable section
variable {n m t : ℕ} {q : Tensor}

private theorem scaled {g h : ℕ → Slice}
    (H : ∀ a k u, m < a → a+k+u=2*m-2 → k ≤ 4 → u ≤ 4 → k+u ≤ 7 →
      pair a (a+u) (g k) + pair a (a+k) (h u) = 0)
    (hm : 10 ≤ m) : Coupled m g h := by
  intro k u hk hu hku
  let a := 2*m-2-k-u
  have e := H a k u (by unfold a; omega) (by unfold a; omega) hk hu hku
  unfold momentRow
  rw [show 2*m-2-u-k=a by unfold a; omega]
  change pair a (2*m-2-k) (g k) / Moments.scale a + pair a (2*m-2-u) (h u) / Moments.scale a = 0
  rw [show 2*m-2-k=a+u by unfold a; omega,show 2*m-2-u=a+k by unfold a; omega,
    ← add_div,e,zero_div]

private theorem bd (g : ℕ → Slice) (h : ∀ k i j, g k i j ≠ 0 → i ≤ m ∧ j ≤ m) :
    Bounded m g := by
  intro k i j ne
  by_cases e : g k i j = 0
  · have := h k j i (fun z => ne (e.trans z.symm))
    omega
  · exact h k i j e

theorem third_diagonal (he : Equation n q) (hb : Box n m q) (hz : ∀ a b c, q a b c 0 = 0)
    (hm : 10 ≤ m) (ht : 7 ≤ t) (hn : n+2=2*m+t) (i j : ℕ) (hij : i+j=2*m-3) :
    (q i j 1 t = q j i 1 t ∧ q 1 i j t = q 1 j i t) ∧
    (q i j t 1 = q j i t 1 ∧ q 1 t i j = q 1 t j i) ∧
    (q t i j 1 = q t j i 1 ∧ q t 1 i j = q t 1 j i) := by
  have hi := top_two he hb hz (by omega)
  have z (a b c d : ℕ) (ha : m < a) : q a b c d = 0 := by
    by_contra bad
    have := hb a b c d bad
    omega
  refine ⟨?_,?_,?_⟩
  · refine coupled (g := fun k x y => q x y k t) (h := fun k x y => q k x y t)
      hm (bd _ (fun k x y ne => ?_)) (bd _ (fun k x y ne => ?_))
      (fun x y hs => hi.left x y 0 t (by omega)) (scaled ?_ hm) i j hij
    · have := hb x y k t ne
      omega
    · have := hb k x y t ne
      omega
    · intro a k u ha hsum hk hu hku
      have e := he a u k t (by omega)
      rw [z _ _ _ _ ha,pair_sym (g := fun x y => q u k x y)
        (fun x y _ => hi.right u k x y (by omega)),zero_add,add_zero] at e
      exact e
  · refine coupled (g := fun k x y => q x y t k) (h := fun k x y => q k t x y)
      hm (bd _ (fun k x y ne => ?_)) (bd _ (fun k x y ne => ?_))
      (fun x y hs => hi.left x y t 0 (by omega)) (scaled ?_ hm) i j hij
    · have := hb x y t k ne
      omega
    · have := hb k t x y ne
      omega
    · intro a k u ha hsum hk hu hku
      have e := he a u t k (by omega)
      rw [z _ _ _ _ ha,pair_sym (g := fun x y => q u x y k)
        (fun x y _ => hi.mid u x y k (by omega)),zero_add,add_zero] at e
      exact e
  · refine coupled (g := fun k x y => q t x y k) (h := fun k x y => q t k x y)
      hm (bd _ (fun k x y ne => ?_)) (bd _ (fun k x y ne => ?_))
      (fun x y hs => hi.mid t x y 0 (by omega)) (scaled ?_ hm) i j hij
    · have := hb t x y k ne
      omega
    · have := hb t k x y ne
      omega
    · intro a k u ha hsum hk hu hku
      have e := he a t u k (by omega)
      rw [z _ _ _ _ ha,pair_sym (g := fun x y => q x y u k)
        (fun x y _ => hi.left x y u k (by omega)),zero_add,zero_add] at e
      exact e

#print axioms TasakaFour.Column.Grid.third_diagonal
end
end TasakaFour.Column.Grid
