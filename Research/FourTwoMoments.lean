import FourGridApply
import FourBand

/-! # Two moments for every pair with two positive complementary labels -/
namespace TasakaFour.Column
noncomputable section
variable {n m S : ℕ} {q : Tensor}

theorem two_rows (he : Equation n q) (hb : Box n m q)
    (hs : m+1 < S) (hm : 2*m ≤ S+4) (ha : Above q S)
    (i j r t : ℕ) (hij : i+j=S) (ht : S+r+t=n) (hr : 2 ≤ r) (hu : 2 ≤ t) :
    q i j r t = q j i r t ∧ q r i j t = q r j i t ∧ q r t i j = q r t j i := by
  have det (f : Slice) (h : ∀ x y, f x y ≠ 0 → x ≤ m ∧ y ≤ m)
      (eq : ∀ a k, a+k=S → k≤1 → pair a (a+k) f = 0) : f i j = f j i := by
    have b : Band f S (S-m) 1 := by
      intro a c hsum hl ne
      by_cases hz : f a c = 0
      · have := h c a (fun z => ne (hz.trans z.symm))
        omega
      · have := h a c hz
        omega
    refine b.initial ?_ i j hij
    intro k hk
    have e := eq (S-k) k (by omega) hk
    rwa [show S-k+k=S by omega] at e
  have z (a b c d : ℕ) (hl : m < a) : q a b c d = 0 := by
    by_contra ne
    have := hb _ _ _ _ ne
    omega
  refine ⟨det (fun x y => q x y r t) ?_ ?_,det (fun x y => q r x y t) ?_ ?_,
    det (fun x y => q r t x y) ?_ ?_⟩
  · intro x y ne
    have := hb x y r t ne
    omega
  · intro a k hk hl
    have e := he a k r t (by omega)
    rwa [z a k r t (by omega),pair_sym (g := fun i j => q k i j t)
      (fun x y _ => ha.mid k x y t (by omega)),pair_sym (g := fun i j => q k r i j)
      (fun x y _ => ha.right k r x y (by omega)),zero_add,add_zero,add_zero] at e
  · intro x y ne
    have := hb r x y t ne
    omega
  · intro a k hk hl
    have e := he a r k t (by omega)
    rwa [z a r k t (by omega),pair_sym (g := fun i j => q i j k t)
      (fun x y _ => ha.left x y k t (by omega)),pair_sym (g := fun i j => q r k i j)
      (fun x y _ => ha.right r k x y (by omega)),zero_add,zero_add,add_zero] at e
  · intro x y ne
    have := hb r t x y ne
    omega
  · intro a k hk hl
    have e := he a r t k (by omega)
    rwa [z a r t k (by omega),pair_sym (g := fun i j => q i j t k)
      (fun x y _ => ha.left x y t k (by omega)),pair_sym (g := fun i j => q r i j k)
      (fun x y _ => ha.mid r x y k (by omega)),zero_add,zero_add,zero_add] at e

theorem third_positive (he : Equation n q) (hb : Box n m q) (hz : ∀ a b c, q a b c 0 = 0)
    (hm : 10 ≤ m) (hn : 2*m+5 ≤ n)
    (i j r t : ℕ) (hij : i+j=2*m-3) (ht : i+j+r+t=n) (hr : 0 < r) (hu : 0 < t) :
    q i j r t = q j i r t ∧ q r i j t = q r j i t ∧ q r t i j = q r t j i := by
  by_cases e : r=1
  · subst r
    obtain ⟨⟨a,b⟩,⟨_,d⟩,_⟩ := Grid.third_diagonal (t := t) he hb hz hm
      (by omega) (by omega) i j hij
    exact ⟨a,b,d⟩
  by_cases e' : t=1
  · subst t
    obtain ⟨_,⟨a,_⟩,⟨b,c⟩⟩ := Grid.third_diagonal (t := r) he hb hz hm
      (by omega) (by omega) i j hij
    exact ⟨a,b,c⟩
  exact two_rows he hb (by omega) (by omega) (top_two he hb hz (by omega))
    i j r t hij (by omega) (by omega) (by omega)

#print axioms TasakaFour.Column.third_positive
end
end TasakaFour.Column
