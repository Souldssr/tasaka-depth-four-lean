import FourJointZero
import FourTopTwo

/-!
# Exchanges near the largest index in a box

At pair sum S = 2m - r at most (r+1)/2 independent differences
can remain. For r ≥ 3 the corresponding rows see strictly larger
pair sums, provided both complementary indices are at least r-1.
-/
namespace TasakaFour.Column.Recovery
noncomputable section

variable {n m S : ℕ} {q : Tensor}

def Rim (q : Tensor) (S x y : ℕ) : Prop :=
  ∀ i j, i+j=S →
    q i j x y = q j i x y ∧ q x i j y = q x j i y ∧ q x y i j = q x y j i

theorem rim_step (he : Equation n q) (hb : Box n m q)
    (step : ∀ T x y, S < T → T+x+y = n →
      2*m ≤ T+x+1 → 2*m ≤ T+y+1 → Rim q T x y)
    (hs : S+3 ≤ 2*m) (lo : 4*m ≤ 3*S)
    (x y : ℕ) (wt : S+x+y=n) (hx : 2*m ≤ S+x+1) (hy : 2*m ≤ S+y+1) :
    Rim q S x y := by
  let u := (2*m-S-1)/2
  have hu : 2*m ≤ S+2*u+2 ∧ m+u < S ∧ u < x ∧ u < y := by
    unfold u
    omega
  intro i j hij
  have det (f : Slice) (h : ∀ a b, f a b ≠ 0 → a ≤ m ∧ b ≤ m)
      (eq : ∀ a k, a+k=S → k≤u → pair a (a+k) f = 0) : f i j = f j i := by
    have b : Band f S (S-m) u := by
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
  refine ⟨det (fun a b => q a b x y) (fun a b ne => ?_) ?_,
    det (fun a b => q x a b y) (fun a b ne => ?_) ?_,
    det (fun a b => q x y a b) (fun a b ne => ?_) ?_⟩
  · have := hb a b x y ne
    omega
  · intro a k hk hl
    have e := he a k x y (by omega)
    have v := step (a+x) k y (by omega) (by omega) (by omega) (by omega)
    have w := step (a+y) k x (by omega) (by omega) (by omega) (by omega)
    rwa [z a k x y (by omega),pair_sym (g := fun i j => q k i j y)
      (fun i j h => (v i j h).2.1),pair_sym (g := fun i j => q k x i j)
      (fun i j h => (w i j h).2.2),zero_add,add_zero,add_zero] at e
  · have := hb x a b y ne
    omega
  · intro a k hk hl
    have e := he a x k y (by omega)
    have v := step (a+x) k y (by omega) (by omega) (by omega) (by omega)
    have w := step (a+y) x k (by omega) (by omega) (by omega) (by omega)
    rwa [z a x k y (by omega),pair_sym (g := fun i j => q i j k y)
      (fun i j h => (v i j h).1),pair_sym (g := fun i j => q x k i j)
      (fun i j h => (w i j h).2.2),zero_add,zero_add,add_zero] at e
  · have := hb x y a b ne
    omega
  · intro a k hk hl
    have e := he a x y k (by omega)
    have v := step (a+x) y k (by omega) (by omega) (by omega) (by omega)
    have w := step (a+y) x k (by omega) (by omega) (by omega) (by omega)
    rwa [z a x y k (by omega),pair_sym (g := fun i j => q i j y k)
      (fun i j h => (v i j h).1),pair_sym (g := fun i j => q x i j k)
      (fun i j h => (w i j h).2.1),zero_add,zero_add,zero_add] at e

theorem box_rim (he : Equation n q) (hb : Box n m q) (hz : ∀ i j k, q i j k 0 = 0)
    (hm : 3 ≤ m) (x y : ℕ) (wt : S+x+y=n) (lo : 4*m ≤ 3*S)
    (hx : 2*m ≤ S+x+1) (hy : 2*m ≤ S+y+1) : Rim q S x y := by
  induction e : n-S using Nat.strong_induction_on generalizing S x y with
  | h l ih =>
    by_cases h : S+3 ≤ 2*m
    · apply rim_step he hb _ h lo x y wt hx hy
      intro T i j gt w a b
      exact ih (n-T) (by omega) i j w (by omega) a b rfl
    have z := top_two he hb hz hm
    intro i j wij
    exact ⟨z.left _ _ _ _ (by omega),z.mid _ _ _ _ (by omega),z.right _ _ _ _ (by omega)⟩

#print axioms TasakaFour.Column.Recovery.box_rim


end
end TasakaFour.Column.Recovery
