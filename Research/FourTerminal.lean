import FourTopThree

/-!
# A leading index in the complementary pair

For a skew pair of sum S with complementary entries u,m we get u
ordinary moments. If the first face vanishes, the order with m in
third position vanishes away from the endpoint by commutation.
One more moment can then be passed through the other three orders.
-/
namespace TasakaFour.Column
noncomputable section
variable {n m S u : ℕ} {q : Tensor}

private theorem support_band (f : Slice)
    (hs : 2*m ≤ S+2*u+2)
    (h : ∀ i j, f i j ≠ 0 → i ≤ m ∧ j ≤ m) : Band f S (S-m) u := by
  intro i j ht hl ne
  by_cases e : f i j = 0
  · have := h j i (fun r => ne (e.trans r.symm))
    omega
  · have := h i j e
    omega

theorem terminal_swap (he : Equation n q) (hb : Box n m q)
    (hf : ∀ a b c, q m a b c = 0)
    (hs : 2*m ≤ S+2*u+2) (hlo : m+u<S) (ht : S+u+m=n)
    (hu : 0<u) (hm : u<m) (h : Above q S) (i j : ℕ) (eq : i+j=S) :
    (q i j u m = q j i u m ∧ q u i j m = q u j i m ∧ q u m i j = q u m j i) ∧
    (q i j m u = q j i m u ∧ q m i j u = q m j i u ∧ q m u i j = q m u j i) := by
  have z (a b c d : ℕ) (ha : m<a) : q a b c d = 0 := by
    by_contra ne
    have := hb a b c d ne
    omega
  have l (a b c d : ℕ) (ha : S<a+b) :
      pair a (a+b) (fun x y => q x y c d) = 0 :=
    pair_sym (g := fun x y => q x y c d) (fun x y _ => h.left x y c d (by omega)) _
  have mid (a b c d : ℕ) (ha : S<a+c) :
      pair a (a+c) (fun x y => q b x y d) = 0 :=
    pair_sym (g := fun x y => q b x y d) (fun x y _ => h.mid b x y d (by omega)) _
  have r (a b c d : ℕ) (ha : S<a+d) :
      pair a (a+d) (fun x y => q b c x y) = 0 :=
    pair_sym (g := fun x y => q b c x y) (fun x y _ => h.right b c x y (by omega)) _
  have w (x y : ℕ) (ex : x+y=S) : q x y m u = q y x m u := by
    have b : Band (fun x y => q x y m u) S (S-m) 0 := by
      intro a c e lt ne
      change q a c m u ≠ q c a m u at ne
      by_cases high : S < a+m
      · apply False.elim
        apply ne
        rw [h.mid a c m u (by omega),h.left a m c u high,
          h.mid c a m u high,h.left c m a u (by omega),hf,hf]
      by_cases v : q a c m u = 0
      · have := hb c a m u (fun t => ne (v.trans t.symm))
        omega
      · have := hb a c m u v
        omega
    refine b.initial ?_ x y ex
    intro k hk
    have e := he S 0 m u (by omega)
    rw [z S 0 m u (by omega),mid S 0 m u (by omega),r S 0 m u (by omega),
      zero_add,add_zero,add_zero,Nat.add_zero] at e
    rwa [show k=0 by omega,Nat.sub_zero]
  have v (x y : ℕ) (ex : x+y=S) : q u m x y = q u m y x := by
    refine (support_band (fun a b => q u m a b) hs ?_).initial ?_ x y ex
    · intro a b ne
      have := hb u m a b ne
      omega
    intro k hk
    have e := he (S-k) u m k (by omega)
    have e' : pair (S-k) (S-k+u) (fun a b => q a b m k) = 0 := by
      by_cases eu : k = u
      · subst k
        rw [show S-u+u=S by omega]
        exact pair_sym (g := fun a b => q a b m u) w _
      exact l _ _ _ _ (by omega)
    rwa [z (S-k) u m k (by omega),e',mid (S-k) u m k (by omega),
      zero_add,zero_add,zero_add,show S-k+k=S by omega] at e
  have b (x y : ℕ) (ex : x+y=S) : q u x y m = q u y x m := by
    have p : Band (fun x y => q u x y m) S (S-m) 0 := by
      intro a c e lt ne
      change q u a c m ≠ q u c a m at ne
      by_cases high : S < a+m
      · apply False.elim
        apply ne
        rw [h.right u a c m (by omega),h.mid u a m c high,
          h.right u c a m high,h.mid u c m a (by omega),v a c e]
      by_cases y : q u a c m = 0
      · have := hb u c a m (fun t => ne (y.trans t.symm))
        omega
      · have := hb u a c m y
        omega
    refine p.initial ?_ x y ex
    intro k hk
    have e := he S u 0 m (by omega)
    rw [z S u 0 m (by omega),l S u 0 m (by omega),r S u 0 m (by omega),
      zero_add,zero_add,add_zero,Nat.add_zero] at e
    rwa [show k=0 by omega,Nat.sub_zero]
  refine ⟨⟨?_,b i j eq,v i j eq⟩,w i j eq,(hf _ _ _).trans (hf _ _ _).symm,
    (hf _ _ _).trans (hf _ _ _).symm⟩
  refine (support_band (fun a b => q a b u m) hs ?_).initial ?_ i j eq
  · intro a c ne
    have := hb a c u m ne
    omega
  intro k hk
  have e := he (S-k) k u m (by omega)
  have e' : pair (S-k) (S-k+u) (fun a c => q k a c m) = 0 := by
    by_cases eu : k = u
    · subst k
      rw [show S-u+u=S by omega]
      exact pair_sym (g := fun a c => q u a c m) b _
    exact mid _ _ _ _ (by omega)
  rwa [z (S-k) k u m (by omega),e',r (S-k) k u m (by omega),
    zero_add,add_zero,add_zero,show S-k+k=S by omega] at e

#print axioms TasakaFour.Column.terminal_swap
end
end TasakaFour.Column
