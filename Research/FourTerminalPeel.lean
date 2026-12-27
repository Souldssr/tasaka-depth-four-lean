import FourTerminal
import FourTwoBelow

/-! # Peeling diagonals with the extra terminal moment -/
namespace TasakaFour.Column
noncomputable section
variable {n m S : ℕ} {q : Tensor}

theorem initial_rows {u : ℕ} (he : Equation n q) (hb : Box n m q)
    (hs : m+u < S) (hm : 2*m ≤ S+2*u+2) (ha : Above q S)
    (i j r t : ℕ) (hij : i+j=S) (ht : S+r+t=n) (hr : u < r) (hu : u < t) :
    q i j r t = q j i r t ∧ q r i j t = q r j i t ∧ q r t i j = q r t j i := by
  have det (f : Slice) (h : ∀ x y, f x y ≠ 0 → x ≤ m ∧ y ≤ m)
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

theorem terminal_peel {u : ℕ} (he : Equation n q) (hb : Box n m q)
    (hf : ∀ a b c, q m a b c = 0)
    (hs : 2*m ≤ S+2*u+2) (hlo : m+u<S) (ht : S+u+m=n)
    (hu : 0<u) (hm : u<m) (h : Above q S) : Above q (S-1) := by
  have same (i j r t : ℕ) (hij : S-1 < i+j) :
      q i j r t = q j i r t ∧ q r i j t = q r j i t ∧ q r t i j = q r t j i := by
    by_cases e : S < i+j
    · exact ⟨h.left _ _ _ _ e,h.mid _ _ _ _ e,h.right _ _ _ _ e⟩
    have eq : i+j=S := by omega
    by_cases ok : i+j+r+t=n ∧ r≤m ∧ t≤m
    · have a := terminal_swap he hb hf hs hlo ht hu hm h i j eq
      by_cases et : t=m
      · rw [et,show r=u by omega]
        exact a.1
      by_cases er : r=m
      · rw [er,show t=u by omega]
        exact a.2
      exact initial_rows he hb hlo hs h i j r t eq (by omega) (by omega) (by omega)
    · have z (a b c d) (h : a+b+c+d ≠ n ∨ m<a ∨ m<b ∨ m<c ∨ m<d) : q a b c d = 0 := by
        by_contra ne
        have := hb a b c d ne
        omega
      rw [z i j r t (by omega),z j i r t (by omega),z r i j t (by omega),
        z r j i t (by omega),z r t i j (by omega),z r t j i (by omega)]
      exact ⟨rfl,rfl,rfl⟩
  exact ⟨fun i j r t h => (same i j r t h).1,fun r i j t h => (same i j r t h).2.1,
    fun r t i j h => (same i j r t h).2.2⟩

theorem three_below_last {w : Rows n} (hz : Vanishes (Z n) w)
    (hw : ∀ v, w v ≠ 0 → v.a < m ∧ v.b ≤ m ∧ v.c ≤ m ∧ v.d ≤ m)
    (hm : 10 ≤ m) (hn : 3*m ≤ n+3) : w = 0 := by
  have hw' : ∀ v, w v ≠ 0 → v.a ≤ m ∧ v.b ≤ m ∧ v.c ≤ m ∧ v.d ≤ m := by
    intro v ne
    have := hw v ne
    omega
  by_cases h' : 3*m ≤ n+2
  · exact two_below hz hw' hm h'
  have he := equation_of_column hz
  have hb := boxed hw'
  have hf (a b c : ℕ) : values w m a b c = 0 := by
    unfold values
    split
    next h => exact not_not.mp fun ne => lt_irrefl m (hw ⟨m,a,b,c,h⟩ ne).1
    next => rfl
  have h := top_three he hb (end_zero hz) hm (by omega)
  have h₁ := terminal_peel (u := 1) he hb hf (by omega) (by omega) (by omega)
    (by decide) (by omega) h
  have h₂ := terminal_peel (u := 2) he hb hf (by omega) (by omega) (by omega)
    (by decide) (by omega) h₁
  have s : SparseEdge (values w) m := by
    have e (i j r t : ℕ) (hi : i<j) (hj : j+max 1 (min r t) ≤ m) :
        values w i j r t = values w j i r t ∧ values w r i j t = values w r j i t ∧
          values w r t i j = values w r t j i := by
      by_cases ht : 2*m-4-1-1 < i+j
      · exact ⟨h₂.left _ _ _ _ ht,h₂.mid _ _ _ _ ht,h₂.right _ _ _ _ ht⟩
      have z (a b c d) (h : a+b+c+d ≠ n ∨ m<a ∨ m<b ∨ m<c ∨ m<d) : values w a b c d = 0 := by
        by_contra ne
        have := hb a b c d ne
        omega
      rw [z i j r t (by omega),z j i r t (by omega),z r i j t (by omega),
        z r j i t (by omega),z r t i j (by omega),z r t j i (by omega)]
      exact ⟨rfl,rfl,rfl⟩
    exact ⟨fun c d _ _ i j hi hj => (e i j c d hi hj).1,
      fun a d _ i j hi hj => (e i j a d hi hj).2.1,
      fun a b i j hi hj => (e i j a b hi hj).2.2⟩
  have v := thin_zero (p := 3) he hb (by omega) (end_zero hz) (by omega) s
  funext u
  exact (values_at w u).symm.trans (v _ _ _ _)

#print axioms TasakaFour.Column.terminal_peel
#print axioms TasakaFour.Column.three_below_last
end
end TasakaFour.Column
