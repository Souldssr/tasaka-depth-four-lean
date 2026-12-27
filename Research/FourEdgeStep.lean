import FourThin

/-! # The final zero coordinate supplies an extra moment at every weight -/
namespace TasakaFour.Column
noncomputable section
open Finset
variable {n m p S : ℕ} {q : Tensor}

theorem last_moment (he : Equation n q) (hz : ∀ a b c, q a b c 0 = 0)
    (b c s : ℕ) (ht : b+c+s=n) : pair s s (fun i j => q b c i j) = 0 := by
  have h := he s b c 0 (by omega)
  simpa only [Nat.add_zero,pair,hz,mul_zero,sum_const_zero,add_zero,zero_add] using h

/-- Differences of two first-pair slices that agree off the two ends
also agree when the third coordinate is zero. -/
theorem fill_zero (he : Equation n q) (hz : ∀ a b c, q a b c 0 = 0)
    (a b s : ℕ) (ht : a+b+s=n)
    (hm : ∀ c d, 0 < c → 0 < d → c+d=s → q a b c d = q b a c d) :
    q a b 0 s = q b a 0 s := by
  let f : Slice := fun i j => q a b i j - q b a i j
  have eq : pair s s f = 0 := by
    have e := last_moment he hz a b s ht
    have e' := last_moment he hz b a s (by omega)
    unfold pair at *
    simp only [f,mul_sub,sum_sub_distrib,e,e',sub_self]
  have endpts : f 0 s = f s 0 := by
    refine diagonal f s ?_ 0 s (by omega)
    intro k hk
    have hc : ((range (s+1)).filter (fun i => i < s-i ∧ f i (s-i) ≠ f (s-i) i)).card ≤ 1 := by
      refine le_trans (card_le_card (t := {0}) ?_) (by simp)
      intro i hi
      obtain ⟨_,hl,hn⟩ := mem_filter.mp hi
      rw [mem_singleton]
      by_contra ne
      apply hn
      unfold f
      rw [hm i _ (by omega) (by omega) (by omega),hm (s-i) i (by omega) (by omega)
        (by omega),sub_self,sub_self]
    simpa only [show k=0 by omega,Nat.sub_zero] using eq
  simpa only [f,hz,sub_self,sub_eq_zero] using endpts

theorem thin_step (he : Equation n q) (hb : Box n m q) (hn : n+p=3*m)
    (hz : ∀ a b c, q a b c 0 = 0) (hp : 3*p ≤ m) (edge : SparseEdge q m)
    (hs : m+p < S) (h : Above q S) : Above q (S-1) := by
  have z (a b c d) (h' : m < a) : q a b c d = 0 := by
    by_contra e
    exact h'.not_ge (hb a b c d e).2.1
  have off (a b c d) (h' : a+b+c+d ≠ n) : q a b c d = 0 := by
    by_contra e
    exact h' (hb a b c d e).1
  have M (a b c d) (ht : S < a+c) :
      pair a (a+c) (fun i j => q b i j d) = 0 :=
    pair_sym (g := fun i j => q b i j d) (fun i j _ => h.mid b i j d (by omega)) _
  have R (a b c d) (ht : S < a+d) :
      pair a (a+d) (fun i j => q b c i j) = 0 :=
    pair_sym (g := fun i j => q b c i j) (fun i j _ => h.right b c i j (by omega)) _
  have lpos (a b c d : ℕ) (hsum : S ≤ a+b) (hc : 0<c) (hd : 0<d) :
      q a b c d = q b a c d := by
    by_cases e : S < a+b
    · exact h.left a b c d e
    by_cases et : a+b+c+d=n
    · refine thin_diagonal (r := c) (t := d) (f := fun i j => q i j c d) hs (by omega) hp (edge.left c d hc hd)
        ?_ ?_ a b (by omega)
      · intro i j hij hi hne
        change q i j c d ≠ q j i c d at hne
        by_cases hq : q i j c d = 0
        · have hg := limits he h hb j i c d (fun ne => hne (hq.trans ne.symm))
          obtain ⟨_,h₁,h₂,h₃,h₄,hu⟩ := hg
          refine ⟨by omega,by omega,by omega,?_⟩
          intro hr ht
          have := hu i hi.le le_rfl hr ht
          omega
        · obtain ⟨_,h₁,h₂,h₃,h₄,hu⟩ := limits he h hb i j c d hq
          refine ⟨by omega,by omega,by omega,?_⟩
          intro hr ht
          have := hu i le_rfl hi.le hr ht
          omega
      · intro k hk hk'
        have eq := he (S-k) k c d (by omega)
        rw [z _ _ _ _ (by omega), M _ _ _ _ (by omega), R _ _ _ _ (by omega),
          show S-k+k=S by omega] at eq
        simpa only [zero_add,add_zero] using eq
    · rw [off _ _ _ _ et, off _ _ _ _ (by omega)]
  have left (a b c d : ℕ) (hsum : S ≤ a+b) : q a b c d = q b a c d := by
    by_cases h₀ : d=0
    · rw [h₀,hz,hz]
    by_cases hc : c=0
    · subst c
      by_cases et : a+b+d=n
      · exact fill_zero he hz a b d et (fun x y hx hy _ => lpos _ _ _ _ hsum hx hy)
      · rw [off _ _ _ _ (by omega),off _ _ _ _ (by omega)]
    exact lpos _ _ _ _ hsum (by omega) (by omega)
  have L' (a b c d : ℕ) (ht : S ≤ a+b) :
      pair a (a+b) (fun i j => q i j c d) = 0 :=
    pair_sym (g := fun i j => q i j c d) (fun i j _ => left i j c d (by omega)) _
  have mid (a b c d : ℕ) (hsum : S ≤ b+c) : q a b c d = q a c b d := by
    by_cases e : S < b+c
    · exact h.mid a b c d e
    by_cases hd : d=0
    · rw [hd,hz,hz]
    have hd : 0 < d := by omega
    by_cases et : a+b+c+d=n
    · refine thin_diagonal (r := a) (t := d) (f := fun i j => q a i j d) hs (by omega) hp (edge.mid a d hd)
        ?_ ?_ b c (by omega)
      · intro i j hij hi hne
        change q a i j d ≠ q a j i d at hne
        by_cases hq : q a i j d = 0
        · have hg := limits he h hb a j i d (fun ne => hne (hq.trans ne.symm))
          obtain ⟨_,h₁,h₂,h₃,h₄,hu⟩ := hg
          refine ⟨by omega,by omega,by omega,?_⟩
          intro hr ht
          have := hu i hr hi.le le_rfl ht
          omega
        · obtain ⟨_,h₁,h₂,h₃,h₄,hu⟩ := limits he h hb a i j d hq
          refine ⟨by omega,by omega,by omega,?_⟩
          intro hr ht
          have := hu i hr le_rfl hi.le ht
          omega
      · intro k hk hk'
        have eq := he (S-k) a k d (by omega)
        rw [z _ _ _ _ (by omega), L' _ _ _ _ (by omega), R _ _ _ _ (by omega),
          show S-k+k=S by omega] at eq
        simpa only [zero_add,add_zero] using eq
    · rw [off _ _ _ _ et, off _ _ _ _ (by omega)]
  have M' (a b c d : ℕ) (ht : S ≤ a+c) :
      pair a (a+c) (fun i j => q b i j d) = 0 :=
    pair_sym (g := fun i j => q b i j d) (fun i j _ => mid b i j d (by omega)) _
  have right (a b c d : ℕ) (hsum : S ≤ c+d) : q a b c d = q a b d c := by
    by_cases e : S < c+d
    · exact h.right a b c d e
    by_cases et : a+b+c+d=n
    · refine thin_diagonal (r := a) (t := b) (f := fun i j => q a b i j) hs (by omega) hp (edge.right a b)
        ?_ ?_ c d (by omega)
      · intro i j hij hi hne
        change q a b i j ≠ q a b j i at hne
        by_cases hq : q a b i j = 0
        · have hg := limits he h hb a b j i (fun ne => hne (hq.trans ne.symm))
          obtain ⟨_,h₁,h₂,h₃,h₄,hu⟩ := hg
          refine ⟨by omega,by omega,by omega,?_⟩
          intro hr ht
          have := hu i hr ht hi.le le_rfl
          omega
        · obtain ⟨_,h₁,h₂,h₃,h₄,hu⟩ := limits he h hb a b i j hq
          refine ⟨by omega,by omega,by omega,?_⟩
          intro hr ht
          have := hu i hr ht le_rfl hi.le
          omega
      · intro k hk hk'
        have eq := he (S-k) a b k (by omega)
        rw [z _ _ _ _ (by omega), L' _ _ _ _ (by omega), M' _ _ _ _ (by omega),
          show S-k+k=S by omega] at eq
        simpa only [zero_add,add_zero] using eq
    · rw [off _ _ _ _ et, off _ _ _ _ (by omega)]

  exact ⟨fun a b c d _ => left a b c d (by omega),fun a b c d _ => mid a b c d (by omega),
    fun a b c d _ => right a b c d (by omega)⟩

theorem edge_above (he : Equation n q) (hb : Box n m q) (hn : n+p=3*m)
    (hz : ∀ a b c, q a b c 0 = 0) (hp : 3*p ≤ m) (edge : SparseEdge q m) :
    Above q (m+p) := by
  have step (k : ℕ) (hk : m+p+k ≤ n) : Above q (n-k) := by
    induction k with
    | zero => exact above_total hb
    | succ k ih =>
      rw [show n-(k+1)=n-k-1 by omega]
      exact thin_step he hb hn hz hp edge (by omega) (ih (by omega))
  simpa only [show n-(n-(m+p))=m+p by omega] using step (n-(m+p)) (by omega)

#print axioms TasakaFour.Column.edge_above
end
end TasakaFour.Column
