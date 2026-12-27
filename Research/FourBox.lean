import FourPeel

/-! # An all-weight obstruction to a right null vector with bounded indices -/
namespace TasakaFour.Column
noncomputable section
open Finset
variable {m n : ℕ} {q : Tensor}

/-- A slice supported at the two ends of its diagonal needs only one moment. -/
private theorem end_swap (g : Slice) (m : ℕ)
    (h : ∀ i j, 0 < i → 0 < j → g i j=0) (e : pair m m g=0) :
    g 0 m = g m 0 := by
  refine diagonal g m ?_ 0 m (by omega)
  intro k hk
  have hc : ((range (m+1)).filter (fun i => i < m-i ∧ g i (m-i) ≠ g (m-i) i)).card ≤ 1 := by
    refine le_trans (card_le_card (t := {0}) ?_) (by simp)
    intro i hi
    obtain ⟨_,hl,hn⟩ := mem_filter.mp hi
    rw [mem_singleton]
    by_contra he
    exact hn ((h i (m-i) (by omega) (by omega)).trans (h _ _ (by omega) (by omega)).symm)
  have : k=0 := by omega
  simpa [this] using e

theorem box_zero (he : Equation n q) (hb : Box n m q) (hn : 3*m ≤ n)
    (hz : ∀ a b c, q a b c 0 = 0) :
    ∀ a b c d, q a b c d = 0 := by
  have h := down_to_max he hb hn
  have shape (a b c d) (e : q a b c d ≠ 0) :
      n=3*m ∧ ((a=0 ∧ b=m ∧ c=m ∧ d=m) ∨ (a=m ∧ b=0 ∧ c=m ∧ d=m) ∨
                (a=m ∧ b=m ∧ c=0 ∧ d=m) ∨ (a=m ∧ b=m ∧ c=m ∧ d=0)) := by
    obtain ⟨ht,ha,hb',hc,hd,hu⟩ := limits he h hb a b c d e
    let i := min (min a b) (min c d)
    have hi := hu i (by unfold i; omega) (by unfold i; omega) (by unfold i; omega)
      (by unfold i; omega)
    unfold i at hi
    omega
  have pos (a b c d) (ha : 0 < a) (hb' : 0 < b) (hc : 0 < c) (hd : 0 < d) :
      q a b c d = 0 := by
    by_contra e
    have := shape a b c d e
    omega
  intro a b c d
  by_contra e
  obtain ⟨ht,hs⟩ := shape a b c d e
  have hm : 0 < m := by
    by_contra! hm
    have ed : d=0 := by omega
    exact e (ed ▸ hz a b c)
  have l (d : ℕ) : pair m (m+m) (fun i j => q i j m d) = 0 :=
    pair_sym (g := fun i j => q i j m d) (fun i j _ => h.left i j m d (by omega)) _
  have l' (c : ℕ) : pair m (m+m) (fun i j => q i j c m) = 0 :=
    pair_sym (g := fun i j => q i j c m) (fun i j _ => h.left i j c m (by omega)) _
  have md (b d : ℕ) : pair m (m+m) (fun i j => q b i j d) = 0 :=
    pair_sym (g := fun i j => q b i j d) (fun i j _ => h.mid b i j d (by omega)) _
  have r (b c : ℕ) : pair m (m+m) (fun i j => q b c i j) = 0 :=
    pair_sym (g := fun i j => q b c i j) (fun i j _ => h.right b c i j (by omega)) _
  have h₃ : q m m 0 m = 0 := by
    have u := he m m m 0 (by omega)
    rw [hz,l,md,Nat.add_zero,zero_add,zero_add,zero_add] at u
    exact (end_swap (fun i j => q m m i j) m (fun i j => pos m m i j hm hm) u).trans (hz m m m)
  have h₂ : q m 0 m m = 0 := by
    have u := he m m 0 m (by omega)
    rw [h₃,l',r,Nat.add_zero,zero_add,zero_add,add_zero] at u
    exact (end_swap (fun i j => q m i j m) m (fun i j hi hj => pos m i j m hm hi hj hm) u).trans h₃
  have h₁ : q 0 m m m = 0 := by
    have u := he m 0 m m (by omega)
    rw [h₂,md,r,Nat.add_zero,zero_add,add_zero,add_zero] at u
    exact (end_swap (fun i j => q i j m m) m (fun i j hi hj => pos i j m m hi hj hm hm) u).trans h₂
  apply e
  rcases hs with ⟨rfl,eh,ej,ek⟩|⟨eh,rfl,ej,ek⟩|⟨eh,ej,rfl,ek⟩|⟨eh,ej,ek,rfl⟩
  · rw [eh,ej,ek]; exact h₁
  · rw [eh,ej,ek]; exact h₂
  · rw [eh,ej,ek]; exact h₃
  · exact hz _ _ _

theorem end_zero {w : Rows n} (hz : Vanishes (Z n) w) (a b c : ℕ) :
    values w a b c 0 = 0 := by
  unfold values
  split
  next h =>
    let u : Quad n := ⟨0,a,b,c,by omega⟩
    have e := hz u
    simp only [Z_first u _ (show u.a=0 from rfl),ite_mul,one_mul,zero_mul,
      sum_ite_eq,mem_univ,ite_true] at e
    exact e
  next => rfl

theorem bounded_zero {w : Rows n} (hz : Vanishes (Z n) w)
    (hw : ∀ v, w v ≠ 0 → v.a ≤ m ∧ v.b ≤ m ∧ v.c ≤ m ∧ v.d ≤ m)
    (hn : 3*m ≤ n) : w = 0 := by
  have hb : Box n m (values w) := by
    intro a b c d h
    unfold values at h
    split at h
    next ht => exact ⟨ht,hw ⟨a,b,c,d,ht⟩ h⟩
    next => exact (h rfl).elim
  funext v
  exact (values_at w v).symm.trans (box_zero (equation_of_column hz) hb hn (end_zero hz) _ _ _ _)

#print axioms TasakaFour.Column.bounded_zero
end
end TasakaFour.Column
