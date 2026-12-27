import FourPascal
import FourBox

/-! # Bounding the weight when only the final three indices are bounded -/
namespace TasakaFour.Column
noncomputable section
open Finset BrownThree
variable {q : Tensor} {n m : ℕ}

def Tail (m : ℕ) (q : Tensor) : Prop :=
  ∀ a b c d, q a b c d ≠ 0 → b ≤ m ∧ c ≤ m ∧ d ≤ m

private theorem large_pair {g : Slice} {S : ℕ}
    (h : ∀ i j, g i j ≠ 0 → i ≤ m ∧ j ≤ m) (hs : 2*m ≤ S) (a : ℕ) :
    pair a S g = 0 := by
  apply pair_sym
  intro i j e
  by_cases hi : i = j
  · rw [hi]
  by_contra ne
  by_cases h₀ : g i j = 0
  · have := h j i (fun hn => ne (h₀.trans hn.symm))
    omega
  · have := h i j h₀
    omega

/-- With an input in position two at or above the tail bound, the
first difference becomes a single Pascal sum. -/
private theorem first_pair (h : Tail m q) (a k S c d : ℕ) (hs : m ≤ k) (et : a+k=S) :
    q a k c d + pair a S (fun i j => q i j c d) =
      Pascal.series 2 m (fun j => q (S-j) j c d) (2*a+2) := by
  let f (i : ℕ) := beta a i (S-i) * q i (S-i) c d
  have rev : ∑ i ∈ range (S+1), f (S-i) = ∑ i ∈ range (S+1), f i := by
    simpa using sum_range_reflect f (S+1)
  change _ + (∑ i ∈ range (S+1), f i) = _
  rw [← rev]
  calc
    _ = q a k c d + ∑ j ∈ range (m+1), f (S-j) := by
      congr 1
      symm
      apply sum_subset (range_mono (by omega))
      intro j hj hn
      have := mem_range.mp hj
      have := mt mem_range.mpr hn
      have hz : q (S-j) (S-(S-j)) c d = 0 := by
        by_contra ne
        have := (h _ _ _ _ ne).1
        omega
      unfold f
      rw [hz,mul_zero]
    _ = _ := by
      unfold Pascal.series
      have direct : q a k c d =
          ∑ j ∈ range (m+1), (if k=j then (1:ℚ) else 0) * q (S-j) j c d := by
        simp only [ite_mul,one_mul,zero_mul,sum_ite_eq,mem_range]
        split
        · rw [show S-k=a by omega]
        · by_contra ne
          have := (h _ _ _ _ ne).1
          omega
      rw [direct,← sum_add_distrib]
      apply sum_congr rfl
      intro j hj
      have := mem_range.mp hj
      have hc : ((2*(a+1)).choose (2*(S-j+1)) : ℚ) = if k=j then 1 else 0 := by
        split
        next hjk => simp [show S-j = a by omega]
        next hjk => rw [Nat.choose_eq_zero_of_lt (by omega),Nat.cast_zero]
      unfold f BrownThree.beta
      rw [show S-(S-j) = j by omega,hc,
        show 2*(a+1)=2*a+2 by omega,show 2*(j+1)=2+2*j by omega]
      ring

theorem tail_slice (he : Equation n q) (h : Tail m q)
    (S c d : ℕ) (ht : S+c+d=n) (hc : c≤m) (hd : d≤m)
    (hn : 4*m+max c d ≤ n) : ∀ b ≤ m, q (S-b) b c d = 0 := by
  apply Pascal.independent (m := m) (b := 2) (low := 2*m+2) (by omega)
  let t (i : ℕ) := S-2*m+i
  refine ⟨fun i => 2*t i+2,?_,?_⟩
  · intro i hi
    dsimp only
    have hl : m ≤ t i := by unfold t; omega
    have hu : m+t i ≤ S := by unfold t; omega
    have hlc : 2*m ≤ t i+c := by unfold t; omega
    have hld : 2*m ≤ t i+d := by unfold t; omega
    refine ⟨by omega,Or.inl ?_⟩
    let k := S-t i
    have hk : m ≤ k := by unfold k; omega
    have ek : t i+k=S := by unfold k; omega
    have e := he (t i) k c d (by omega)
    have m₂ := large_pair (m := m) (g := fun x y => q k x y d)
      (fun x y hh => ⟨(h _ _ _ _ hh).1,(h _ _ _ _ hh).2.1⟩) hlc (t i)
    have m₃ := large_pair (m := m) (g := fun x y => q k c x y)
      (fun x y hh => (h _ _ _ _ hh).2) hld (t i)
    rw [m₂,m₃,ek,first_pair h _ k S c d hk ek,add_zero,add_zero] at e
    exact e
  · intro i _
    dsimp [t]
    omega

theorem tail_zero {w : Rows n} (hz : Vanishes (Z n) w)
    (hw : ∀ v, w v ≠ 0 → v.b ≤ m ∧ v.c ≤ m ∧ v.d ≤ m)
    (hn : 5*m ≤ n) : w = 0 := by
  have hb : Tail m (values w) := by
    intro a b c d h
    unfold values at h
    split at h
    next he => exact hw ⟨a,b,c,d,he⟩ h
    next => exact (h rfl).elim
  funext v
  change w v = 0
  by_contra hv
  obtain ⟨h₁,h₂,h₃⟩ := hw v hv
  have hh := tail_slice (equation_of_column hz) hb (v.a+v.b) v.c v.d v.total h₂ h₃
    (by omega) v.b h₁
  rw [Nat.add_sub_cancel,values_at] at hh
  exact hv hh

#print axioms TasakaFour.Column.tail_slice
#print axioms TasakaFour.Column.tail_zero
end
end TasakaFour.Column
