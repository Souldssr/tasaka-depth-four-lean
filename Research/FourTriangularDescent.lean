import FourLastTriangular

/-!
# Descending on the larger letter of a mixed sum

Two skew arrays P and G can be recovered from a coupled triangular
equation by sampling only entries whose third letter is at most one
step below the larger letter, or higher. The descent applies as
well to a single array with either sign of the coupling.
-/
namespace TasakaFour.Column.Recovery
noncomputable section
open Finset LinearMap
variable {n : ℕ} {p q : Rows n}
variable {s m : ℕ} {F G : Triple.Form}

def edgeRead (F : Triple.Form) : Prop := ∀ i j k, i < j → j ≤ k+1 → F i j k = 0

def linked (s : ℕ) (F G : Triple.Form) : Prop := ∀ a x y, a+x+y=s →
  (∑ i ∈ range a, bin a i * F i (a+x-i) y) =
    ∑ i ∈ range a, bin a i * G i (a+y-i) x

theorem linked.symm (e : linked s F G) : linked s G F :=
  fun a x y h => (e a y x (by omega)).symm

def capped (m : ℕ) (F : Triple.Form) : Prop :=
  ∀ i j k, m < i ∨ m < j → F i j k = 0

theorem linked.drop (e : linked s F G)
    (wt : ∀ i j k, F i j k ≠ 0 → i+j+k=s)
    (f : ∀ i j k, F i j k = -F j i k)
    (g : ∀ i j k, G i j k = -G j i k)
    (h : edgeRead G) (u : capped (m+1) F) (v : capped (m+1) G) : capped m F := by
  have z (i j : ℕ) : G i j m = 0 := by
    have less (a b : ℕ) (lt : a < b) : G a b m = 0 := by
      by_cases le : b ≤ m+1
      · exact h _ _ _ lt le
      exact v _ _ _ (by omega)
    rcases lt_trichotomy i j with lt|rfl|gt
    · exact less _ _ lt
    · exact neg_eq_self.mp (g i i m).symm
    rw [g,less j i gt,neg_zero]
  have peak (i k : ℕ) : F i (m+1) k = 0 := by
    by_contra ne
    have t := wt i _ k ne
    have q' := e (i+1) m k (by omega)
    have b : (∑ l ∈ range (i+1), bin (i+1) l * G l (i+1+k-l) m) = 0 :=
      sum_eq_zero fun l _ => by rw [z,mul_zero]
    have a : (∑ l ∈ range i, bin (i+1) l * F l (i+1+m-l) k) = 0 := by
      refine sum_eq_zero fun l hl => ?_
      have := mem_range.mp hl
      rw [u _ _ _ (by omega),mul_zero]
    rw [b,sum_range_succ,a,zero_add,show i+1+m-i=m+1 by omega] at q'
    exact mul_ne_zero (by have := bin_next_gt i; linarith) ne q'
  intro i j k hj
  by_cases hi : i=m+1
  · rw [hi,f,peak,neg_zero]
  by_cases h' : j=m+1
  · rw [h',peak]
  exact u _ _ _ (by omega)

theorem linked.zero (e : linked s F G)
    (wt : ∀ i j k, F i j k ≠ 0 → i+j+k=s)
    (wt' : ∀ i j k, G i j k ≠ 0 → i+j+k=s)
    (f : ∀ i j k, F i j k = -F j i k)
    (g : ∀ i j k, G i j k = -G j i k)
    (h : edgeRead F) (h' : edgeRead G) :
    (∀ i j k, F i j k = 0) ∧ (∀ i j k, G i j k = 0) := by
  have down (l : ℕ) : capped (s-l) F ∧ capped (s-l) G := by
    induction l with
    | zero =>
      constructor
      · intro i j k b
        by_contra ne
        have := wt _ _ _ ne
        omega
      · intro i j k b
        by_contra ne
        have := wt' _ _ _ ne
        omega
    | succ l ih =>
      by_cases lt : l < s
      · rw [show s-l=s-(l+1)+1 by omega] at ih
        exact ⟨e.drop wt f g h' ih.1 ih.2,e.symm.drop wt' g f h ih.2 ih.1⟩
      rwa [show s-(l+1)=s-l by omega]
  obtain ⟨a,b⟩ := down s
  constructor
  · intro i j k
    by_cases v : i=j
    · subst j; exact neg_eq_self.mp (f i i k).symm
    exact a _ _ _ (by omega)
  · intro i j k
    by_cases v : i=j
    · subst j; exact neg_eq_self.mp (g i i k).symm
    exact b _ _ _ (by omega)

theorem triangular.zero (e : triangular s F)
    (wt : ∀ i j k, F i j k ≠ 0 → i+j+k=s)
    (f : ∀ i j k, F i j k = -F j i k)
    (h : edgeRead F) : ∀ i j k, F i j k = 0 := by
  have l : linked s F F := by
    intro a x y t
    have r := e a x y t
    simp only [mul_sub,sum_sub_distrib] at r
    exact sub_eq_zero.mp r
  exact (l.zero wt wt f f h h).1

#print axioms TasakaFour.Column.Recovery.linked.zero
#print axioms TasakaFour.Column.Recovery.triangular.zero

end
end TasakaFour.Column.Recovery
