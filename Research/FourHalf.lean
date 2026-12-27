import FourTripleZero
import FourFace
import FourEdgeStep

/-!
# An all-weight bound for the largest adjacent difference

If every adjacent swap whose two indices add up to at least half
the weight fixes a right null vector, it is zero.
-/
namespace TasakaFour.Column
noncomputable section
open Finset
variable {m S n p : ℕ} {q : Tensor}

theorem top_eqn (he : Equation n q) (hb : Box n m q) (hm : m ≤ n) :
    Triple.Eqn (n-m) (q m) := by
  intro a c d ht
  change lower q m a c d = 0
  rw [at_level he m a c d (by omega)]
  apply sum_eq_zero
  intro i hi
  have := mem_range.mp hi
  have l : q i (a+m-i) c d = 0 := by
    by_contra ne
    have := hb _ _ _ _ ne
    omega
  have r : q (a+m-i) i c d = 0 := by
    by_contra ne
    have := hb _ _ _ _ ne
    omega
  rw [l,r,sub_zero,mul_zero]

theorem top_zero (he : Equation n q) (hb : Box n m q) (h : Above q S)
    (hs : 2*S < n) : ∀ a b c, q m a b c = 0 := by
  have supp (a b c : ℕ) (hne : q m a b c ≠ 0) :
      a+b+c=n-m ∧ a≤m ∧ b≤m ∧ c≤m ∧ (a≤S-m ∨ b≤S-m ∨ c≤S-m) := by
    obtain ⟨ht,_,h₁,h₂,h₃,hu⟩ := limits he h hb m a b c hne
    have := hu (min a (min b c)) (by omega) (by omega) (by omega) (by omega)
    omega
  by_cases hm : m ≤ S
  · have sep : Triple.Separated (n-m) m (S-m) (q m) := by
      refine ⟨by omega,supp,?_,?_⟩
      · intro a b c ha hb
        by_cases hx : S < a+b
        · exact h.mid m a b c hx
        have z (x y : ℕ) (ht : S-m < x ∧ S-m < y ∧ x+y ≤ S) : q m x y c = 0 := by
          by_contra ne
          have := supp x y c ne
          omega
        rw [z a b (by omega),z b a (by omega)]
      · intro a b c hb hc
        by_cases hx : S < b+c
        · exact h.right m a b c hx
        have z (x y : ℕ) (ht : S-m < x ∧ S-m < y ∧ x+y ≤ S) : q m a x y = 0 := by
          by_contra ne
          have := supp a x y ne
          omega
        rw [z b c (by omega),z c b (by omega)]
    exact Triple.separated_zero (top_eqn he hb (by omega)) sep
  intro a b c
  by_contra ne
  have := (limits he h hb m a b c ne).2.2.2.2.2 0 (by omega) (by omega) (by omega) (by omega)
  omega

theorem Above.faces (h : Above q S) (hs : 2*S < n) (m : ℕ) : FaceSym n m q :=
  ⟨fun b c d _ => h.left b m c d (by omega),fun b c d _ => h.right b m c d (by omega),
   fun a b d _ => h.mid a b m d (by omega),fun a b c _ => h.right a b c m (by omega),
   fun a b c _ => h.left a b c m (by omega)⟩

theorem half_zero (he : Equation n q) (hb : Box n m q) (h : Above q S) (hs : 2*S < n) :
    ∀ a b c d, q a b c d = 0 := by
  have hz (a b c : ℕ) : q a b c 0 = 0 := by
    by_contra ne
    have e := move_to_end he 0 a b c (by have := hb a b c 0 ne; omega)
    exact ne (by simpa [jump] using e)
  induction m with
  | zero => exact box_zero he hb (by omega) hz
  | succ m ih =>
    by_cases hn : 3*(m+1) ≤ n
    · exact box_zero he hb hn hz
    have ha (a b c d : ℕ) (e : q a b c d ≠ 0) : a < m+1 := by
      have := hb a b c d e
      have z : a ≠ m+1 := by
        rintro rfl
        exact e (top_zero he hb h hs b c d)
      omega
    obtain ⟨u,g,l⟩ := recover_faces he hb (by omega) ha (h.faces hs _)
    apply ih
    intro a b c d ne
    have := hb a b c d ne
    have := ha a b c d ne
    have eb : b ≠ m+1 := by rintro rfl; exact ne (u a c d)
    have ec : c ≠ m+1 := by rintro rfl; exact ne (g a b d)
    have ed : d ≠ m+1 := by rintro rfl; exact ne (l a b c)
    omega

theorem thin_zero (he : Equation n q) (hb : Box n m q) (hn : n+p=3*m)
    (hz : ∀ a b c, q a b c 0 = 0) (hp : 3*p < m) (edge : SparseEdge q m) :
    ∀ a b c d, q a b c d = 0 :=
  half_zero he hb (edge_above he hb hn hz hp.le edge) (by omega)

#print axioms TasakaFour.Column.top_zero
#print axioms TasakaFour.Column.half_zero
#print axioms TasakaFour.Column.thin_zero
end
end TasakaFour.Column
