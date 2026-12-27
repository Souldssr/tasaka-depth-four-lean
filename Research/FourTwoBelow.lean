import FourGridApply
import FourHalf
import FourEdgeBox

/-! # Vanishing two units below the original 3m bound -/
namespace TasakaFour.Column
noncomputable section
variable {n m : ℕ} {q : Tensor}

theorem sparse_two (he : Equation n q) (hb : Box n m q) (hz : ∀ a b c, q a b c 0 = 0)
    (hm : 10 ≤ m) (hn : n+2=3*m) : SparseEdge q m := by
  have eq (i j r t : ℕ) (hi : i<j) (hj : j+max 1 (min r t) ≤ m) :
      q i j r t = q j i r t ∧ q r i j t = q r j i t ∧ q r t i j = q r t j i := by
    by_cases ok : i+j+r+t=n ∧ r≤m ∧ t≤m
    · obtain ⟨⟨a,b⟩,⟨c,d⟩,e,f⟩ :=
        Grid.third_diagonal (t := m) he hb hz hm (by omega) (by omega) i j (by omega)
      have cases : (r=1 ∧ t=m) ∨ (r=m ∧ t=1) := by omega
      rcases cases with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
      · exact ⟨a,b,d⟩
      · exact ⟨c,e,f⟩
    · have z (a b c d) (h : a+b+c+d ≠ n ∨ m<a ∨ m<b ∨ m<c ∨ m<d) : q a b c d = 0 := by
        by_contra ne
        have := hb a b c d ne
        omega
      rw [z i j r t (by omega),z j i r t (by omega),z r i j t (by omega),
        z r j i t (by omega),z r t i j (by omega),z r t j i (by omega)]
      exact ⟨rfl,rfl,rfl⟩
  exact ⟨fun c d _ _ i j hi hj => (eq i j c d hi hj).1,
    fun a d _ i j hi hj => (eq i j a d hi hj).2.1,
    fun a b i j hi hj => (eq i j a b hi hj).2.2⟩

theorem two_below {w : Rows n} (hz : Vanishes (Z n) w)
    (hw : ∀ v, w v ≠ 0 → v.a ≤ m ∧ v.b ≤ m ∧ v.c ≤ m ∧ v.d ≤ m)
    (hm : 10 ≤ m) (hn : 3*m ≤ n+2) : w = 0 := by
  by_cases h : 3*m ≤ n+1
  · exact one_below hz hw (by omega) h
  have hb := boxed hw
  have e := equation_of_column hz
  have s := sparse_two e hb (end_zero hz) hm (by omega)
  have v := thin_zero (p := 2) e hb (by omega) (end_zero hz) (by omega) s
  funext u
  exact (values_at w u).symm.trans (v _ _ _ _)

#print axioms TasakaFour.Column.two_below
end
end TasakaFour.Column
