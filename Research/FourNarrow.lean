import FourCompatible
import FourBand

/-! # Recovering the first slice when the cutoff is close to half

Write g = 2S-n and u = S-m.  A triple on the leading slice has
total t = m+2u-g.  Every nonzero commutator in that slice uses a
letter at most u, and all its letters are at least u-g-1.
-/
namespace TasakaFour.Column.Triple
noncomputable section
open Finset
variable {m u g t : ℕ} {F : Form}

structure Narrow (t m u g : ℕ) (F : Form) : Prop where
  total : t+g=m+2*u
  room : 4*g+5 ≤ u
  supp : ∀ a b c, F a b c ≠ 0 → a+b+c=t ∧ a ≤ m ∧ b ≤ m ∧ c ≤ m ∧
    (a ≤ u ∨ b ≤ u ∨ c ≤ u)
  compat : Compatible (m+u) F
  eqn : Eqn t F

def part (F : Form) (c : ℕ) : Slice := fun i j => cut F i j c

def Silent (F : Form) (c : ℕ) : Prop := ∀ i j, comm F i j c = 0

theorem jacobi (F : Form) (a b c : ℕ) :
    comm F a b c + comm F b c a + comm F c a b = 0 := by
  unfold comm cut
  ring

namespace Narrow

theorem bounds (p : Narrow t m u g F) (a b c : ℕ) (ne : comm F a b c ≠ 0) :
    a+b+c=t ∧ a ≤ m ∧ b ≤ m ∧ c ≤ m ∧
    (a ≤ u ∨ b ≤ u ∨ c ≤ u) ∧ u ≤ a+g+1 ∧ u ≤ b+g+1 ∧ u ≤ c+g := by
  have h := p.compat.limits a b c ne
  have ht := p.total
  by_cases i : F a b c = 0
  · by_cases j : F b a c = 0
    · by_cases k : F c a b = 0
      · by_cases l : F c b a = 0
        · exact (ne (by simp [comm,cut,i,j,k,l])).elim
        · have := p.supp _ _ _ l
          omega
      · have := p.supp _ _ _ k
        omega
    · have := p.supp _ _ _ j
      omega
  · have := p.supp _ _ _ i
    omega

theorem high_band (p : Narrow t m u g F) {c : ℕ} (hc : u < c) :
    Band (part F c) (t-c) (u-g-1) (g+1) := by
  intro i j _ h ne
  have := p.bounds i j c (sub_ne_zero.mpr ne)
  have := p.room
  omega

theorem plain (p : Narrow t m u g F) {c : ℕ} (hc : c+g < u) : Silent F c := by
  intro i j
  by_contra ne
  have := p.bounds i j c ne
  omega

theorem row (p : Narrow t m u g F) (a b c : ℕ) (ht : a+b+c=t)
    (h : Silent F b) (v : m < a ∨ (u < a ∧ u < b ∧ u < c)) :
    pair a (a+b) (part F c) = 0 := by
  have z (x y : ℕ) (e : x=b ∧ y=c ∨ x=c ∧ y=b) : F a x y = 0 := by
    by_contra ne
    have := p.supp _ _ _ ne
    omega
  have w : pair a (a+c) (part F b) = 0 :=
    pair_sym (fun i j _ => sub_eq_zero.mp (h i j)) _
  have e := sub_eqn p.eqn a b c ht
  change F a b c - F a c b + pair a (a+b) (part F c) - pair a (a+c) (part F b) = 0 at e
  rwa [z b c (by omega),z c b (by omega),w,sub_zero,sub_zero,zero_add] at e

theorem recover (p : Narrow t m u g F) (c : ℕ)
    (h : ∀ i j, i+j=t-c → part F c i j = part F c j i) : Silent F c := by
  intro i j
  by_contra ne
  have := p.bounds i j c ne
  exact ne (sub_eq_zero.mpr (h i j (by omega)))

theorem start (p : Narrow t m u g F) {c : ℕ} (hc : u < c) (hc' : c+2*g+2 ≤ 2*u) :
    Silent F c := by
  refine p.recover c ((p.high_band hc).initial ?_)
  intro k hk
  have := p.total
  have := p.room
  have e := p.row (t-c-k) k c (by omega) (p.plain (by omega)) (Or.inl (by omega))
  rwa [show t-c-k+k=t-c by omega] at e

theorem interior (p : Narrow t m u g F) {c : ℕ} (hc : u < c) (hc' : c+2*g+3 ≤ m) :
    Silent F c := by
  have := p.total
  have := p.room
  refine p.recover c ((p.high_band hc).shifted (by omega) ?_)
  intro k hk hl
  have e := p.row (t-c-k) k c (by omega) (p.start (by omega) (by omega))
    (Or.inr ⟨by omega,by omega,hc⟩)
  rwa [show t-c-k+k=t-c by omega] at e

theorem low_band (p : Narrow t m u g F) {c : ℕ} (hc : c ≤ u) :
    Band (part F c) (t-c) (u-g-1) (3*g+3) := by
  intro i j _ h ne
  have nw : comm F i j c ≠ 0 := sub_ne_zero.mpr ne
  have := p.bounds i j c nw
  have := p.total
  have := p.room
  refine ⟨by omega,?_⟩
  by_contra! bad
  have l := p.interior (c := i) (by omega) (by omega)
  have r := p.interior (c := j) (by omega) (by omega)
  have e := jacobi F i j c
  rw [l j c,r c i,add_zero,add_zero] at e
  exact nw e

theorem low (p : Narrow t m u g F) {c : ℕ} (hc : c ≤ u) :
    Silent F c := by
  refine p.recover c ((p.low_band hc).initial ?_)
  intro k hk
  have := p.total
  have := p.room
  have e := p.row (t-c-k) k c (by omega) (p.plain (by omega)) (Or.inl (by omega))
  rwa [show t-c-k+k=t-c by omega] at e

theorem all (p : Narrow t m u g F) (c : ℕ) : Silent F c := by
  by_cases hc : c ≤ u
  · exact p.low hc
  by_cases h₁ : c+2*g+2 ≤ 2*u
  · exact p.start (by omega) h₁
  by_cases h₂ : c+2*g+3 ≤ m
  · exact p.interior (by omega) h₂
  intro i j
  by_contra ne
  have := p.bounds i j c ne
  have := p.total
  have := p.room
  have s (x : ℕ) (hx : x=i ∨ x=j) : Silent F x := by
    by_cases he : x ≤ u
    · exact p.low he
    exact p.start (by omega) (by omega)
  have e := jacobi F i j c
  rw [s i (Or.inl rfl) j c,s j (Or.inr rfl) c i,add_zero,add_zero] at e
  exact ne e

theorem zero (p : Narrow t m u g F) : ∀ i j k, F i j k = 0 :=
  comm_zero p.eqn (fun _ _ _ ne => (p.supp _ _ _ ne).1) (fun i j k => p.all k i j)

end Narrow
#print axioms TasakaFour.Column.Triple.Narrow.zero
end
end TasakaFour.Column.Triple
