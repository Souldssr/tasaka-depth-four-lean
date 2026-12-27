import FourCornerDetect
import FourRimRank

/-!
# Where to read the first transposition on the maximal layer

For a strict maximum of the first two slots over the last two,
the first transposition already detects that layer. In a tie at
the end, the third face detects it after the corner test.
-/
namespace TasakaFour.Column.Recovery
noncomputable section
open Finset LinearMap
variable {n : ℕ} {q : Rows n}
open FaceConditions
variable {s m : ℕ} {F : Triple.Form}
variable {A B C D : ℕ}

def PairEven (q : Rows n) (m : ℕ) : Prop :=
  ∀ i j k, values q m i j k = values q i m j k

theorem pair_top_zero (hz : Vanishes (Z n) q) (hb : Box n m (values q))
    (e : PairEven q m) (v : ThirdEven q m) (i j k : ℕ) :
    values q m i j k = 0 := by
  have u : Triple.Full (values q m) := by
    intro a b c
    have h := move_all (equation_of_column hz) hb a m c b
    have z (x y : ℕ) (l : m < x ∨ m < y) : values q x y c b = 0 := by
      by_contra ne
      have := hb x y c b ne
      omega
    have w : jump a m (fun x y => values q x y c b) = 0 :=
      jump_vanish fun x y _ => (z _ _ (by omega)).trans (z _ _ (by omega)).symm
    rwa [w,add_zero] at h
  apply u.first _ i j k
  intro x y t
  refine jump_detect (fun r s => values q m r s t) (x+y) ?_ x y rfl
  intro a b _
  have h := u a t b
  have g := (top_pair_iff hz hb).mp v b a t
  have f : topPair q m b = fun i j => values q m b i j :=
    funext fun i => funext fun j => (e b i j).symm
  rw [f,two] at g
  linear_combination h - g

theorem first_two_detect (hz : Vanishes (Z n) q) (p : Peaks q A B C D)
    (bound : D < max A B) : ¬ PairEven q (max A B) := by
  intro e
  have v : ThirdEven q (max A B) := by
    intro i j a
    have z (x y : ℕ) : third q (max A B) x y a = 0 := by
      by_contra ne
      have := p.val _ _ _ _ ne
      have := (p.caps hz).2
      omega
    rw [z,z]
  have hb : Box n (max A B) (values q) := by
    intro i j k d ne
    have := p.val i j k d ne
    have := (p.caps hz).2
    exact ⟨(unbounded_box q _ _ _ _ ne).1,by omega,by omega,by omega,by omega⟩
  have z := pair_top_zero hz hb e v
  rcases le_total B A with h|h
  · obtain ⟨u,ne,a⟩ := p.first
    have t := z u.b u.c u.d
    rw [show max A B=u.a by omega,values_at] at t
    exact ne t
  obtain ⟨u,ne,b⟩ := p.second
  have t := z u.a u.c u.d
  rw [e,show max A B=u.b by omega,values_at] at t
  exact ne t

structure CornerLimits (q : Rows n) (A B C D : ℕ) : Prop extends RimLimits q A B C D where
  corner : cornerRead n q = 0
  split : (D < max A B ∧ ¬ PairEven q (max A B)) ∨
    (A ≤ D ∧ B=D ∧ C=D ∧ ¬ ThirdEven q D)

theorem corner_limits (hn : 48≤n) (hz : Vanishes (Z n) q) (p : Peaks q A B C D)
    (z : combinedRead n q = 0) : CornerLimits q A B C D := by
  have r := rim_limits hn hz p (congrArg Prod.fst z)
  refine ⟨r,congrArg Prod.snd z,?_⟩
  rcases lt_or_ge D (max A B) with h|h
  · exact Or.inl ⟨h,first_two_detect hz p h⟩
  have a := r.tied (by omega) (by omega)
  have := r.high
  exact Or.inr ⟨by omega,a.1,a.2,fun t => corner_detect hz p (by omega) (by omega)
    (by omega) t z⟩

theorem CornerLimits.last_skew (p : CornerLimits q A B C D) (h : A < D) :
    A+1=D ∧ B=D ∧ C=D ∧ ¬ ThirdEven q D := by
  obtain ⟨a,b,c⟩ := p.last_max h
  refine ⟨a,b,c,?_⟩
  rcases p.split with s|s
  · have := s.1
    omega
  exact s.2.2.2

#print axioms TasakaFour.Column.Recovery.pair_top_zero
#print axioms TasakaFour.Column.Recovery.corner_limits
#print axioms TasakaFour.Column.Recovery.CornerLimits.last_skew


end
end TasakaFour.Column.Recovery
