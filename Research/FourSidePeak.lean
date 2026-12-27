import FourSideComm

/-!
# The row where the binary equation last fails

If the largest second index of the side difference is m+1, it
determines a nonzero row of the binary defect at m. The two relevant
commutator slices are the skew array at m+1 and a symmetric array
at m+2. The first one has zero period measurement.
-/
namespace TasakaFour.Column.Recovery
noncomputable section
open Finset LinearMap
variable {n : ℕ} {q : Rows n}
open FaceConditions
variable {s m : ℕ} {F : Triple.Form}
variable {A B C D : ℕ}

def sideRow (q : Rows n) (D m : ℕ) := two (topPair q D m)
def sidePanel (q : Rows n) (D m : ℕ) := level (commFace q D) (m+1)
def sideHigh (q : Rows n) (D m : ℕ) : Slice := fun i j => commFace q D i (m+2) j

structure SidePeak (q : Rows n) (A B C D m : ℕ) : Prop extends Peaks q A B C D where
  hz : Vanishes (Z n) q
  box : Box n D (values q)
  tested : PanelsZero q D
  cap : capped (m+1) (sideDiff q D)
  live : ∃ i b, sideDiff q D i (m+1) b ≠ 0

namespace SidePeak
variable (p : SidePeak q A B C D m)
include p

theorem below : m+1 ≤ D := by
  obtain ⟨i,b,h⟩ := p.live
  by_contra! lt
  have u : third q D i (m+1) b = 0 := not_not.mp fun e =>
    lt.not_ge (p.box _ _ _ _ e).2.2.1
  have v : third q D (m+1) i b = 0 := not_not.mp fun e =>
    lt.not_ge (p.box _ _ _ _ e).2.1
  exact h (by rw [sideDiff,u,v,sub_zero])

theorem row_eq (a b : ℕ) :
    sideRow q D m (a+1) b = bin (a+1) a * sideDiff q D a (m+1) b :=
  side_at p.hz p.box p.cap a b

theorem active : ∃ i b, i ≤ m ∧ 0 < b ∧ i+1+b+m+D=n ∧ sideRow q D m (i+1) b ≠ 0 := by
  obtain ⟨i,b,h⟩ := p.live
  have ne : values q i (m+1) D b ≠ values q (m+1) i D b := sub_ne_zero.mp h
  have hi : i ≤ m := by
    have l : i ≤ m+1 := le_of_not_gt fun e => h (p.cap i (m+1) b (Or.inl e))
    exact Nat.le_of_lt_succ (lt_of_le_of_ne l (fun e => ne (by rw [e])))
  have hb : 0 < b := by
    by_contra! h'
    rw [show b=0 by omega,end_zero p.hz,end_zero p.hz] at ne
    contradiction
  have wt : i+1+b+m+D=n := by
    by_contra t
    exact ne (by rw [off_weight _ _ _ _ _ (by omega),off_weight _ (m+1) i D b (by omega)])
  exact ⟨i,b,hi,hb,wt,by rw [p.row_eq]; exact mul_ne_zero (adjacent_ne _) h⟩

theorem higher : pureAbove q D (m+1) := (pure_iff p.hz p.box _).mpr p.cap

theorem commBound : capped (m+2) (commFace q D) :=
  comm_cap p.hz p.toPeaks p.box p.cap p.tested

theorem high_sym (i j : ℕ) : sideHigh q D m i j = sideHigh q D m j i :=
  comm_high_sym p.hz p.toPeaks p.commBound p.cap (by omega) i j

omit p in
theorem high_end (i : ℕ) :
    sideHigh q D m i (m+1) = sidePanel q D m i (m+2) := rfl

theorem side_formula (i j : ℕ) :
    sideRow q D m (i+1) (j+1) = bin (i+1) i *
      (lowerSum (sidePanel q D m) (j+1) i - bin (j+1) j * sideHigh q D m j i) := by
  rw [p.row_eq,comm_edge_formula p.hz p.toPeaks p.commBound]
  rfl

theorem bounds : m+2+D ≤ n ∧ n ≤ D+3*m+5 := by
  obtain ⟨i,b,hi,hb,wt,ne⟩ := p.active
  have act : ∃ x y z, commFace q D x y z ≠ 0 := by
    by_contra! t
    rw [p.row_eq,side_move p.hz p.toPeaks] at ne
    simp only [lowerSum,level,t,mul_zero,sum_const_zero,sub_zero,ne_eq,not_true_eq_false] at ne
  obtain ⟨x,y,z,h⟩ := act
  have w := comm_wt q D x y z h
  have a : x ≤ m+2 ∧ y ≤ m+2 := by
    by_contra t
    exact h (p.commBound _ _ _ (by omega))
  have c : z ≤ m+2 := by
    by_contra! t
    have j := comm_jac q D x y z
    rw [p.commBound y z x (by omega),p.commBound z x y (by omega),add_zero,add_zero] at j
    exact h j
  have l : x ≠ y := by
    rintro rfl
    exact h (neg_eq_self.mp (comm_skew q D x x z).symm)
  omega

theorem first_gap (a : A < D) (hd : 3≤D) : m+3 ≤ D := by
  have hf (i j k : ℕ) : values q D i j k = 0 :=
    not_not.mp fun ne => a.not_ge (p.val _ _ _ _ ne).1
  obtain ⟨i,j,v⟩ := p.live
  by_contra! t
  exact v (side_cap p.hz p.box hd hf i _ _ (Or.inr (by omega)))

end SidePeak

#print axioms TasakaFour.Column.Recovery.SidePeak.active
#print axioms TasakaFour.Column.Recovery.SidePeak.side_formula
#print axioms TasakaFour.Column.Recovery.SidePeak.bounds
#print axioms TasakaFour.Column.Recovery.SidePeak.first_gap


end
end TasakaFour.Column.Recovery
