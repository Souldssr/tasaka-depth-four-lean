import FourRecordRank
import FourWeaveIff

/-!
# Detecting the four-letter Lie part from two smaller tests

A functional killing each [[x,y],z]t has two-letter kernel slices.
The value on [[x,y],[z,t]] measures exactly the failure of the
extracted two-letter tensor to have interchangeable factors.
-/
namespace TasakaFour.Column
noncomputable section
open Finset
variable {n m : ℕ} {q : Tensor}

def FrontZero (q : Tensor) : Prop := ∀ i j k t, frontComm q i j k t = 0
def PairZero (q : Tensor) : Prop := ∀ i j k t, bracket q i j k t = bracket q i j t k

theorem pairZero_iff (q : Tensor) : PairZero q ↔
    ∀ i j k t, diffL q i j k t - diffL q i j t k =
      diffL q k t i j - diffL q k t j i := by
  simp only [PairZero,bracket,frontComm,backComm,diffL]
  exact forall_congr' fun i => forall_congr' fun j => forall_congr' fun k =>
    forall_congr' fun t => ⟨fun e => by linear_combination e,fun e => by linear_combination e⟩

theorem first_middle_zero (he : Equation n q) (hb : Box n m q)
    (f : ∀ i j k t, diffL q i j k t = 0) (s : ∀ i j k t, between q i j k t = 0) :
    ∀ i j k t, q i j k t = 0 := by
  intro i
  have h : Triple.Full (q i) := by
    intro a b c
    have e := move_all he hb a i c b
    rw [jump_vanish (g := fun u v => q u v c b) (fun u v _ => sub_eq_zero.mp (f u v c b)),
      add_zero] at e
    exact e
  exact h.first (fun j k t => sub_eq_zero.mp (s j k i t))

namespace FrontZero
variable (h : FrontZero q)
include h

theorem slide (i j k t : ℕ) : diffL q i j k t = between q i j k t := by
  have e := h i j k t
  unfold frontComm at e
  unfold diffL between
  linear_combination e

theorem two_eqn (he : Equation n q) (hb : Box n m q) (i j a b : ℕ) :
    two (diffL q i j) a b = 0 := by
  have z (i j : ℕ) : jump a i (fun u v => Triple.cut (triL q b) u v j) = 0 := by
    apply jump_vanish
    intro u v _
    exact sub_eq_zero.mp ((frontComm_eq q u v j b).symm.trans (h u v j b))
  have e := outerL he hb a i j b
  rwa [z,z,add_zero,sub_zero] at e

theorem extract_diff (he : Equation n q) (hb : Box n m q) (pair : PairZero q)
    (a b c d : ℕ) :
    extractPair q a b c d - extractPair q a b d c = diffL q c d a b := by
  have e := h.two_eqn he hb c d b a
  have sw := (pairZero_iff q).mp pair
  have t : jump b a (fun i j => q i j c d - q i j d c) =
      jump b a (diffL q c d) := by
    apply jump_eq
    intro i j _
    have r := sw i j c d
    unfold diffL at *
    linear_combination r
  rw [extractPair,extractPair,show ∀ x y : ℚ, -x - -y = -(x-y) by intros; ring,← jump_sub,t]
  unfold two at e
  linear_combination -e

theorem extract_two (he : Equation n q) (hb : Box n m q)
    (a b c d : ℕ) : two (fun x y => extractPair q a b x y) d c = 0 := by
  have first (a b c d : ℕ) : extractPair q a b c d =
      ∑ i ∈ range b, bin b i * diffL q i (b+a-i) c d := by
    unfold extractPair jump diffL
    rw [← sum_neg_distrib]
    apply sum_congr rfl
    intro i _
    ring
  have t : jump d c (fun x y => extractPair q a b x y) =
      ∑ i ∈ range b, bin b i * jump d c (diffL q i (b+a-i)) := by
    simp only [jump,first,← sum_sub_distrib,mul_sum]
    rw [sum_comm]
    apply sum_congr rfl
    intro i _
    apply sum_congr rfl
    intro j _
    ring
  rw [two,t,first,← sum_add_distrib]
  apply sum_eq_zero
  intro i _
  rw [← mul_add]
  exact mul_eq_zero_of_right _ (h.two_eqn he hb _ _ _ _)

theorem extract (he : Equation n q) (hb : Box n m q) (pair : PairZero q) :
    PairTensor (extractPair q) := by
  refine ⟨?_,fun a b c d => h.extract_two he hb _ _ d c⟩
  intro a b c d
  have z := h.extract_two he hb a b c d
  have j := jump_eq (a := d) (b := c) (f := fun i j => extractPair q a b i j)
    (h := fun i j => q i j a b) (fun i j _ => h.extract_diff he hb pair a b i j)
  rw [two,j] at z
  exact eq_neg_of_add_eq_zero_left z

end FrontZero
#print axioms TasakaFour.Column.FrontZero.extract
#print axioms TasakaFour.Column.first_middle_zero
end
end TasakaFour.Column
