import FourModRank
import FourSparseZ

/-! # A kernel-checkable rank certificate for any single compressed weight -/
namespace TasakaFour.Packed
open Finset
variable {n : ℕ}

def cnt (n : ℕ) : ℕ :=
  sumUp (fun i =>
    sumUp (fun b =>
      sumUp (fun c => if 2*b+3*c+3 ≤ n-i then 1 else 0) (n-i+1)) (n-i+1)) (n+1)

theorem sumUp_range (f : ℕ → ℕ) (k : ℕ) :
    sumUp f k = ∑ i ∈ range k, f i := by
  induction k with
  | zero => simp [sumUp]
  | succ k ih => rw [sumUp,ih,sum_range_succ]

theorem cnt_eq (n : ℕ) : cnt n = countOOS n := by
  unfold cnt countOOS
  rw [sumUp_eq]
  simp only [sumUp_range,BrownThree.countOS]

def clipped (w m r : ℕ) (v : Table) : Table :=
  fun a b c => v a b c &&& mask w m r

def checkRow (p w m q r : ℕ) (rows : ℕ → Quad n) (v : Table) (i : ℕ) : Bool :=
  let u := rows i
  checkProduct w q p r i
    (rowValue p (clipped w m r v) u.a u.b u.c u.d)

def test (f : ℕ → Bool) : ℕ → Bool
  | 0 => true
  | k+1 => (f k) && test f k

theorem test_ok {f : ℕ → Bool} {r : ℕ} (h : test f r = true) :
    ∀ i < r, f i = true := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [test,Bool.and_eq_true] at h
    intro i hi
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with rfl | hu
    · exact h.1
    · exact ih h.2 _ hu

def verify (p w m q r : ℕ) (rows : ℕ → Quad n) (v : Table) : Bool :=
  decide (1 < p ∧ 0 < w ∧ m < 2^w ∧ 1+p*q < 2^w ∧
    chooseN (n+3) 3 * ((3*p+1)*m) < 2^w ∧
    chooseN (n+3) 3 ≤ r + cnt n) && test (checkRow p w m q r rows v) r

theorem certified (p w m q r : ℕ) (rows : ℕ → Quad n) (v : Table)
    (h : verify p w m q r rows v = true) :
    TasakaSpec.IsomorphismAt (2*n+12) := by
  rw [verify,Bool.and_eq_true,decide_eq_true_eq,chooseN_eq,cnt_eq] at h
  obtain ⟨⟨hp,hw,hm,hq,hb,hc⟩,ht⟩ := h
  apply (isomorphism_iff_rank n).mpr
  apply le_antisymm (upper_bound _)
  apply hc.trans
  apply Nat.add_le_add_right
  rw [← liftZ_eq]
  apply of_packed_inverse hw hq hp hm (liftZ n) (natZ p) (fun i : Fin r => rows i.val)
    (tab (clipped w m r v)) (natZ_eq (by omega)) (natZ_bound (by omega) hb)
  · intro k
    simp only [Fits,tab,clipped,Nat.and_assoc,Nat.and_self]
  · intro i
    rw [row_eq]
    exact test_ok ht i.val i.isLt

#print axioms TasakaFour.Packed.certified
end TasakaFour.Packed
