import FourPrimitiveBound

/-! # Rank witnesses on the primitive subspace -/
namespace TasakaFour.Packed
open Finset
variable {n : ℕ}

def os (n : ℕ) : ℕ :=
  sumUp (fun b => sumUp (fun c => if 2*b+3*c+3 ≤ n then 1 else 0) (n+1)) (n+1)

theorem os_eq (n : ℕ) : os n = BrownThree.countOS n := by
  simp only [os,sumUp_range,BrownThree.countOS]

def per : ℕ → ℕ
  | 0 => 0
  | k+1 => os (k+1) - os k

theorem per_eq (k : ℕ) : per k = periodsAt k := by
  cases k <;> simp only [per,os_eq,periodsAt]

def squareCount (n : ℕ) := sumUp (fun k => per k * per (n-k)) (n+1)
def diagCount (n : ℕ) := sumUp (fun k => if k = n-k then per k else 0) (n+1)

theorem squareCount_eq (n : ℕ) : squareCount n = countSqr n := by
  simp only [squareCount,per_eq,sumUp_eq,countSqr,Head]

theorem diagCount_eq (n : ℕ) : diagCount n = countDiag n := by
  simp only [diagCount,per_eq,sumUp_eq,countDiag,Head]

def checkBracket (p w m q r : ℕ) (rows : ℕ → Quad n) (v : Table) (i : ℕ) : Bool :=
  let u := rows i
  checkProduct w q p r i
    (lieValue p n (clipped w m r v) u.a u.b u.c u.d)

def verifyLie (p w m q r : ℕ) (rows : ℕ → Quad n) (v : Table) : Bool :=
  decide (1 < p ∧ 0 < w ∧ m < 2^w ∧ 1+p*q < 2^w ∧
    lieBound p n m < 2^w ∧
    chooseN (n+3) 3 + 2*(squareCount n + diagCount n) ≤
      4*(r+cnt n)+countPal n) && test (checkBracket p w m q r rows v) r

theorem certifiedLie (p w m q r : ℕ) (rows : ℕ → Quad n) (v : Table)
    (h : verifyLie p w m q r rows v = true) :
    TasakaSpec.IsomorphismAt (2*n+12) := by
  rw [verifyLie,Bool.and_eq_true,decide_eq_true_eq,chooseN_eq,cnt_eq,
    squareCount_eq,diagCount_eq] at h
  obtain ⟨⟨hp,hw,hm,hq,hb,hc⟩,ht⟩ := h
  apply (lower_iff_iso n).mp
  suffices hl : r ≤ lieRank n by unfold LieLower; omega
  apply le_trans _ (liftLie_rank n)
  apply of_packed_inverse hw hq hp hm (liftLie n) (natLie p n) (fun i : Fin r => rows i.val)
    (tab (clipped w m r v)) (natLie_eq (by omega)) (natLie_bound (by omega) hb)
  · intro k
    simp only [Fits,tab,clipped,Nat.and_assoc,Nat.and_self]
  · intro i
    rw [lieValue_eq]
    exact test_ok ht i.val i.isLt

#print axioms TasakaFour.Packed.certifiedLie
end TasakaFour.Packed
