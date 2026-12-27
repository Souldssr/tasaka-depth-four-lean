import FourSparseTrim

/-! # Soundness of the verification with a first-coordinate cutoff -/
namespace TasakaFour.Packed.Trim
open Block
variable {n : ℕ}

def validBlock (L p w m q r s l : ℕ) (rows : ℕ → Quad n) (v : Table) : Bool :=
  decide (1 < p ∧ 0 < w ∧ m < 2^w ∧ 1+p*q < 2^w ∧ lieBound p n m < 2^w) &&
    test (fun i =>
      let u := rows i
      checkBlockRow w q p l s i
        (eval L p n (clipped w m l v) u.a u.b u.c u.d)) r

theorem checked (L p w m q r s l : ℕ) (rows : ℕ → Quad n) (v : Table)
    (h : validBlock L p w m q r s l rows v = true) : Covers p r rows s l := by
  have e : high L (clipped w m l v) = clipped w m l (high L v) := by
    funext a b c
    unfold clipped high
    split <;> simp
  apply Block.checked p w m q r s l rows (high L v)
  simpa only [validBlock,Block.validBlock,eval_eq,e] using h

#print axioms TasakaFour.Packed.Trim.checked
end TasakaFour.Packed.Trim
