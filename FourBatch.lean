import FourCheck
import Lean.Elab.Command
import Lean.Elab.Tactic.Decide

/-!
# Kernel checks of all sectors

Each row is a separate declaration so that the kernel's reduction
cache can be released before checking the next rows.
-/
namespace TasakaFour.Finite
open Lean Elab Command

theorem extend {p : Nat → Bool} {n : Nat}
    (h : forallN p n = true) (e : p n = true) :
    forallN p (n+1) = true := by rw [forallN,h,e]; rfl

elab "certify_block " b:num : command => do
  let k := b.getNat
  let mut proof ← `(show forallN (row $b) 0 = true from rfl)
  for i in [:60] do
    let r := mkIdent (.mkSimple s!"checked_{k}_{i}")
    let c := Syntax.mkNumLit (toString i)
    elabCommand (← `(theorem $r : row $b $c = true := by decide +kernel))
    proof ← `(extend $proof $r)
  let name := mkIdent (.mkSimple s!"cert_{k}")
  elabCommand (← `(theorem $name : block $b = true := $proof))

elab "collect_blocks" : command => do
  let mut proof ← `(show forallN block 0 = true from rfl)
  for i in [:60] do
    let r := mkIdent (.mkSimple s!"cert_{i}")
    proof ← `(extend $proof $r)
  let name := mkIdent `all_checked
  elabCommand (← `(theorem $name : all = true := $proof))

end TasakaFour.Finite
