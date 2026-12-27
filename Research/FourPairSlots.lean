import FourPairFlags

/-! # Placing the symmetric pair part in the strict quadruple slots -/
namespace TasakaFour.Column.Curvature
noncomputable section
open Finset LinearMap
variable {n : ℕ} {q : Rows n} {f : Tensor}
open BrownThree Module
variable {s t : ℕ}

def reserved (v : Quad n) : Prop := v.b < v.c ∧ v.c < v.d ∧ (v.a < v.b ∨ v.a=0)

instance (v : Quad n) : Decidable (reserved v) := by unfold reserved; infer_instance

abbrev Reserve (n : ℕ) := {v : Quad n // reserved v}

/-- The four gaps have generating weights 4, 3, 2 and 1. -/
def strict (a b c d : ℕ) (wt : 4*a+3*b+2*c+d+6=n) : Reserve n :=
  ⟨⟨a,a+b+1,a+b+c+2,a+b+c+d+3,by omega⟩,by simp only [reserved]; omega⟩

def packed (v : Reserve n) : Prop :=
  v.val.a < v.val.b ∧
   ((v.val.d-v.val.c-1)%3=2 ∨ (v.val.d=v.val.c+1 ∧ (v.val.c-v.val.b-1)%3=0))

theorem packed_strict {a b c d : ℕ} (wt : 4*a+3*b+2*c+d+6=n) :
    packed (strict a b c d wt) ↔ d%3=2 ∨ (d=0 ∧ c%3=0) := by
  simp only [packed,strict]
  rw [show a+b+c+d+3-(a+b+c+2)-1=d by omega,show a+b+c+2-(a+b+1)-1=c by omega]
  omega

def putPair (p : Labels n) : Reserve n :=
  let x := (sorted p).2.1.1
  let y := (sorted p).2.1.2
  let z := (sorted p).2.2.1
  let w := (sorted p).2.2.2
  have e := sorted_wt p
  have u := sorted_le p
  if h : x < z then strict x y (z-x-1) (3*w+2) (by unfold size at e; omega)
  else strict x (w-y) (3*y) 0 (by unfold size at e; omega)

theorem put_packed (p : Labels n) : packed (putPair p) := by
  simp only [putPair]
  split <;> rw [packed_strict]
  · left; omega
  exact Or.inr ⟨rfl,by simp⟩

def getPair (v : Reserve n) : Letter × Letter :=
  let a := v.val.a
  let b := v.val.b - v.val.a - 1
  let c := v.val.c - v.val.b - 1
  let d := v.val.d - v.val.c - 1
  if d=0 then ((a,c/3),(a,c/3+b))
  else ((a,b),(a+c+1,d/3))

theorem get_strict {a b c d : ℕ} (wt : 4*a+3*b+2*c+d+6=n) :
    getPair (strict a b c d wt) =
      if d=0 then ((a,c/3),(a,c/3+b)) else ((a,b),(a+c+1,d/3)) := by
  let u := strict a b c d wt
  have e : u.val.d-u.val.c-1=d := by dsimp [u,strict]; omega
  have h : u.val.c-u.val.b-1=c := by dsimp [u,strict]; omega
  have k : u.val.b-u.val.a-1=b := by dsimp [u,strict]; omega
  change getPair u = _
  simp only [getPair,e,h,k]
  rfl

theorem get_put (p : Labels n) : getPair (putPair p) = (sorted p).2 := by
  have h := sorted_le p
  simp only [putPair]
  split
  · rw [get_strict,ite_eq_right (by omega : ¬ 3*(sorted p).2.2.2+2=0)]
    apply Prod.ext <;> apply Prod.ext <;> dsimp <;> omega
  rw [get_strict,ite_eq_left rfl]
  apply Prod.ext <;> apply Prod.ext <;> dsimp <;> omega

def putFlag (p : Labels n) : Bool × Reserve n := ((sorted p).1,putPair p)

theorem flag_inj : Function.Injective (putFlag (n:=n)) := by
  intro p q e
  apply sorted_inj
  apply Prod.ext
  · exact congrArg (fun a : Bool × Reserve n => a.1) e
  exact (get_put p).symm.trans ((congrArg (getPair ∘ Prod.snd) e).trans (get_put q))

#print axioms TasakaFour.Column.Curvature.flag_inj

end
end TasakaFour.Column.Curvature
