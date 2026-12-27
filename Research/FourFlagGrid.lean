import FourPairSlots

/-!
# The remaining slots and the two short indices

The grid contains one choice of the first small index per period
letter. If the last two entries sum to t, the number of choices
for the other small index is 1 for t=0,1,2 and floor((t+2)/6)
thereafter. The gap 1 in the progression 0,2,3,4,... is handled
by the last strict gap being zero.
-/
namespace TasakaFour.Column.Curvature
noncomputable section
open Finset LinearMap
variable {n : ℕ} {q : Rows n} {f : Tensor}
open BrownThree Module
variable {s t : ℕ}

def width (t : ℕ) := if t≤2 then 1 else (t+2)/6
abbrev Grid (n : ℕ) := (s : Head n) × Fin (periodsAt s.val) × Fin (width (n-s.val))

def coords (u : Grid n) : Letter × ℕ := (letter u.1.val u.2.1.val,u.2.2.val)

theorem coords_inj : Function.Injective (coords (n:=n)) := by
  rintro ⟨a,i,j⟩ ⟨b,k,l⟩ e
  obtain ⟨s,h⟩ := letter_inj i k (congrArg Prod.fst e)
  have u : j.val=l.val := congrArg Prod.snd e
  have e : a=b := Fin.ext s
  subst b
  rw [Fin.ext h,Fin.ext u]

theorem coords_info (u : Grid n) :
    size (coords u).1 ≤ n ∧ (coords u).2 < width (n-size (coords u).1) := by
  simp only [coords,letter_size]
  exact ⟨Nat.le_of_lt_succ u.1.isLt,u.2.2.isLt⟩

def labelGrid (n x y k : ℕ)
    (h : 2*x+3*y+3 ≤ n ∧ k < width (n-(2*x+3*y+3))) : Reserve n :=
  let t := n-(2*x+3*y+3)
  let l := t-4-6*k
  if small : t≤2 then
    ⟨⟨0,0,x+1,x+2+3*y+t,by omega⟩,⟨Nat.succ_pos _,show x+1 < x+2+3*y+t by omega,Or.inr rfl⟩⟩
  else
    have w : k < (t+2)/6 := by
      have g : k < width t := h.2
      rwa [width,ite_eq_right small] at g
    if odd : l=1 then strict (x/2) y (3*k+1+x%2) 0 (by omega)
    else if par : l%2=0 then strict (x/2) y (l/2) (6*k+1+2*(x%2)) (by omega)
    else strict (x/2) y ((l-3)/2) (6*k+4+2*(x%2)) (by omega)

def putGrid (u : Grid n) : Reserve n :=
  labelGrid n (coords u).1.1 (coords u).1.2 (coords u).2 (coords_info u)

def readGrid (v : Reserve n) : Letter × ℕ :=
  let a := v.val.a
  let b := v.val.b - v.val.a - 1
  let c := v.val.c - v.val.b - 1
  let d := v.val.d - v.val.c - 1
  if v.val.a=v.val.b then ((v.val.c-1,(v.val.d-v.val.c-1)/3),0)
  else if d=0 then ((2*a+(c%3-1),b),c/3)
  else ((2*a+(if d%3=0 then 1 else 0),b),(d-1)/6)

theorem grid_strict {a b c d : ℕ} (wt : 4*a+3*b+2*c+d+6=n) :
    readGrid (strict a b c d wt) =
    if d=0 then ((2*a+(c%3-1),b),c/3)
    else ((2*a+(if d%3=0 then 1 else 0),b),(d-1)/6) := by
  let u := strict a b c d wt
  have e : u.val.d-u.val.c-1=d := by dsimp [u,strict]; omega
  have h : u.val.c-u.val.b-1=c := by dsimp [u,strict]; omega
  have k : u.val.b-u.val.a-1=b := by dsimp [u,strict]; omega
  have ne : u.val.a ≠ u.val.b := by dsimp [u,strict]; omega
  change readGrid u = _
  simp only [readGrid,e,h,k,ite_eq_right ne]
  rfl

theorem grid_decode (x y k c e : ℕ) (h : e=1 ∨ e=4)
    (wt : 4*(x/2)+3*y+2*c+(6*k+e+2*(x%2))+6=n) :
    readGrid (strict (x/2) y c (6*k+e+2*(x%2)) wt) = ((x,y),k) := by
  rw [grid_strict,ite_eq_right (by omega : ¬ 6*k+e+2*(x%2)=0)]
  have g : (6*k+e+2*(x%2))%3=(1+2*(x%2))%3 := by
    rcases h with rfl|rfl <;> rw [Nat.add_mod (6*k+_) _ 3,Nat.add_mod (6*k) _ 3,
      show 6*k%3=0 by omega] <;> omega
  rw [g]
  rcases (show x%2=0 ∨ x%2=1 by omega) with v|v <;>
    rw [v] <;> norm_num <;> omega

theorem read_label (x y k : ℕ) (h : 2*x+3*y+3 ≤ n ∧ k < width (n-(2*x+3*y+3))) :
    readGrid (labelGrid n x y k h) = ((x,y),k) := by
  simp only [labelGrid]
  split
  next e =>
    have u := h.2
    rw [width,ite_eq_left e] at u
    simp only [readGrid,ite_true,Prod.mk.injEq]
    omega
  split
  · rw [grid_strict,ite_eq_left rfl]
    simp only [Prod.mk.injEq]
    rcases (show x%2=0 ∨ x%2=1 by omega) with v|v <;>
      rw [v,Nat.add_mod (3*k+1) _ 3,Nat.add_mod (3*k) 1 3,show 3*k%3=0 by omega] <;> norm_num <;> omega
  split
  · exact grid_decode x y k _ 1 (Or.inl rfl) _
  exact grid_decode x y k _ 4 (Or.inr rfl) _

theorem label_free (x y k : ℕ) (h : 2*x+3*y+3 ≤ n ∧ k < width (n-(2*x+3*y+3))) :
    ¬packed (labelGrid n x y k h) := by
  simp only [labelGrid]
  split
  · simp [packed]
  split
  · rw [packed_strict,Nat.add_mod (3*k+1) _ 3,Nat.add_mod (3*k) 1 3,show 3*k%3=0 by omega]
    omega
  split <;> rw [packed_strict,Nat.add_mod (6*k+_) _ 3,Nat.add_mod (6*k) _ 3,show 6*k%3=0 by omega] <;> omega

theorem grid_inj : Function.Injective (putGrid (n:=n)) := by
  intro u v e
  have h := congrArg readGrid e
  have z (w : Grid n) : readGrid (putGrid w) = coords w :=
    read_label _ _ _ (coords_info w)
  exact coords_inj ((z u).symm.trans (h.trans (z v)))

theorem free_grid (u : Grid n) : ¬packed (putGrid u) :=
  label_free _ _ _ (coords_info u)

#print axioms TasakaFour.Column.Curvature.grid_inj
#print axioms TasakaFour.Column.Curvature.free_grid

end
end TasakaFour.Column.Curvature
