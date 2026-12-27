import FourCurvature

/-!
# Counting the symmetric pair contribution using two copies

A period letter of weight s is a pair (x,y) satisfying 2x+3y+3=s.
We put two ordered letters into increasing lexicographic order.
For equal letters the diagonal supplies the second copy.
-/
namespace TasakaFour.Column.Curvature
noncomputable section
open Finset LinearMap
variable {n : ℕ} {q : Rows n} {f : Tensor}
open BrownThree Module
variable {s t : ℕ}

theorem period_formula (n : ℕ) :
    periodsAt n = (n + 3*(n%2))/6 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases h : n ≤ 6
    · interval_cases n <;> decide
    obtain ⟨k,rfl⟩ : ∃ k, n=k+1+6 := ⟨n-7,by omega⟩
    have t := ih (k+1) (by omega)
    rw [periodsAt] at t
    rw [show k+1+6=k+6+1 by omega,periodsAt,show k+6+1=k+1+6 by omega,
      step_six,step_six]
    rw [show (k+1+6)%2=(k+1)%2 by omega,
      show k+1+6+3*((k+1)%2)=k+1+3*((k+1)%2)+6 by omega,Nat.add_div_right _ (by decide : 0<6)]
    have := Recovery.os_up k
    omega

abbrev Letter := ℕ × ℕ

def size (z : Letter) := 2*z.1+3*z.2+3

def letter (s i : ℕ) : Letter := ((s-3-3*(1-s%2)-6*i)/2,1-s%2+2*i)

theorem letter_size (i : Fin (periodsAt s)) : size (letter s i.val) = s := by
  have h := i.isLt
  have t := period_formula s
  simp only [size,letter]
  rcases (show s%2=0 ∨ s%2=1 by omega) with a|a <;> rw [a] at t ⊢ <;> omega

theorem letter_inj (i : Fin (periodsAt s)) (j : Fin (periodsAt t))
    (e : letter s i.val = letter t j.val) : s=t ∧ i.val=j.val := by
  have v := (letter_size i).symm.trans ((congrArg size e).trans (letter_size j))
  have a := congrArg Prod.snd e
  simp only [letter] at a
  omega

abbrev TwoLetters (n : ℕ) := (a : Head n) × Fin (periodsAt a.val) × Fin (periodsAt (n-a.val))
abbrev EqualLetters (n : ℕ) := (a : Head n) × Fin (if a.val=n-a.val then periodsAt a.val else 0)

theorem two_letters (n : ℕ) : Fintype.card (TwoLetters n) = countSqr n := by
  simp only [TwoLetters,Fintype.card_sigma,Fintype.card_prod,Fintype.card_fin,countSqr]

theorem equal_letters (n : ℕ) : Fintype.card (EqualLetters n) = countDiag n := by
  simp only [EqualLetters,Fintype.card_sigma,Fintype.card_fin,countDiag]

def asPair (p : TwoLetters n) : Letter × Letter :=
  (letter p.1.val p.2.1.val,letter (n-p.1.val) p.2.2.val)

theorem asPair_wt (p : TwoLetters n) : size (asPair p).1 + size (asPair p).2 = n := by
  simp only [asPair,letter_size]
  have := p.1.isLt
  omega

theorem asPair_inj : Function.Injective (asPair (n:=n)) := by
  rintro ⟨a,i,j⟩ ⟨b,k,l⟩ e
  obtain ⟨s,h⟩ := letter_inj i k (congrArg Prod.fst e)
  have u := (letter_inj j l (congrArg Prod.snd e)).2
  have e : a=b := Fin.ext s
  subst b
  rw [Fin.ext h,Fin.ext u]

def repeatLetter (p : EqualLetters n) : Letter := letter p.1.val p.2.val

theorem equal_info (p : EqualLetters n) :
    p.1.val=n-p.1.val ∧ p.2.val < periodsAt p.1.val := by
  have h := p.2.isLt
  split at h <;> omega

theorem repeat_size (p : EqualLetters n) : size (repeatLetter p) = p.1.val :=
  letter_size (s:=p.1.val) ⟨p.2.val,(equal_info p).2⟩

theorem repeat_inj : Function.Injective (repeatLetter (n:=n)) := by
  rintro ⟨a,i⟩ ⟨b,j⟩ h
  have e : a=b := Fin.ext ((repeat_size _).symm.trans ((congrArg size h).trans (repeat_size _)))
  subst b
  have v := congrArg Prod.snd h
  simp only [repeatLetter,letter] at v
  rw [show i=j from Fin.ext (by omega)]

def earlier (x y : Letter) : Prop := x.1 < y.1 ∨ (x.1=y.1 ∧ x.2 < y.2)

instance (x y : Letter) : Decidable (earlier x y) := by unfold earlier; infer_instance

abbrev Labels (n : ℕ) := TwoLetters n ⊕ EqualLetters n

def sorted (p : Labels n) : Bool × Letter × Letter :=
  match p with
  | .inl u =>
    if earlier (asPair u).2 (asPair u).1 then (true,(asPair u).2,(asPair u).1)
    else (false,asPair u)
  | .inr u => (true,repeatLetter u,repeatLetter u)

theorem sorted_wt (p : Labels n) : size (sorted p).2.1 + size (sorted p).2.2 = n := by
  cases p with
  | inl u =>
    have := asPair_wt u
    simp only [sorted]
    split <;> dsimp <;> omega
  | inr u =>
    have := (equal_info u).1
    simp only [sorted,repeat_size]
    have := u.1.isLt
    omega

theorem sorted_le (p : Labels n) :
    (sorted p).2.1.1 < (sorted p).2.2.1 ∨
      (sorted p).2.1.1 = (sorted p).2.2.1 ∧ (sorted p).2.1.2 ≤ (sorted p).2.2.2 := by
  cases p with
  | inl u => simp only [sorted]; split <;> simp only [earlier] at * <;> omega
  | inr u => exact Or.inr ⟨rfl,le_rfl⟩

theorem sorted_inj : Function.Injective (sorted (n:=n)) := by
  have bad (u : TwoLetters n) (v : EqualLetters n)
      (e : sorted (.inl u) = sorted (.inr v)) : False := by
    simp only [sorted] at e
    split at e
    next h =>
      have g : (asPair u).2 = (asPair u).1 :=
        (congrArg (fun t => t.2.1) e).trans (congrArg (fun t => t.2.2) e).symm
      rw [g] at h
      unfold earlier at h
      omega
    simp at e
  rintro (u|u) (v|v) e
  · apply congrArg Sum.inl
    apply asPair_inj
    simp only [sorted] at e
    split_ifs at e
    · exact Prod.ext (congrArg (fun t => t.2.2) e) (congrArg (fun t => t.2.1) e)
    · simp at e
    · simp at e
    exact congrArg Prod.snd e
  · exact (bad _ _ e).elim
  · exact (bad _ _ e.symm).elim
  exact congrArg Sum.inr (repeat_inj (congrArg (fun t => t.2.1) e))

#print axioms TasakaFour.Column.Curvature.period_formula
#print axioms TasakaFour.Column.Curvature.sorted_inj

end
end TasakaFour.Column.Curvature
