import FourIsolated

/-! # Counting the first and the sorted readings on one face -/
namespace TasakaFour.Column.Recovery
noncomputable section
open Finset LinearMap
variable {n : ℕ} {q : Rows n}
open FaceConditions
variable {s m : ℕ} {F : Triple.Form}
variable {A B C D : ℕ}
open BrownThree


def quarterSq (w : ℕ) := w^2/4

theorem quarter_step (w : ℕ) : quarterSq (w+2) = quarterSq w + w + 1 := by
  unfold quarterSq
  rw [show (w+2)^2=w^2+4*(w+1) by ring]
  omega

abbrev Wedge (w : ℕ) := (a : Fin w) × Fin (w-2*a.val-1)
abbrev RimStrip (m l : ℕ) := (b : Fin m) × Fin (min l (2*b.val+1))

theorem wedge_card (w : ℕ) : Fintype.card (Wedge w) = quarterSq w := by
  simp only [Wedge,Fintype.card_sigma,Fintype.card_fin,
    Fin.sum_univ_eq_sum_range (fun a => w-2*a-1)]
  induction w using Nat.strong_induction_on with
  | h w ih =>
    rcases w with _|_|w
    · simp [quarterSq]
    · simp [quarterSq]
    rw [sum_range_succ',sum_range_succ,quarter_step,← ih w (by omega)]
    have h : (∑ i ∈ Finset.range w, (w+2-2*(i+1)-1)) =
        ∑ i ∈ Finset.range w, (w-2*i-1) := by
      apply sum_congr rfl
      intro i _
      omega
    rw [h]
    omega

def rimStripCost (m l : ℕ) := m^2 - quarterSq (2*m-l)

theorem strip_total (m l : ℕ) :
    (∑ i ∈ Finset.range m, min l (2*i+1)) + quarterSq (2*m-l) = m^2 := by
  induction m with
  | zero => simp [quarterSq]
  | succ m ih =>
    rw [sum_range_succ,show (m+1)^2=m^2+(2*m+1) by ring,← ih]
    rcases le_or_gt l (2*m) with h|h
    · rw [show 2*(m+1)-l=2*m-l+2 by omega,quarter_step]
      omega
    have e : quarterSq (2*(m+1)-l) = 0 := by
      have u : 2*(m+1)-l ≤ 1 := by omega
      interval_cases 2*(m+1)-l <;> decide
    rw [e,show 2*m-l=0 by omega,show quarterSq 0=0 by decide]
    omega

theorem rimStrip_card (m l : ℕ) : Fintype.card (RimStrip m l) = rimStripCost m l := by
  simp only [RimStrip,Fintype.card_sigma,Fintype.card_fin,
    Fin.sum_univ_eq_sum_range (fun a => min l (2*a+1))]
  unfold rimStripCost
  have := strip_total m l
  omega

abbrev FrontSlot (s d l : ℕ) := Wedge (s+1-2*l) ⊕ RimStrip (d-l) l

def frontCost (s d l : ℕ) := quarterSq (s+1-2*l) + rimStripCost (d-l) l
def sortCost (s l : ℕ) := min (countOS (s+3)) (quarterSq (s+2-2*l))

theorem front_card (s d l : ℕ) : Fintype.card (FrontSlot s d l) = frontCost s d l := by
  rw [Fintype.card_sum,wedge_card,rimStrip_card,frontCost]

def unfront (s d l : ℕ) : FrontSlot s d l → ℕ × ℕ
  | .inl u => (l+u.1.val,l+u.1.val+1+u.2.val)
  | .inr u => (u.2.val,d-1-u.1.val)

theorem locate_front {i j s d l : ℕ} (wt : i+j≤s) (ij : i<j)
    (lj : l ≤ j) (t : l ≤ i ∨ i+2*j+2 ≤ 2*d) :
    ∃ u, unfront s d l u = (i,j) := by
  rcases le_or_gt l i with le|gt
  · refine ⟨.inl ⟨⟨i-l,by omega⟩,⟨j-i-1,by dsimp; omega⟩⟩,?_⟩
    simp only [unfront,Prod.mk.injEq]
    omega
  refine ⟨.inr ⟨⟨d-1-j,by omega⟩,⟨i,by dsimp; omega⟩⟩,?_⟩
  simp only [unfront,Prod.mk.injEq]
  exact ⟨trivial,by omega⟩

def gapPair (s : ℕ) (u : Gaps (s+3)) : ℕ × ℕ :=
  (u.2.val, u.2.val + u.1.val)

def wedgePair (s l : ℕ) (u : Wedge (s+2-2*l)) : ℕ × ℕ :=
  let j := l+u.1.val
  (s-(j+(j+u.2.val)),j)

theorem sort_exists (s l : ℕ) :
    ∃ f : Fin (sortCost s l) → ℕ × ℕ, ∀ i j k, i+j+k=s → i≤j → j≤k → l≤j →
      ∃ u, f u = (i,j) := by
  rcases le_total (countOS (s+3)) (quarterSq (s+2-2*l)) with h|h
  · let e := Fintype.equivFinOfCardEq (α:=Gaps (s+3)) (n:=sortCost s l)
      (by rw [card_gaps,sortCost,min_eq_left h])
    refine ⟨gapPair s ∘ e.symm,?_⟩
    intro i j k w a b _
    let u : Gaps (s+3) := ⟨⟨j-i,by omega⟩,⟨i,by dsimp; omega⟩⟩
    refine ⟨e u,?_⟩
    rw [Function.comp_apply,e.symm_apply_apply]
    simp only [gapPair,u,Prod.mk.injEq]
    exact ⟨trivial,Nat.add_sub_of_le a⟩
  let e := Fintype.equivFinOfCardEq (α:=Wedge (s+2-2*l)) (n:=sortCost s l)
    (by rw [wedge_card,sortCost,min_eq_right h])
  refine ⟨wedgePair s l ∘ e.symm,?_⟩
  intro i j k w a b c
  let u : Wedge (s+2-2*l) := ⟨⟨j-l,by omega⟩,⟨k-j,by dsimp; omega⟩⟩
  refine ⟨e u,?_⟩
  rw [Function.comp_apply,e.symm_apply_apply]
  simp only [wedgePair,u,Prod.mk.injEq]
  omega

#print axioms TasakaFour.Column.Recovery.front_card
#print axioms TasakaFour.Column.Recovery.sort_exists


end
end TasakaFour.Column.Recovery
