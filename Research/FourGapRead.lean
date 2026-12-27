import FourGapCost

/-! # The four sorts of measurements in the gap test -/
namespace TasakaFour.Column.Recovery
noncomputable section
open Finset LinearMap
variable {n : ℕ} {q : Rows n}
open FaceConditions
variable {s m : ℕ} {F : Triple.Form}
variable {i j k d t : ℕ}

def wideSlots (u : Wide n) : ℕ × ℕ × ℕ × ℕ :=
  let i := u.1.val
  let j := 3*i+1+u.2.1.val
  let k := j+2+u.2.2.val
  (i,j,k,n-(i+j+k))

def stripSlots (u : Strip n) : ℕ × ℕ × ℕ × ℕ :=
  let i := u.1.val
  let j := 3*i+1+u.2.val/3
  let k := j-1+u.2.val%3
  (i,j,k,n-(i+j+k))

theorem wide_index (w : i+j+k+t=n) (a : 3*i < j) (b : j+2 ≤ k) (c : 1 ≤ t) :
    ∃ u : Wide n, wideSlots u = (i,j,k,t) := by
  refine ⟨⟨⟨i,by omega⟩,⟨j-(3*i+1),by omega⟩,⟨k-(j+2),by dsimp; omega⟩⟩,?_⟩
  dsimp [wideSlots]
  rw [Nat.add_sub_of_le (show 3*i+1≤j by omega),Nat.add_sub_of_le b,show n-(i+j+k)=t by omega]

theorem strip_index (w : i+j+k+t=n) (a : 3*i < j) (b : j ≤ k+1) (c : k < j+2)
    (d : k+2 ≤ t) : ∃ u : Strip n, stripSlots u = (i,j,k,t) := by
  let l := 3*(j-(3*i+1))+(k+1-j)
  refine ⟨⟨⟨i,by omega⟩,⟨l,by dsimp [l]; omega⟩⟩,?_⟩
  dsimp [stripSlots]
  rw [show 3*i+1+l/3=j by unfold l; omega,show j-1+l%3=k by unfold l; omega,
    show n-(i+j+k)=t by omega]

abbrev GapIndex (n : ℕ) :=
  Label (n-3) ⊕ Label (n-4) ⊕ Wide n ⊕ Strip n

theorem gap_count (hn : 48 ≤ n) : Fintype.card (GapIndex n) ≤ countOOS n := by
  simp only [GapIndex,Fintype.card_sum,card_label,wide_card,strip_card]
  have := gap_cost hn
  omega

def gapEntry (q : Rows n) : GapIndex n → ℚ
  | .inl u =>
    let p := unpack u
    values q p.1 p.2.1 p.2.2.1 (p.2.2.2+3)
  | .inr (.inl u) =>
    let p := unpack u
    leftFace q (p.2.2.2+3) p.1 (p.2.1+1) p.2.2.1
  | .inr (.inr (.inl u)) =>
    let p := wideSlots u
    if p.2.2.2 ≤ p.2.2.1+1 then leftFace q p.2.2.2 p.1 p.2.1 p.2.2.1
    else commFace q p.2.2.2 p.1 p.2.1 p.2.2.1
  | .inr (.inr (.inr u)) =>
    let p := stripSlots u
    commFace q p.2.2.2 p.1 p.2.1 p.2.2.1

def gapRead (n : ℕ) : Rows n →ₗ[ℚ] (GapIndex n → ℚ) where
  toFun := gapEntry
  map_add' q r := by
    funext u
    rcases u with u|u|u|u <;>
      simp only [Pi.add_apply,gapEntry,leftFace,commFace,frontComm,values_add]
    · ring
    · split <;> ring
    · ring
  map_smul' c q := by
    funext u
    rcases u with u|u|u|u <;>
      simp only [Pi.smul_apply,RingHom.id_apply,gapEntry,leftFace,commFace,frontComm,
        values_smul,smul_eq_mul]
    · ring
    · split <;> ring
    · ring

theorem gap_at (z : gapRead n q = 0) (u : GapIndex n) : gapEntry q u = 0 := congrFun z u

theorem gap_before (z : gapRead n q = 0) (w : i+j+k+t=n) (a : 3*i < j)
    (b : j+2 ≤ k) (c : 1 ≤ t) (e : t ≤ k+1) : before q k t i j = 0 := by
  obtain ⟨u,f⟩ := wide_index w a b c
  have h := gap_at z (.inr (.inr (.inl u)))
  simp only [gapEntry,f,ite_eq_left e] at h
  exact h

theorem gap_tip (z : gapRead n q = 0) (w : i+j+k+d=n) (a : 3*i < j)
    (b : j ≤ k+1) (c : k+2 ≤ d) : commFace q d i j k = 0 := by
  rcases le_or_gt (j+2) k with t|t
  · obtain ⟨u,f⟩ := wide_index w a t (by omega)
    have h := gap_at z (.inr (.inr (.inl u)))
    simp only [gapEntry,f,ite_eq_right (show ¬d≤k+1 by omega)] at h
    exact h
  obtain ⟨u,f⟩ := strip_index w a b t c
  have h := gap_at z (.inr (.inr (.inr u)))
  simp only [gapEntry,f] at h
  exact h

#print axioms TasakaFour.Column.Recovery.gap_count
#print axioms TasakaFour.Column.Recovery.gap_tip

end
end TasakaFour.Column.Recovery
