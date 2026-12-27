import FourCorner

/-!
# Indexing the independent corner values

Write n=2h+e with e equal to 0 or 1. At D=h-k the ordered
indices are x=k-t and i=k+e+t. The bound on i becomes
4k+3t+3e+3 ≤ h.
-/
namespace TasakaFour.Column.Recovery
noncomputable section
open Finset LinearMap
variable {n : ℕ} {q : Rows n}
open FaceConditions
variable {s m : ℕ} {F : Triple.Form}
variable {A B C D : ℕ}

def cornerLimit (n : ℕ) := (n+2)/8
def cornerWidth (n k : ℕ) := min (k+1) ((n/2-4*k-3*(n%2))/3)
abbrev CornerIndex (n : ℕ) := (k : Fin (cornerLimit n)) × Fin (cornerWidth n k.val)

def cornerCount (n : ℕ) : ℕ → ℕ
  | 0 => 0
  | k+1 => cornerCount n k + cornerWidth n k

def cornerCost (n : ℕ) := cornerCount n (cornerLimit n)

theorem corner_card (n : ℕ) : Fintype.card (CornerIndex n) = cornerCost n := by
  simp only [CornerIndex,Fintype.card_sigma,Fintype.card_fin,
    Fin.sum_univ_eq_sum_range (cornerWidth n),cornerCost]
  generalize cornerLimit n = r
  induction r with
  | zero => simp [cornerCount]
  | succ r ih => rw [sum_range_succ,ih,cornerCount]

theorem corner_bound (n : ℕ) : 128*cornerCost n ≤ (n+2)*(n+10) := by
  have ub (k : ℕ) : 2*cornerCount n k ≤ k*(k+1) := by
    induction k with
    | zero => simp [cornerCount]
    | succ k ih =>
      rw [cornerCount]
      have h : cornerWidth n k ≤ k+1 := min_le_left _ _
      nlinarith only [h,ih]
  have le : 8*cornerLimit n ≤ n+2 := by unfold cornerLimit; omega
  unfold cornerCost
  nlinarith only [ub (cornerLimit n),le,Nat.pow_le_pow_left le 2]

def cornerRead (n : ℕ) : Rows n →ₗ[ℚ] (CornerIndex n → ℚ) where
  toFun q u := values q (u.1.val-u.2.val) (n/2-u.1.val)
      (u.1.val+n%2+u.2.val) (n/2-u.1.val)
  map_add' q r := by funext u; rw [values_add]; rfl
  map_smul' c q := by funext u; rw [values_smul]; rfl

theorem corner_value (h : cornerRead n q = 0) {x i : ℕ}
    (wt : x+i+2*D=n) (le : x ≤ i) (hi : 3*i+3≤D) :
    values q x D i D = 0 := by
  let k := n/2-D
  let t := k-x
  have lk : k < cornerLimit n := by unfold k cornerLimit; omega
  have lt : t < cornerWidth n k := by unfold t k cornerWidth; omega
  have h := congrFun h ⟨⟨k,lk⟩,⟨t,lt⟩⟩
  change values q (k-t) (n/2-k) (k+n%2+t) (n/2-k) = 0 at h
  unfold t k at h
  rwa [show n/2-D-(n/2-D-x)=x by omega,show n/2-(n/2-D)=D by omega,
    show n/2-D+n%2+(n/2-D-x)=i by omega] at h

#print axioms TasakaFour.Column.Recovery.corner_bound
#print axioms TasakaFour.Column.Recovery.corner_value


end
end TasakaFour.Column.Recovery
