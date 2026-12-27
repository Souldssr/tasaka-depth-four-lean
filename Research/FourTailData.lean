import FourHeadData

/-! # Collecting the two period tests by the marked position -/
namespace TasakaFour.Column.Curvature
noncomputable section
open Finset LinearMap
variable {n : ℕ} {q : Rows n} {f : Tensor}
open BrownThree Module
variable {s t : ℕ}
open FaceConditions Recovery
variable {P W : Triple.Form} {l : ℕ}
variable {F G : Tensor}
variable {A B C D m d r k : ℕ}

def startR (n m : ℕ) := n+2-2*m
def stopR (a n m : ℕ) := (4*(n-m)+a)/(a+4)
def bill (a n m : ℕ) := rowSize (stopR a n m) - rowSize (startR n m)
abbrev OnFace (a n m : ℕ) :=
  (i : Fin (stopR a n m - startR n m)) → Packet (startR n m + i.val + 1)
abbrev TailData (n m : ℕ) := OnFace 3 n m × OnFace 9 n (m+1)

theorem onFace_dim (a n m : ℕ) : finrank ℚ (OnFace a n m) = bill a n m := by
  rw [Module.finrank_pi_fintype]
  simp only [packet_dim,show ∀ i : ℕ, i+1-2=i-1 by intro i; omega]
  rw [Fin.sum_univ_eq_sum_range (fun i => 1+periodDim (startR n m + i - 1))]
  unfold bill rowSize
  rcases le_total (startR n m) (stopR a n m) with h|h
  · obtain ⟨v,hv⟩ := Nat.exists_eq_add_of_le h
    rw [hv,Nat.add_sub_cancel_left,sum_range_add]
    exact (Nat.add_sub_cancel_left _ _).symm
  rw [Nat.sub_eq_zero_of_le h,sum_range_zero]
  symm
  apply Nat.sub_eq_zero_of_le
  exact sum_le_sum_of_subset (range_mono h)

def justFront (f : Tensor) (m : ℕ) : Triple.Form :=
  fun i j k => frontComm f i j k m

def readFront (n m k : ℕ) : Rows n →ₗ[ℚ] Slice where
  toFun q := level (justFront (values q) m) k
  map_add' q w := by
    funext i j
    simp only [level,justFront,frontComm,Pi.add_apply,values_add]
    ring
  map_smul' a q := by
    funext i j
    simp only [level,justFront,frontComm,Pi.smul_apply,RingHom.id_apply,smul_eq_mul,values_smul]
    ring

def readMarked (n m : ℕ) : Rows n →ₗ[ℚ] OnFace 3 n m :=
  LinearMap.pi fun u =>
    let r := startR n m + u.val + 1
    (stamp r).comp (readFront n m (n-m-r))

def readLedge (n d : ℕ) : Rows n →ₗ[ℚ] OnFace 9 n d :=
  LinearMap.pi fun u =>
    let r := startR n d + u.val + 1
    let k := n-d-r
    (probeUpper n k r).prod ((LinearMap.snd _ _ _).comp ((stamp r).comp (probeBefore n k r)))

def readTail (n m : ℕ) : Rows n →ₗ[ℚ] TailData n m :=
  (readMarked n m).prod (readLedge n (m+1))

theorem tail_dim (n m : ℕ) :
    finrank ℚ (TailData n m) = bill 3 n m + bill 9 n (m+1) := by
  rw [finrank_prod,onFace_dim,onFace_dim]

#print axioms TasakaFour.Column.Curvature.tail_dim
end
end TasakaFour.Column.Curvature
