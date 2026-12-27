import FourUpperRead

/-! # Two families of period packets and their common dimension -/
namespace TasakaFour.Column.Curvature
noncomputable section
open Finset LinearMap
variable {n : ℕ} {q : Rows n} {f : Tensor}
open BrownThree Module
variable {s t : ℕ}
open FaceConditions Recovery
variable {P W : Triple.Form} {l : ℕ}
variable {A B C D k m r : ℕ}

def depth (a n k : ℕ) := min ((4*k+a)/a) (n-2*k-3)
abbrev Tests (a n : ℕ) := (k : Fin n) → (i : Fin (depth a n k.val)) → Packet (i.val+1)

def priceAt (a n : ℕ) := ∑ k ∈ Finset.range n, rowSize (depth a n k)

theorem tests_dim (a n : ℕ) : finrank ℚ (Tests a n) = priceAt a n := by
  rw [Module.finrank_pi_fintype]
  simp only [Module.finrank_pi_fintype,packet_dim,show ∀ i : ℕ, i+1-2=i-1 by intro i; omega]
  simp only [Fin.sum_univ_eq_sum_range (fun i => 1+periodDim (i-1))]
  exact Fin.sum_univ_eq_sum_range (fun k => rowSize (depth a n k)) n

def probeThird (n k r : ℕ) : Rows n →ₗ[ℚ] Slice where
  toFun q := level (mid (values q) (n-k-r)) k
  map_add' q w := by
    funext i j
    simp only [level,mid,between,Pi.add_apply,values_add]
    ring
  map_smul' a q := by
    funext i j
    simp only [level,mid,between,Pi.smul_apply,RingHom.id_apply,smul_eq_mul,values_smul]
    ring

def probeBefore (n k r : ℕ) : Rows n →ₗ[ℚ] Slice where
  toFun q := before q (n-k-r-1) (k+1)
  map_add' q w := by
    funext i j
    simp only [before,leftFace,Pi.add_apply,values_add]
    ring
  map_smul' a q := by
    funext i j
    simp only [before,leftFace,Pi.smul_apply,RingHom.id_apply,smul_eq_mul,values_smul]
    ring

def probeUpper (n k r : ℕ) : Rows n →ₗ[ℚ] ℚ where
  toFun q := values q 0 (r-1) k (n-k-r+1)
  map_add' _ _ := values_add _ _ _ _ _ _
  map_smul' _ _ := values_smul _ _ _ _ _ _

def observe (n : ℕ) : Rows n →ₗ[ℚ] Tests 3 n :=
  LinearMap.pi fun k => LinearMap.pi fun i =>
    (stamp (i.val+1)).comp (probeThird n k.val (i.val+1))

def observeTop (n : ℕ) : Rows n →ₗ[ℚ] Tests 9 n :=
  LinearMap.pi fun k => LinearMap.pi fun i =>
    (probeUpper n k.val (i.val+1)).prod
      ((LinearMap.snd _ _ _).comp ((stamp (i.val+1)).comp (probeBefore n k.val (i.val+1))))

theorem observe_zero (t : observe n q = 0) : ThirdRead q := by
  intro k d r sm pos kd hk
  obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show r ≠ 0 by omega)
  have h : i < depth 3 n k := by unfold depth; omega
  have z := congrFun (congrFun t ⟨k,by omega⟩) ⟨i,h⟩
  change stamp (i+1) (level (mid (values q) (n-k-(i+1))) k) = 0 at z
  rwa [show n-k-(i+1)=d by omega] at z

theorem observeTop_zero (t : observeTop n q = 0) : UpperRead q := by
  intro k d r sm pos kd hk
  obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show r ≠ 0 by omega)
  have h : i < depth 9 n k := by unfold depth; omega
  have z := congrFun (congrFun t ⟨k,by omega⟩) ⟨i,h⟩
  change (values q 0 (i+1-1) k (n-k-(i+1)+1),
    (stamp (i+1) (before q (n-k-(i+1)-1) (k+1))).2) = (0,0) at z
  rw [show n-k-(i+1)=d by omega] at z
  exact ⟨congrArg Prod.fst z,congrArg Prod.snd z⟩

#print axioms TasakaFour.Column.Curvature.tests_dim
#print axioms TasakaFour.Column.Curvature.observe_zero
#print axioms TasakaFour.Column.Curvature.observeTop_zero
end
end TasakaFour.Column.Curvature
