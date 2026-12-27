import FourPacketCost

/-! # A common test for the third and the last face

The same Jacobi component is recorded for every (k,d). If k
is larger than the first support bound, its second summand vanishes
and this is also the reading just below a potential third maximum.
-/
namespace TasakaFour.Column.Recovery
noncomputable section
open Finset LinearMap
variable {n : ℕ} {q : Rows n}
open FaceConditions
variable {s m : ℕ} {F : Triple.Form}
variable {A B C D : ℕ}
open Module

def panelMap (n k d : ℕ) : Rows n →ₗ[ℚ] Slice where
  toFun q := level (commFace q d) k
  map_add' q r := by
    funext i j
    simp only [level,commFace,frontComm,Pi.add_apply,values_add]
    ring
  map_smul' c q := by
    funext i j
    simp only [level,commFace,frontComm,Pi.smul_apply,
      RingHom.id_apply,smul_eq_mul,values_smul]
    ring

def storePanel (n a r : ℕ) : Rows n →ₗ[ℚ] Packet r :=
  let d := a+1-7*r/4
  (stamp r).comp (panelMap n (n-r-d) d)

def storeAll (n : ℕ) : Rows n →ₗ[ℚ] Packets n :=
  LinearMap.pi fun a => LinearMap.pi fun i => storePanel n a.val (i.val+1)

abbrev Record (n : ℕ) := ((Label (n-2) ⊕ Label (n-3)) → ℚ) × Packets n

def onBoundary (q : Rows n) : (Label (n-2) ⊕ Label (n-3)) → ℚ
  | .inl u =>
    let t := unpack u
    values q t.1 t.2.1 t.2.2.1 (t.2.2.2+2)
  | .inr u =>
    let t := unpack u
    leftFace q (t.2.2.2+2) t.1 (t.2.1+1) t.2.2.1

def boundaryMap (n : ℕ) : Rows n →ₗ[ℚ] ((Label (n-2) ⊕ Label (n-3)) → ℚ) where
  toFun := onBoundary
  map_add' q r := by
    funext u
    rcases u with u|u <;> simp only [onBoundary,Pi.add_apply,leftFace,values_add]
    ring
  map_smul' c q := by
    funext u
    rcases u with u|u <;> simp only [onBoundary,Pi.smul_apply,RingHom.id_apply,leftFace,
        values_smul,smul_eq_mul]
    ring

def record (n : ℕ) : Rows n →ₗ[ℚ] Record n := (boundaryMap n).prod (storeAll n)

theorem record_dim (hn : 48 ≤ n) : finrank ℚ (Record n) ≤ countOOS n := by
  rw [Module.finrank_prod,packets_dim,finrank_pi,Fintype.card_sum,card_label,card_label]
  exact packet_fits hn

theorem record_panel (z : record n q = 0) {r k d : ℕ}
    (wt : r+k+d=n) (pos : 0<r) (dp : 0<d) (sz : 3*r<4*(k+1)) :
    stamp r (panelMap n k d q) = 0 := by
  obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero pos.ne'
  let a := 7*(i+1)/4+d-1
  have ha : a<n := by unfold a; omega
  have hi : i<(4*a+3)/7 := by unfold a; omega
  have t := congrFun (congrFun (congrArg Prod.snd z) ⟨a,ha⟩) ⟨i,hi⟩
  change storePanel n a (i+1) q = 0 at t
  rwa [storePanel,show a+1-7*(i+1)/4=d by unfold a; omega,
    show n-(i+1)-d=k by omega,comp_apply] at t

theorem record_sorted (z : record n q = 0) {i j k : ℕ}
    (a : i ≤ j) (b : j ≤ k) (c : k+3 ≤ D) :
    values q i j k D = 0 := by
  by_cases w : i+j+k+D=n
  · obtain ⟨u,f⟩ := sorted_index (n:=n-2) (i:=i) (j:=j) (k:=k) (d:=D-2)
      (by omega) a b (by omega)
    have h : onBoundary q (.inl u) = 0 := congrFun (congrArg Prod.fst z) (.inl u)
    simp only [onBoundary,f,show D-2+2=D by omega] at h
    exact h
  exact off_weight _ _ _ _ _ w

theorem record_left (z : record n q = 0) {i j k : ℕ}
    (a : i < j) (b : j ≤ k+1) (c : k+3 ≤ D) :
    leftFace q D i j k = 0 := by
  by_cases w : i+j+k+D=n
  · obtain ⟨u,f⟩ := edge_index (n:=n-3) (i:=i) (j:=j) (k:=k) (d:=D-3)
      (by omega) a b (by omega)
    have h : onBoundary q (.inr u) = 0 := congrFun (congrArg Prod.fst z) (.inr u)
    simp only [onBoundary,f,show D-3+1+2=D by omega,show j-1+1=j by omega] at h
    exact h
  rw [leftFace,off_weight _ _ _ _ _ w,off_weight _ j i k D (by omega),sub_zero]

#print axioms TasakaFour.Column.Recovery.record_dim
#print axioms TasakaFour.Column.Recovery.record_panel


end
end TasakaFour.Column.Recovery
