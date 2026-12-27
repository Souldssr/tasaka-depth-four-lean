import FourRimIndex

/-! # The linear test on one face, with its exact target dimension -/
namespace TasakaFour.Column.Recovery
noncomputable section
open Finset LinearMap
variable {n : ℕ} {q : Rows n}
open FaceConditions
variable {s m : ℕ} {F : Triple.Form}
variable {A B C D : ℕ}
open BrownThree

open Module

def startAt (s d : ℕ) := min (s-d) ((4*s+3)/7)

abbrev Segment (s d : ℕ) :=
  (i : Fin ((4*s+3)/7 - startAt s d)) → Packet (startAt s d+i.val+1)

def segCost (s d : ℕ) := rowSize ((4*s+3)/7) - rowSize (startAt s d)

theorem segment_dim (s d : ℕ) : finrank ℚ (Segment s d) = segCost s d := by
  rw [Module.finrank_pi_fintype]
  simp only [packet_dim,show ∀ i : ℕ, i+1-2=i-1 by intro i; omega]
  rw [Fin.sum_univ_eq_sum_range (fun i => 1+periodDim (startAt s d+i-1))]
  have h : startAt s d ≤ (4*s+3)/7 := min_le_right (s-d) ((4*s+3)/7)
  have e := Finset.sum_range_add (fun i => 1+periodDim (i-1)) (startAt s d)
    ((4*s+3)/7 - startAt s d)
  rw [Nat.add_sub_of_le h] at e
  rw [segCost,rowSize,rowSize,e,Nat.add_sub_cancel_left]

def segmentRead (n s d : ℕ) : Rows n →ₗ[ℚ] Segment s d :=
  LinearMap.pi fun i =>
    let r := startAt s d + i.val + 1
    (stamp r).comp (panelMap n (s-r) d)

theorem segment_zero (wt : s+D=n) (z : segmentRead n s D q = 0) : PanelsZero q D := by
  intro r k e a b c
  have v : startAt s D < r := by unfold startAt; omega
  let i : Fin ((4*s+3)/7 - startAt s D) := ⟨r-startAt s D-1,by omega⟩
  have h := congrFun z i
  change stamp (startAt s D+i.val+1) (panelMap n (s-(startAt s D+i.val+1)) D q) = 0 at h
  rwa [show startAt s D+i.val+1=r by unfold i; dsimp; omega,show s-r=k by omega] at h

abbrev FaceReport (s d l : ℕ) :=
  (FrontSlot s d l → ℚ) × (Fin (sortCost s l) → ℚ) × Segment s d

def faceCost (s d l : ℕ) := frontCost s d l + (sortCost s l + segCost s d)

theorem face_dim (s d l : ℕ) : finrank ℚ (FaceReport s d l) = faceCost s d l := by
  rw [Module.finrank_prod,Module.finrank_prod,finrank_pi,finrank_pi,Fintype.card_fin,
    front_card,segment_dim,faceCost]

def frontProbe (n s d l : ℕ) : Rows n →ₗ[ℚ] (FrontSlot s d l → ℚ) where
  toFun q u :=
    let v := unfront s d l u
    leftFace q d v.1 v.2 (s-(v.1+v.2))
  map_add' q r := by
    funext u
    simp only [Pi.add_apply,leftFace,values_add]
    ring
  map_smul' x q := by
    funext u
    simp only [Pi.smul_apply,RingHom.id_apply,leftFace,values_smul,smul_eq_mul]
    ring

def sortProbe (n s d l : ℕ) : Rows n →ₗ[ℚ] (Fin (sortCost s l) → ℚ) where
  toFun q u :=
    let v := (sort_exists s l).choose u
    values q v.1 v.2 (s-(v.1+v.2)) d
  map_add' q r := by funext u; rw [values_add]; rfl
  map_smul' x q := by funext u; rw [values_smul]; rfl

def faceProbe (n s d l : ℕ) : Rows n →ₗ[ℚ] FaceReport s d l :=
  (frontProbe n s d l).prod ((sortProbe n s d l).prod (segmentRead n s d))

theorem face_zero (wt : s+D=n) (z : faceProbe n s D (cutIndex n D) q = 0) :
    FrontRead q D ∧ SortRead q D ∧ PanelsZero q D := by
  refine ⟨?_,?_,segment_zero wt (congrArg Prod.snd (congrArg Prod.snd z))⟩
  · intro i j k e ij lj v
    obtain ⟨u,t⟩ := locate_front (s:=s) (by omega) ij lj v
    have h := congrFun (congrArg Prod.fst z) u
    change frontProbe n s D (cutIndex n D) q u = 0 at h
    simp only [frontProbe,LinearMap.coe_mk,AddHom.coe_mk,t,
      show s-(i+j)=k by omega] at h
    exact h
  · intro i j k e a b c
    obtain ⟨u,t⟩ := (sort_exists s (cutIndex n D)).choose_spec i j k (by omega) a b c
    have h := congrFun (congrArg Prod.fst (congrArg Prod.snd z)) u
    change sortProbe n s D (cutIndex n D) q u = 0 at h
    simp only [sortProbe,LinearMap.coe_mk,AddHom.coe_mk,t,
      show s-(i+j)=k by omega] at h
    exact h

#print axioms TasakaFour.Column.Recovery.face_dim
#print axioms TasakaFour.Column.Recovery.face_zero


end
end TasakaFour.Column.Recovery
