import FourShortRows

/-! # Linear readings at a strict first maximum -/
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

def lengthAt (s m d : ℕ) := (s-d)/2 - headStart s m d

def headPrice (s m : ℕ) := ∑ d ∈ range s, lengthAt s m d
abbrev HeadData (s m : ℕ) := (d : Fin s) → Fin (lengthAt s m d.val) → ℚ

theorem head_dim (s m : ℕ) : finrank ℚ (HeadData s m) = headPrice s m := by
  rw [Module.finrank_pi_fintype]
  simp only [Module.finrank_pi,Fintype.card_fin]
  exact Fin.sum_univ_eq_sum_range (lengthAt s m) s

def readHead (n m : ℕ) : Rows n →ₗ[ℚ] HeadData (n-m) m where
  toFun q d u :=
    let i := headStart (n-m) m d.val + u.val
    lead (values q) m i (n-m-d.val-1-i) (d.val+1)
  map_add' q w := by
    funext d u
    simp only [lead,Pi.add_apply,values_add]
    ring
  map_smul' a q := by
    funext d u
    simp only [lead,Pi.smul_apply,RingHom.id_apply,smul_eq_mul,values_smul]
    ring

theorem readHead_zero (z : readHead n m q = 0) :
    ShortRows (n-m) m (lead (values q) m) := by
  intro d i j e h u
  let l := headStart (n-m) m d
  have t : i-l < lengthAt (n-m) m d := by unfold lengthAt; unfold l; omega
  have v := congrFun (congrFun z ⟨d,by omega⟩) ⟨i-l,t⟩
  change lead (values q) m (l+(i-l)) (n-m-d-1-(l+(i-l))) (d+1) = 0 at v
  rwa [Nat.add_sub_of_le h,show n-m-d-1-i=j by omega] at v

theorem above_first (p : Peaks q A B C D) (h : A < m) : readHead n m q = 0 := by
  have z (a b c : ℕ) : values q m a b c = 0 := by
    by_contra u
    have := p.val _ _ _ _ u
    omega
  funext d u
  simp [readHead,lead,z]

theorem strict_detect (p : Peaks q A B C D) (e : Vanishes (Z n) q)
    (w : PairZero (values q)) (h : D < max A B) : readHead n A q ≠ 0 := by
  intro read
  obtain ⟨ab,t,_⟩ := strict_head p e w h
  obtain ⟨_,z⟩ := strict_bound p e w h
  have cd := (p.caps e).2
  have hit (i j k : ℕ) (u : lead (values q) A i j k ≠ 0) :
      A+i+j+k=n ∧ i ≤ C ∧ j ≤ C ∧ k ≤ D := by
    have r (i j : ℕ) (v : values q A i j k ≠ 0) :
        A+i+j+k=n ∧ i ≤ C ∧ j ≤ C ∧ k ≤ D := by
      have := (unbounded_box q) _ _ _ _ v
      have := p.val _ _ _ _ v
      have b : i ≤ C := le_of_not_gt fun g => v (z i j k g).1
      omega
    by_cases a : values q A i j k = 0
    · have := r j i (fun b => u (by rw [lead,a,b,sub_zero]))
      omega
    exact r i j a
  have y := t.split.short_zero (s:=n-A) (fun i j k v => by have := hit i j k v; omega)
    (fun i j k v => by have := hit i j k v; omega) (readHead_zero read)
  obtain ⟨v,hv,u⟩ := p.first
  have b := (t.zero y v.b v.c v.d).1
  rw [← u,values_at] at b
  exact hv b

#print axioms TasakaFour.Column.Curvature.head_dim
#print axioms TasakaFour.Column.Curvature.strict_detect
end
end TasakaFour.Column.Curvature
