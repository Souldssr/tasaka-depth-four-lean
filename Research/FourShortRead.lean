import FourTipCost

/-! # Two full readings and the shorter test for Jacobi tensors -/
namespace TasakaFour.Column.Recovery
noncomputable section
open Finset LinearMap
variable {n : ℕ} {q : Rows n}
open FaceConditions
variable {s m : ℕ} {F : Triple.Form}
open Module
variable {A B C D : ℕ}

abbrev ShortReport (n : ℕ) := (Label n → ℚ × ℚ) × (Tip n → ℚ)

def shortRead (n : ℕ) : Rows n →ₗ[ℚ] ShortReport n where
  toFun q :=
    ((fun u =>
       let t := unpack u
       (values q t.1 t.2.1 t.2.2.1 t.2.2.2,
        leftFace q (t.2.2.2-1) t.1 (t.2.1+1) t.2.2.1)),
     fun u =>
       let t := decodeTip u
       commFace q t.2.2.2 t.1 t.2.1 t.2.2.1)
  map_add' q r := by
    apply Prod.ext <;> funext u <;>
      simp only [Pi.add_apply,Prod.mk_add_mk,leftFace,
        commFace,frontComm,values_add,Prod.mk.injEq]
    · exact ⟨trivial,by ring⟩
    · ring
  map_smul' c q := by
    apply Prod.ext <;> funext u <;>
      simp only [Pi.smul_apply,RingHom.id_apply,Prod.smul_mk,
        leftFace,commFace,frontComm,values_smul,smul_eq_mul,Prod.mk.injEq]
    · exact ⟨trivial,by ring⟩
    · ring

theorem short_dim (n : ℕ) : finrank ℚ (ShortReport n) = 2*price n + tipCost n := by
  unfold ShortReport
  rw [Module.finrank_prod,Module.finrank_pi_fintype,finrank_pi]
  simp only [Module.finrank_prod,Module.finrank_self,sum_const,card_univ,smul_eq_mul,
    card_label,card_tip]
  ring

theorem short_sorted (z : shortRead n q = 0)
    {i j k : ℕ} (ij : i ≤ j) (jk : j ≤ k) (kd : k < D) : values q i j k D = 0 := by
  by_cases ht : i+j+k+D=n
  · obtain ⟨u,e⟩ := sorted_index ht ij jk kd
    have t := congrArg Prod.fst (congrFun (congrArg Prod.fst z) u)
    simp only [shortRead,LinearMap.coe_mk,AddHom.coe_mk,e] at t
    exact t
  exact off_weight _ _ _ _ _ ht

theorem short_left (z : shortRead n q = 0) (p : Peaks q A B C D) (hc : C ≤ D) :
    edgeRead (leftFace q D) := by
  intro i j k ij jk
  by_cases kd : k ≤ D
  · by_cases ht : i+j+k+D=n
    · obtain ⟨u,e⟩ := edge_index ht ij jk kd
      have t := congrArg Prod.snd (congrFun (congrArg Prod.fst z) u)
      simp only [shortRead,LinearMap.coe_mk,AddHom.coe_mk,e,Nat.add_sub_cancel,
        show j-1+1=j by omega] at t
      exact t
    rw [leftFace,off_weight _ _ _ _ _ ht,off_weight _ _ _ _ _ (by omega),sub_zero]
  have x (i j : ℕ) : values q i j k D = 0 :=
    not_not.mp fun ne => kd ((p.val _ _ _ _ ne).2.2.1.trans hc)
  rw [leftFace,x,x,sub_zero]

theorem comm_split (q : Rows n) (d i j k : ℕ) :
    commFace q d i j k = leftFace q d i j k + rightFace q d i j k := by
  unfold commFace frontComm leftFace rightFace
  ring

theorem short_tip (z : shortRead n q = 0) (p : Peaks q A B C D) (ha : A ≤ D) (hc : C ≤ D)
    (t : TriJac (n-D) (commFace q D)) : ∀ i j k, commFace q D i j k = 0 := by
  by_contra! bad
  obtain ⟨i,j,k,_,ij,jk,ne⟩ := t.quarter bad
  have hz : i+j+k+D=n ∧ k ≤ D := by
    by_contra u
    have x (a b : ℕ) (e : a+b=i+j) : values q a b k D = 0 := by
      by_contra w
      have := (unbounded_box q _ _ _ _ w).1
      have := p.val _ _ _ _ w
      omega
    have y (a b : ℕ) (e : a+b=i+j) : values q k a b D = 0 := by
      by_contra w
      have := (unbounded_box q _ _ _ _ w).1
      have := p.val _ _ _ _ w
      omega
    exact ne (by rw [commFace,frontComm,x _ _ rfl,x j i (by omega),y _ _ rfl,
      y j i (by omega)]; ring)
  obtain ⟨u,e⟩ := tip_index hz.1 ij jk hz.2
  have w := congrFun (congrArg Prod.snd z) u
  simp only [shortRead,LinearMap.coe_mk,AddHom.coe_mk,e] at w
  exact ne w

#print axioms TasakaFour.Column.Recovery.short_dim
#print axioms TasakaFour.Column.Recovery.short_tip

end
end TasakaFour.Column.Recovery
