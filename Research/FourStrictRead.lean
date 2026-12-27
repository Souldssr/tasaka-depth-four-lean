import FourStrictPrice

/-! # Exclusion of a strict final maximum with a bounded number of readings -/
namespace TasakaFour.Column.Recovery
noncomputable section
open Finset LinearMap
variable {n : ℕ} {p q : Rows n}
open Module
variable {A B C D : ℕ}

abbrev Report (n : ℕ) := Label n → ℚ × ℚ × ℚ

def strictRead (n : ℕ) : Rows n →ₗ[ℚ] Report n where
  toFun q u :=
    let t := unpack u
    (values q t.1 t.2.1 t.2.2.1 t.2.2.2,
     leftFace q (t.2.2.2-1) t.1 (t.2.1+1) t.2.2.1,
     rightFace q (t.2.2.2-1) t.1 (t.2.1+1) t.2.2.1)
  map_add' q r := by
    funext u
    simp only [Pi.add_apply,Prod.mk_add_mk,leftFace,rightFace,values_add,Prod.mk.injEq]
    constructor
    · trivial
    constructor <;> ring
  map_smul' c q := by
    funext u
    simp only [Pi.smul_apply,RingHom.id_apply,Prod.smul_mk,leftFace,rightFace,values_smul,
      smul_eq_mul,Prod.mk.injEq]
    constructor
    · trivial
    constructor <;> ring

theorem report_dim (n : ℕ) : finrank ℚ (Report n) = 3*price n := by
  unfold Report
  rw [Module.finrank_pi_fintype]
  simp only [Module.finrank_prod,Module.finrank_self,sum_const,card_univ,smul_eq_mul,card_label]
  ring

theorem read_sorted (z : strictRead n q = 0)
    {i j k : ℕ} (ij : i ≤ j) (jk : j ≤ k) (kd : k < D) : values q i j k D = 0 := by
  by_cases ht : i+j+k+D=n
  · obtain ⟨u,e⟩ := sorted_index ht ij jk kd
    have t := congrArg Prod.fst (congrFun z u)
    simp only [strictRead,LinearMap.coe_mk,AddHom.coe_mk,e] at t
    exact t
  exact off_weight _ _ _ _ _ ht

theorem read_edge (z : strictRead n q = 0)
    {i j k : ℕ} (ij : i < j) (jk : j ≤ k+1) (kd : k ≤ D) :
    leftFace q D i j k = 0 ∧ rightFace q D i j k = 0 := by
  by_cases ht : i+j+k+D=n
  · obtain ⟨u,e⟩ := edge_index ht ij jk kd
    have t := congrArg Prod.snd (congrFun z u)
    simp only [strictRead,LinearMap.coe_mk,AddHom.coe_mk,e,Nat.add_sub_cancel,
      show j-1+1=j by omega] at t
    exact ⟨congrArg Prod.fst t,congrArg Prod.snd t⟩
  unfold leftFace rightFace
  rw [off_weight _ _ _ _ _ ht,off_weight _ _ _ _ _ (by omega),
    off_weight _ _ _ _ _ (by omega),off_weight _ _ _ _ _ (by omega)]
  exact ⟨sub_zero _,sub_zero _⟩

theorem read_edges (z : strictRead n q = 0) (p : Peaks q A B C D) (ha : A ≤ D)
    (hc : C ≤ D) : edgeRead (leftFace q D) ∧ edgeRead (rightFace q D) := by
  constructor
  · intro i j k ij jk
    by_cases e : k ≤ D
    · exact (read_edge z ij jk e).1
    have x (i j : ℕ) : values q i j k D = 0 :=
      not_not.mp fun ne => e ((p.val _ _ _ _ ne).2.2.1.trans hc)
    rw [leftFace,x,x,sub_zero]
  intro i j k ij jk
  by_cases e : k ≤ D
  · exact (read_edge z ij jk e).2
  have x (i j : ℕ) : values q k i j D = 0 :=
    not_not.mp fun ne => e ((p.val _ _ _ _ ne).1.trans ha)
  rw [rightFace,x,x,sub_zero]

theorem no_strict (hz : Vanishes (Z n) q) (z : strictRead n q = 0)
    (p : Peaks q A B C D) (ha : A ≤ D) : C = D := by
  rcases (p.caps hz).2.eq_or_lt with hd|hd
  · exact hd
  obtain ⟨u,v⟩ := read_edges z p ha hd.le
  obtain ⟨i,j,k,a,b,ne⟩ := sorted_last hz p hd u v
  exact (ne (read_sorted z a b (lt_of_le_of_lt (p.val i j k D ne).2.2.1 hd))).elim

theorem read_comm (hz : Vanishes (Z n) q) (z : strictRead n q = 0)
    (p : Peaks q A B C D) (ha : A ≤ D) (hb : B < D) :
    ∀ i j k, frontComm (values q) i j k D = 0 := by
  obtain ⟨u,v⟩ := read_edges z p ha (p.caps hz).2
  apply face_comm_zero hz p hb
  intro i j k ij jk
  have l := u _ _ _ ij jk
  have r := v _ _ _ ij jk
  unfold commFace frontComm
  unfold leftFace at l
  unfold rightFace at r
  linear_combination l+r

#print axioms TasakaFour.Column.Recovery.report_dim
#print axioms TasakaFour.Column.Recovery.no_strict
#print axioms TasakaFour.Column.Recovery.read_comm

end
end TasakaFour.Column.Recovery
