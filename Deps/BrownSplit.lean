import BrownRank

/- Split the unprojected kernel using the (1,2)-unshuffle. -/
namespace BrownThree
noncomputable section
open Finset LinearMap
variable {n : ℕ}

def exchange (n : ℕ) : Idx n ≃ Idx n where
  toFun u := ⟨u.b,u.a,u.c,by have := u.total; omega⟩
  invFun u := ⟨u.b,u.a,u.c,by have := u.total; omega⟩
  left_inv _ := rfl
  right_inv _ := rfl

def rotate (n : ℕ) : Idx n ≃ Idx n where
  toFun u := ⟨u.b,u.c,u.a,by have := u.total; omega⟩
  invFun u := ⟨u.c,u.a,u.b,by have := u.total; omega⟩
  left_inv _ := rfl
  right_inv _ := rfl

def delta (n : ℕ) : Coeff n →ₗ[ℚ] Coeff n where
  toFun r u := r u + r (exchange n u) + r (rotate n u)
  map_add' r s := by funext u; simp only [Pi.add_apply]; ring
  map_smul' t r := by
    funext u
    simp only [RingHom.id_apply,Pi.smul_apply,smul_eq_mul,mul_add]

def pairRow (u : Idx n) : Tri := fun x y z => powE u.a x * two u.b u.c y z
def pair (n : ℕ) : Coeff n →ₗ[ℚ] Tri := combine pairRow
def vp (n : ℕ) := ker (pair n)
def lie (n : ℕ) := ker (delta n)
def inner (n : ℕ) := ker (full n) ⊓ lie n

private theorem combine_delta (r : Coeff n) (b : Idx n → Tri) (x y z : ℂ) :
    combine b (delta n r) x y z =
      ∑ u : Idx n, (r u : ℂ) *
        (b u x y z + b ((exchange n).symm u) x y z + b ((rotate n).symm u) x y z) := by
  have reindex (e : Idx n ≃ Idx n) :
      (∑ u, (r (e u) : ℂ) * b u x y z) =
        ∑ u, (r u : ℂ) * b (e.symm u) x y z := by
    simpa only [e.symm_apply_apply] using
      e.sum_comp (fun u => (r u : ℂ) * b (e.symm u) x y z)
  simp only [combine_eval,delta,LinearMap.coe_mk,AddHom.coe_mk,
    Rat.cast_add,add_mul,mul_add,sum_add_distrib,reindex]

theorem split_full (r : Coeff n) :
    split3 (full n r) = pair n (delta n r) := by
  funext x y z
  rw [pair,combine_delta]
  simp only [split3,full,combine_eval,← sum_add_distrib,← mul_add]
  apply sum_congr rfl
  intro u _
  exact congrArg (fun t => (r u : ℂ) * t) (split_three u.a u.b u.c x y z)

theorem split_encode (r : Coeff n) :
    split3 (encode n r) = encode n (delta n r) := by
  funext x y z
  rw [encode,combine_delta]
  simp only [split3,combine_eval,← sum_add_distrib,← mul_add]
  apply sum_congr rfl
  intro u _
  change (r u : ℂ) * (powE u.a x * (powE u.b y * powE u.c z) +
    powE u.a y * (powE u.b x * powE u.c z) + powE u.a y * (powE u.b z * powE u.c x)) =
    (r u : ℂ) * (powE u.a x * (powE u.b y * powE u.c z) +
    powE u.b x * (powE u.a y * powE u.c z) + powE u.c x * (powE u.a y * powE u.b z))
  ring

theorem pair_eval (r : Coeff n) (x y z : ℂ) :
    pair n r x y z = encode n r x y z + encode n r x (y-z) y - encode n r x (y-z) z := by
  simp only [pair,encode,combine_eval,← sum_add_distrib,← sum_sub_distrib]
  apply sum_congr rfl
  intro u _
  unfold pairRow two mon
  ring

theorem skew_of_vp {r : Coeff n} (h : r ∈ vp n) (x y z : ℂ) :
    encode n r x y z + encode n r x z y = 0 := by
  have hh : pair n r = 0 := h
  have eq (a : ℂ) : encode n r x (z-y) a = encode n r x (y-z) a := by
    simp only [encode,combine_eval,mon,powE_swap _ y z]
  have t := pair_eval r x y z
  have s := pair_eval r x z y
  rw [hh,Pi.zero_apply,Pi.zero_apply,Pi.zero_apply] at t
  rw [hh,Pi.zero_apply,Pi.zero_apply,Pi.zero_apply,eq,eq] at s
  linear_combination -t - s

theorem mem_vp_iff (r : Coeff n) :
    r ∈ vp n ↔
      (∀ x y z, encode n r x y z + encode n r x z y = 0) ∧
      (∀ x y z, encode n r x y z + encode n r x (z-y) y + encode n r x z (y-z) = 0) := by
  have eq (x y z : ℂ) : encode n r x (z-y) y = encode n r x (y-z) y := by
    simp only [encode,combine_eval,mon,powE_swap _ y z]
  constructor
  · intro h
    refine ⟨skew_of_vp h, ?_⟩
    intro x y z
    have hh : pair n r = 0 := h
    have t := pair_eval r x y z
    rw [hh,Pi.zero_apply,Pi.zero_apply,Pi.zero_apply] at t
    rw [eq]
    linear_combination -t + skew_of_vp h x (y-z) z
  · rintro ⟨hs,hp⟩
    change pair n r = 0
    funext x y z
    have t := hp x y z
    rw [eq] at t
    rw [pair_eval,Pi.zero_apply,Pi.zero_apply,Pi.zero_apply]
    linear_combination t - hs x (y-z) z

theorem delta_vp {r : Coeff n} (h : r ∈ vp n) : delta n r = r := by
  apply encode_inj
  rw [← split_encode]
  funext x y z
  unfold split3
  linear_combination skew_of_vp h y x z

theorem full_vp (n : ℕ) : vp n ≤ ker (full n) := by
  intro r h
  have hp : pair n r = 0 := h
  change full n r = 0
  funext x y z
  have eval : full n r x y z =
      pair n r x y z + (pair n r (x-y) x z - pair n r (x-y) y z) +
        (pair n r (y-z) x y - pair n r (y-z) x z) := by
    simp only [full,pair,combine_eval,← sum_add_distrib,← sum_sub_distrib]
    apply sum_congr rfl
    intro u _
    unfold row three insertOne pairRow
    ring
  rw [eval,hp]
  simp

theorem full_split (n : ℕ) : ker (full n) = vp n ⊔ inner n := by
  apply le_antisymm
  · intro r hr
    have hd : delta n r ∈ vp n := by
      change pair n (delta n r) = 0
      rw [← split_full, show full n r = 0 from hr]
      funext x y z
      simp [split3]
    refine Submodule.mem_sup.mpr ⟨delta n r,hd,r - delta n r,?_,by abel⟩
    refine ⟨(ker (full n)).sub_mem hr (full_vp n hd),?_⟩
    change delta n (r - delta n r) = 0
    rw [map_sub,delta_vp hd,sub_self]
  · exact sup_le (full_vp n) inf_le_left

theorem split_disjoint (n : ℕ) : Disjoint (vp n) (inner n) := by
  rw [Submodule.disjoint_def]
  intro r h g
  exact (delta_vp h).symm.trans (show delta n r = 0 from g.2)

end
end BrownThree
