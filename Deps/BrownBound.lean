import BrownRepresent
import Mathlib.LinearAlgebra.Dual.Lemmas

/- The dimension bound for the unprojected depth-three relations.
   The proof uses the decomposition obtained from commuting differences. -/
namespace BrownThree
noncomputable section
open LinearMap Module
variable {n d : ℕ}

def Y (n : ℕ) := (full n).domRestrict (lie n)

theorem ihara_mem (i j k : ℕ) (h : i+j+k=n) :
    iharaThree i j k ∈ range (Y n) := by
  let u : Idx n := ⟨i,j,k,h⟩
  let r : Coeff n := Pi.single u 1
  have t : commutator n r ∈ lie n := by
    rw [lie_eq_range]
    exact ⟨r,rfl⟩
  refine ⟨⟨_,t⟩,?_⟩
  change full n (commutator n r) = _
  rw [full_commutator]
  funext x y z
  simp [combine_eval,r,Pi.single_apply,apply_ite Rat.cast,ite_mul,u]

def frontQ (d : ℕ) : front d →ₗ[ℚ] Q3 where
  toFun r := edge (ev0 d r.val)
  map_add' r s := by
    change edge (ev0 d (r.val+s.val)) = _
    rw [map_add]
    rfl
  map_smul' t r := by
    change edge (ev0 d (t • r.val)) = _
    rw [map_smul]
    rfl

theorem frontQ_inj : Function.Injective (frontQ d) := by
  intro u v h
  apply Subtype.ext
  apply ev0_inj
  change edge (ev0 d u.val) = edge (ev0 d v.val) at h
  simpa only [unedge_edge] using congrArg unedge h

theorem frontQ_H (r : front d) : H (2*d) (frontQ d r) := (ev0_H r.val).edge

def bothQ (d : ℕ) : (symmetric d × symmetric d) →ₗ[ℚ] Q3 where
  toFun r := vertex (ev0 d r.1.val) + edge (ev0 d r.2.val)
  map_add' r s := by
    change vertex (ev0 d (r.1.val+s.1.val)) + edge (ev0 d (r.2.val+s.2.val)) = _
    rw [map_add,map_add]
    funext x y z
    simp only [vertex,edge,Pi.add_apply]
    ring
  map_smul' t r := by
    change vertex (ev0 d (t • r.1.val)) + edge (ev0 d (t • r.2.val)) = _
    rw [map_smul,map_smul]
    funext x y z
    simp only [vertex,edge,Pi.add_apply,Pi.smul_apply,RingHom.id_apply,smul_add]

def pairing (n : ℕ) (g : front (n+3) →ₗ[ℚ] Dual ℚ Tri) :
    front (n+3) →ₗ[ℚ] Dual ℚ (range (Y n)) where
  toFun r := (g r).comp (toSides.comp (range (Y n)).subtype)
  map_add' r s := by rw [map_add]; rfl
  map_smul' t r := by rw [map_smul]; rfl

theorem pairing_kernel (g : front (n+3) →ₗ[ℚ] Dual ℚ Tri)
    (hg : ∀ r, polar (2*(n+3)) (g r) = frontQ (n+3) r) :
    range ((frontQ (n+3)).comp (ker (pairing n g)).subtype) ≤ range (bothQ (n+3)) := by
  rintro _ ⟨⟨r,hr⟩,rfl⟩
  have h : Kills n (g r) := by
    intro i j k t
    have ht : pairing n g r = 0 := hr
    exact DFunLike.congr_fun ht ⟨_,ihara_mem i j k t⟩
  have hq : Quad (frontQ (n+3) r) := (ev0_front r.property).edge
  have hp := frontQ_H r
  obtain ⟨a,b,ha,ta,hb,tb,eq⟩ := hq.decompose hp (h.defect_zero (hg r) hq hp)
  obtain ⟨u,rfl⟩ := ta.array ha
  obtain ⟨v,rfl⟩ := tb.array hb
  exact ⟨(u,v),eq.symm⟩

theorem Y_lower (n : ℕ) :
    finrank ℚ (front (n+3)) ≤ finrank ℚ (range (Y n)) +
      2 * finrank ℚ (symmetric (n+3)) := by
  obtain ⟨g,hg⟩ := polar_lift (frontQ (n+3)) (fun r => frontQ_H r)
  have h := Submodule.finrank_mono (pairing_kernel g hg)
  have a : Function.Injective ((frontQ (n+3)).comp (ker (pairing n g)).subtype) :=
    frontQ_inj.comp Subtype.val_injective
  rw [finrank_range_of_inj a] at h
  have b := h.trans (bothQ (n+3)).finrank_range_le
  rw [finrank_prod] at b
  have c := (range (pairing n g)).finrank_le
  rw [Subspace.dual_finrank_eq] at c
  have t := (pairing n g).finrank_range_add_finrank_ker
  omega

theorem restrict_nullity {V W : Type} [AddCommGroup V] [Module ℚ V]
    [AddCommGroup W] [Module ℚ W] (f : V →ₗ[ℚ] W) (p : Submodule ℚ V) :
    finrank ℚ (ker (f.domRestrict p)) = finrank ℚ (ker f ⊓ p : Submodule ℚ V) := by
  have e : (ker (f.domRestrict p)).map p.subtype = ker f ⊓ p := by
    ext x
    constructor
    · rintro ⟨y,hy,rfl⟩
      exact ⟨hy,y.property⟩
    · rintro ⟨hx,hp⟩
      exact ⟨⟨x,hp⟩,hx,rfl⟩
  rw [← e,Submodule.finrank_map_subtype_eq]

theorem Y_nullity (n : ℕ) :
    finrank ℚ (range (Y n)) + finrank ℚ (inner n) = finrank ℚ (lie n) := by
  rw [inner,← restrict_nullity]
  exact (Y n).finrank_range_add_finrank_ker

end
end BrownThree
