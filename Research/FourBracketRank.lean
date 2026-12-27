import FourBracketFace

/-!
# The contribution above the cutoff as a rank of Lie evaluations

We may retain only the brackets with the large entry in the first slot.
Their kernel inside the screened space is exactly the part in the low box.
-/
namespace TasakaFour.Column
noncomputable section
open LinearMap Module BrownThree
variable {n A B C D : ℕ} {q : Rows n}

theorem values_add (w v : Rows n) (x i j a : ℕ) :
    values (w+v) x i j a = values w x i j a + values v x i j a := by
  unfold values
  split <;> simp

theorem values_smul (r : ℚ) (w : Rows n) (x i j a : ℕ) :
    values (r • w) x i j a = r * values w x i j a := by
  unfold values
  split <;> simp

def lieView (n : ℕ) : Rows n →ₗ[ℚ] Rows n where
  toFun w v := if cutoff n < v.a then bracket (values w) v.a v.b v.c v.d else 0
  map_add' w v := by
    funext u
    simp only [Pi.add_apply,bracket,frontComm,backComm,values_add]
    split <;> ring
  map_smul' r w := by
    funext u
    simp only [RingHom.id_apply,Pi.smul_apply,smul_eq_mul,bracket,frontComm,backComm,values_smul]
    split <;> ring

def lieLayer (n : ℕ) := (lieView n).domRestrict (remaining n)
def lieLayerRank (n : ℕ) := finrank ℚ (range (lieLayer n))

theorem LastLayer.detect (p : LastLayer q A B C D) (hn : 35 ≤ n) :
    ∃ v : Quad n, v.a=D ∧ v.b < D ∧ v.c ≤ D ∧ v.d ≤ D ∧ lieView n q v ≠ 0 := by
  obtain ⟨i,j,k,h⟩ := p.bracket_ne hn
  obtain ⟨ht,_,hi,hj,hk⟩ := bracket_bound p.box _ _ _ _ h
  have lt : i < D := by
    rcases hi.eq_or_lt with he|he
    · subst i
      have v := bracket_swap (values q) D D j k
      exact (h (by linarith)).elim
    · exact he
  refine ⟨⟨D,i,j,k,ht⟩,rfl,lt,hj,hk,?_⟩
  change (if cutoff n < D then bracket (values q) D i j k else 0) ≠ 0
  rwa [ite_eq_left p.below]

theorem lie_low_part (hn : 35 ≤ n) :
    ker (lieView n) ⊓ remaining n = boundedSpace n (cutoff n) := by
  refine le_antisymm ?_ ?_
  · rintro w ⟨hw,hrem⟩
    rw [← low_part hn]
    refine ⟨mem_ker.mpr ?_,hrem⟩
    by_contra ne
    have nw : w ≠ 0 := fun e => ne (by rw [e,map_zero])
    obtain ⟨a,b,c,d,p⟩ := has_peaks nw
    have hz := vanishes_iff.mpr (mem_ker.mp hrem.2)
    have ht := mem_ker.mp hrem.1
    obtain ⟨h₁,h₂,ha,hb,hd⟩ := p.prefix_caps hn hz ht
    have lo : cutoff n < d := by
      by_contra! h'
      exact ne ((high_zero hn w).mpr fun u hu => le_trans (p.top u hu).2.2.2 h')
    have r : LastLayer w a b c d := ⟨p,hz,ht,lo,hd,by omega,by omega,h₂,h₁,ha,hb⟩
    obtain ⟨v,_,_,_,_,hv⟩ := r.detect hn
    exact hv (congrFun (mem_ker.mp hw) v)
  · intro w hw
    refine ⟨mem_ker.mpr ?_,mem_ker.mpr (from_box hn hw),mem_ker.mpr (vanishes_iff.mp hw.1)⟩
    funext v
    change (if cutoff n < v.a then bracket (values w) v.a v.b v.c v.d else 0) = 0
    split
    next h =>
      by_contra ne
      exact h.not_ge (bracket_bound (boxed hw.2) _ _ _ _ ne).2.1
    next => rfl

theorem lieLayerRank_eq (hn : 35 ≤ n) : lieLayerRank n = layerRank n := by
  have a := finrank_range_add_finrank_ker (lieLayer n)
  have b := finrank_range_add_finrank_ker (layer n)
  unfold lieLayer at a
  unfold layer at b
  rw [restrict_nullity,lie_low_part hn] at a
  rw [restrict_nullity,low_part hn] at b
  exact Nat.add_right_cancel (a.trans b.symm)

theorem lie_layer_iff (hn : 35 ≤ n) :
    TasakaSpec.IsomorphismAt (2*n+12) ↔ lieLayerRank n ≤ need n := by
  rw [lieLayerRank_eq hn,layer_iff hn]

#print axioms TasakaFour.Column.LastLayer.detect
#print axioms TasakaFour.Column.lie_low_part
#print axioms TasakaFour.Column.lieLayerRank_eq
#print axioms TasakaFour.Column.lie_layer_iff
end
end TasakaFour.Column
