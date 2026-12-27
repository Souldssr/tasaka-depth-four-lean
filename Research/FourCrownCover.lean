import FourCrownBasis

/-! Passing from a basis certificate to all invariant polynomials of
the prescribed degree, including products by powers of the energy. -/
namespace TasakaFour.EvenRows.Graph.EdgeOrder
noncomputable section
open Finset BrownThree
variable {f g : Tri}

namespace Probe

variable {s n k : ℕ} {r : Fin s → Mode}

def Covers (k : ℕ) (r : Fin s → Mode) : Prop :=
  ∀ i j l : Fin (k+1), i.val + j.val + 3*l.val = k →
    ∃ a, (r a).t = i.val ∧ (r a).u = j.val ∧ (r a).v = l.val

instance (k : ℕ) (r : Fin s → Mode) : Decidable (Covers k r) := by
  unfold Covers
  infer_instance

theorem Covers.mode (cover : Covers k r) (m : Mode) (h : m.degree = k) : ∃ j, r j = m := by
  obtain ⟨a,b,c⟩ := m
  change a + b + 3*c = k at h
  obtain ⟨i,x,y,z⟩ := cover ⟨a,by omega⟩ ⟨b,by omega⟩ ⟨c,by omega⟩ h
  exact ⟨i,by change (r i).t = a at x; change (r i).u = b at y
              change (r i).v = c at z; rw [← x,← y,← z]⟩

theorem Covers.span (cover : Covers k r) (h : Grade k g) :
    ∃ a : Fin s → ℂ, g = expansion 0 r a := by
  apply h.generated (fun f => ∃ a : Fin s → ℂ, f = expansion 0 r a)
  · refine ⟨0,?_⟩
    funext t x y
    simp [expansion]
  · rintro _ _ ⟨a,rfl⟩ ⟨b,rfl⟩
    refine ⟨a+b,?_⟩
    funext t x y
    simp only [expansion,Pi.add_apply,mul_add,sum_add_distrib]
  intro m hm c
  obtain ⟨j,rfl⟩ := cover.mode m hm
  refine ⟨fun i => if j = i then c else 0,?_⟩
  funext t x y
  simp [expansion,mul_ite]

def timesQ (m : ℕ) (f : Tri) : Tri := fun t x y => energy t x y ^ m * f t x y

theorem expansion_eq (m : ℕ) (a : Fin s → ℂ) :
    timesQ m (expansion 0 r a) = expansion m r a := by
  funext t x y
  simp only [timesQ,energy,expansion,wave,mul_sum,pow_zero,one_mul,mul_assoc]

structure Full (k : ℕ) (r : Fin s → Mode) : Prop where
  cover : Covers k r
  degree : ∀ j, (r j).degree = k
  inj : ∀ (m : ℕ) (v : Fin s → ℂ),
    (∀ b c d, test (dress (expansion m r v)) b c d = 0) → v = 0

def Certified (k : ℕ) : Prop := ∃ (s : ℕ) (r : Fin s → Mode), Full k r

theorem Certified.kill (c : Certified k) (p : Grade k g) (m : ℕ)
    (h : Residue (timesQ m g)) : g = 0 := by
  obtain ⟨s,r,u⟩ := c
  obtain ⟨a,rfl⟩ := u.cover.span p
  rw [expansion_eq] at h
  have l := u.inj m a (fun b x y => by rw [test_eq,h.sum,mul_zero])
  rw [l]
  funext t x y
  simp [expansion]

theorem Certified.kill_series (c : Certified k) (A : Fin n → Tri)
    (p : ∀ i, Grade k (A i))
    (h : Residue (fun t x y => ∑ i, timesQ i.val (A i) t x y)) : ∀ i, A i = 0 := by
  obtain ⟨s,r,u⟩ := c
  choose a e using fun i => u.cover.span (p i)
  simp only [e,expansion_eq] at h
  have z := series_zero u.degree u.inj a h
  intro i
  rw [e,z]
  funext t x y
  simp [expansion]

#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.Covers.span
#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.Certified.kill
#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.Certified.kill_series
end Probe

end
end TasakaFour.EvenRows.Graph.EdgeOrder
