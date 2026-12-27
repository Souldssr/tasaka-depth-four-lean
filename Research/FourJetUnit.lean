import FourJetAdjust

/-! Multiplication by a homogeneous invariant that is nonzero at the origin is invertible on any fixed number of low layers, provided there is room for all modes. -/
namespace TasakaFour.EvenRows.Graph.EdgeOrder
noncomputable section
open Finset BrownThree Polynomial
variable {f g : Tri}

namespace Probe
namespace Elimination
open Drift
variable {q r m j : ℕ}

namespace Layer
variable {k n a b i : ℕ}

namespace Jet

variable {d : ℕ}

def timesMode (p q : Mode) : Mode := ⟨p.t+q.t,p.u+q.u,p.v+q.v⟩

theorem mono_times (p q : Mode) (c z : ℂ) :
    (fun t x y => mono p c t x y * mono q z t x y) =
      mono (timesMode p q) (c*z) := by
  funext t x y
  simp only [mono,timesMode,wave,pow_zero,one_mul,pow_add]
  ring

theorem unit_entry (p : Grade d f) (q : Mode) (z : ℂ) (e : i+j ≤ q.t+q.v) :
    entry (fun t x y => f t x y * mono q z t x y) i j =
      if i=q.t ∧ j=q.v then f 0 1 0*z else 0 := by
  apply p.generated (fun u => entry (fun t x y => u t x y * mono q z t x y) i j =
    if i=q.t ∧ j=q.v then u 0 1 0*z else 0)
  · simp only [Pi.zero_apply,zero_mul,ite_self]
    exact entry_zero _ _
  · intro u v a b
    simp only [add_mul,entry_add,a,b]
    split <;> simp
  intro r _ c
  change entry (fun t x y => mono r c t x y * mono q z t x y) i j =
    if i=q.t ∧ j=q.v then mono r c 0 1 0*z else 0
  rw [mono_times,mono_entry _ _ (by simp only [timesMode]; omega)]
  by_cases h : r.t=0 ∧ r.v=0
  · simp [timesMode,mono,wave,h.1,h.2]
  have a : mono r c 0 1 0 = 0 := by
    rcases eq_or_ne r.t 0 with s|s
    · have w : r.v ≠ 0 := by omega
      simp [mono,wave,zero_pow w]
    simp [mono,wave,zero_pow s]
  rw [a,zero_mul,ite_self,ite_eq_right (by simp only [timesMode]; omega)]

def index (k i j : ℕ) := (i+j)*(k+1)+i

theorem correct (p : Grade d f) (h : f 0 1 0 ≠ 0) (b : ∀ i j : ℕ, i+j < m → i+3*j ≤ r)
    (target : Coeff) (N : ℕ) :
    ∃ g : Tri, Grade r g ∧ ∀ i j, i+j < m → index r i j < N →
      entry (fun t x y => f t x y*g t x y) i j = target i j := by
  induction N with
  | zero => exact ⟨_,gradeBasic r 0,fun _ _ _ l => by omega⟩
  | succ n ih =>
    obtain ⟨g,u,w⟩ := ih
    by_cases a : ∃ i j, i+j < m ∧ index r i j = n
    · obtain ⟨i,j,l,e⟩ := a
      have s := b i j l
      let z := (target i j - entry (fun t x y => f t x y*g t x y) i j) / f 0 1 0
      have v := mode_grade (modes r i j) z
      rw [show (modes r i j).degree=r by simp only [modes,Mode.degree]; omega] at v
      refine ⟨_,plus_grade u v,?_⟩
      intro x y l' t
      have a : x+y ≤ i+j := by
        by_contra! c
        have b' := Nat.mul_le_mul_right (r+1) (show i+j+1 ≤ x+y by omega)
        rw [Nat.add_mul,one_mul] at b'
        unfold index at t e
        omega
      simp only [mul_add,entry_add]
      rw [unit_entry (i:=x) (j:=y) p (modes r i j) z a]
      split
      · rename_i eq
        change x=i ∧ y=j at eq
        obtain ⟨rfl,rfl⟩ := eq
        unfold z
        rw [mul_div_cancel₀ _ h]
        ring
      rename_i eq
      change ¬(x=i ∧ y=j) at eq
      rw [add_zero]
      apply w x y l'
      have q := b x y l'
      unfold index at t e ⊢
      rcases a.eq_or_lt with d|d
      · rw [d] at t ⊢
        omega
      have u' := Nat.mul_le_mul_right (r+1) (show x+y+1 ≤ i+j by omega)
      rw [Nat.add_mul,one_mul] at u'
      omega
    refine ⟨g,u,fun i j l t => w i j l ?_⟩
    have v : index r i j ≠ n := fun e => a ⟨i,j,l,e⟩
    omega

theorem unit_lift (p : Grade d f) (h : f 0 1 0 ≠ 0) (l : 3*m ≤ r+3)
    (target : Coeff) : ∃ g : Tri, Grade r g ∧ ∀ i j, i+j < m →
      entry (fun t x y => f t x y*g t x y) i j = target i j := by
  obtain ⟨g,u,w⟩ := correct (m:=m) (r:=r) p h (by intros; omega) target (m*(r+1))
  refine ⟨g,u,fun i j a => w i j a ?_⟩
  have e := Nat.mul_le_mul_right (r+1) (show i+j+1 ≤ m by omega)
  rw [Nat.add_mul,one_mul] at e
  unfold index
  omega

#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.Elimination.Layer.Jet.mono_times
#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.Elimination.Layer.Jet.unit_entry
#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.Elimination.Layer.Jet.correct
#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.Elimination.Layer.Jet.unit_lift
end Jet
end Layer
end Elimination
end Probe

end
end TasakaFour.EvenRows.Graph.EdgeOrder
