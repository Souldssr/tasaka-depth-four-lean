import FourReflectSeparate

/-! A bounded block of scalar readings at x=1 detects a solution.
The t-coefficient is taken first, before the y-coefficient. -/
namespace TasakaFour.EvenRows.Graph.EdgeOrder
noncomputable section
open Finset BrownThree Polynomial
variable {f g : Tri}

namespace Probe
namespace Elimination
open Drift
variable {q r m j : ℕ}

variable {a b k i : ℕ}

def row (g : Tri) (i : ℕ) (y : ℂ) := extract (2*i) (fun t => g t 1 y)
def entry (g : Tri) (i j : ℕ) := extract (2*j) (row g i)

def Blank (k a b : ℕ) (g : Tri) : Prop := ∀ i < a, ∀ j < b, i+3*j ≤ k → entry g i j = 0

def raised (f : Tri) : Tri := fun t x y => t^2*f t x y

theorem raise_grade (p : Grade (k-1) g) (v : 1 ≤ k) : Grade k (raised g) := by
  refine ⟨⟨fun _ _ _ a b c => (a.pow 2).mul (p.poly _ _ _ a b c),?_,?_,?_,?_⟩,?_⟩
  · intro t x y; rw [raised,raised,neg_sq,p.even]
  · intro t x y; rw [raised,raised,p.flip]
  · intro t x y; rw [raised,raised,p.sym]
  · intro t x y; rw [raised,raised,p.mirror]
  intro u t x y
  rw [raised,raised,p.scale,mul_pow,show 2*k=2+2*(k-1) by omega,pow_add]
  ring

theorem raise_T (v : HasT a g) : HasT (a+1) (raised g) := by
  obtain ⟨r,p,e⟩ := v.quot
  refine ⟨(grade_power _).poly,r,p,fun t x y => ?_⟩
  rw [raised,e,show 2*(a+1)=2+2*a by omega,pow_add,mul_assoc]

theorem shift_row (p : Poly3 g)
    (w : ∀ t x y, f t x y - f 0 x y = t^2*g t x y) (i : ℕ) :
    row f (i+1) = row g i := by
  funext y
  have z := congrArg (extract (2*(i+1))) (funext fun t => w t 1 y)
  have u := (Cap.const 0 (f 0 1 y)).zeroAbove (j:=2*(i+1)) (by omega)
  rw [read_minus,u,sub_zero,show 2*(i+1)=2+2*i by omega,
    extract_shift (on_line p var1 (cn1 1) (cn1 y))] at z
  rw [row,row,show 2*(i+1)=2+2*i by omega]
  exact z

theorem base_V (p : Grade k g) (h : Blank k (a+1) b g) :
    HasV b (fun _ x y => g 0 x y) := by
  have e : row g 0 = g 0 1 := by
    funext y
    exact extract_zero (on_line p.poly var1 (cn1 1) (cn1 y))
  apply lowV p.base
  intro j u d _
  have t := h 0 (by omega) j u (by omega)
  rwa [entry,e] at t

theorem cover (p : Grade k g) (h : Blank k a b g) : Covered k a b g := by
  induction a generalizing k g with
  | zero =>
    refine ⟨g,p,⟨(grade_power _).poly,g,p.poly,by simp⟩,?_⟩
    simp only [sub_self]
    exact zeroV b
  | succ a ih =>
    have d := p.sub p.base
    have z := base_V p h
    rcases d.divide gradeT (by norm_num) (dropT d.toInvariant (fun _ _ => sub_self _))
      with v|⟨l,r,s,w⟩
    · have zz : Grade k 0 := by rw [← v]; exact d
      refine ⟨0,zz,zeroT _,?_⟩
      have e : (fun t x y => g t x y - (0:Tri) t x y) = fun _ x y => g 0 x y := by
        funext t x y
        have q : g t x y - g 0 x y = 0 := by
          exact congrFun (congrFun (congrFun v t) x) y
        simp only [Pi.zero_apply,sub_zero,sub_eq_zero.mp q]
      rwa [e]
    have u : Blank (k-1) a b r := by
      intro i l j m d
      have t := h (i+1) (by omega) j m (by omega)
      rwa [entry,shift_row s.poly w] at t
    obtain ⟨F,c,t,y⟩ := ih s u
    refine ⟨raised F,raise_grade c l,raise_T t,?_⟩
    obtain ⟨A,A',e⟩ := z.quot
    obtain ⟨B,B',o⟩ := y.quot
    refine ⟨(grade_delta _).poly,fun t x y => A t x y + t^2*B t x y,
      fun _ _ _ i j k => (A' _ _ _ i j k).add ((i.pow 2).mul (B' _ _ _ i j k)),?_⟩
    intro t x y
    unfold raised
    linear_combination w t x y + e t x y + t^2*o t x y

def LowBlock (k : ℕ) (g : Tri) : Prop :=
  ∀ i, 2*i ≤ k+7 → ∀ j, 10*j ≤ 3*k+7 → i+3*j ≤ k → entry g i j = 0

theorem detect (p : Grade k g) (h : Residue g) (u : LowBlock k g) : g = 0 := by
  have b : Blank k ((k+7)/2+1) ((3*k+7)/10+1) g :=
    fun i l j d => u i (by omega) j (by omega)
  exact separate p h (cover p b) (by omega) (by omega)

#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.Elimination.cover
#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.Elimination.detect
end Elimination
end Probe

end
end TasakaFour.EvenRows.Graph.EdgeOrder
