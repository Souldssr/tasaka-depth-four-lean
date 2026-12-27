import FourLayerBand

/-! Remove the four axial terms. The mixed readings compare each t-row
with the unique U-power having the same value at y=0. -/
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

abbrev FourCoeffs := Fin 4 → ℂ

def basicMode (n : ℕ) (i : Fin 4) : Mode := ⟨i.val,3-i.val+n,0⟩
def plain (n : ℕ) (a : FourCoeffs) : Tri := expansion 0 (basicMode n) a

theorem one_piece (n : ℕ) (i : Fin 4) (z : ℂ) (t x y : ℂ) :
    wave 0 (basicMode n i) t x y * z =
      t^(2*i.val) * basic (n+3-i.val) z t x y := by
  have := i.isLt
  simp only [wave,basicMode,basic,pow_zero,one_mul,mul_one,← pow_mul,
    show 3-i.val+n=n+3-i.val by omega,mul_assoc]

theorem piece_grade (n : ℕ) (i : Fin 4) (z : ℂ) :
    Grade (n+3) (mono (basicMode n i) z) := by
  have e : mono (basicMode n i) z =
      fun t x y => t^(2*i.val) * basic (n+3-i.val) z t x y :=
    funext fun t => funext fun x => funext fun y => one_piece n i z t x y
  have v := grade_power i.val
  have b := gradeBasic (n+3-i.val) z
  rw [e]
  refine ⟨⟨fun _ _ _ r s u => (r.pow _).mul (b.poly _ _ _ r s u),?_,?_,?_,?_⟩,?_⟩
  · intro t x y
    rw [v.even t x y,b.even]
  · intro t x y; rw [b.flip]
  · intro t x y; rw [b.sym]
  · intro t x y; rw [b.mirror]
  intro c t x y
  rw [b.scale,mul_pow]
  have r : c^(2*(n+3)) = c^(2*i.val)*c^(2*(n+3-i.val)) := by
    rw [← pow_add,show 2*i.val+2*(n+3-i.val) = 2*(n+3) by have := i.isLt; omega]
  rw [r]
  ring

theorem plus_grade (p : Grade k f) (q : Grade k g) :
    Grade k (fun t x y => f t x y + g t x y) := by
  refine ⟨⟨fun _ _ _ i j a => (p.poly _ _ _ i j a).add (q.poly _ _ _ i j a),
    ?_,?_,?_,?_⟩,?_⟩
  · intro t x y; rw [p.even,q.even]
  · intro t x y; rw [p.flip,q.flip]
  · intro t x y; rw [p.sym,q.sym]
  · intro t x y; rw [p.mirror,q.mirror]
  intro c t x y; rw [p.scale,q.scale,mul_add]

theorem plain_grade (n : ℕ) (a : FourCoeffs) : Grade (n+3) (plain n a) := by
  have e : plain n a = fun t x y =>
      mono (basicMode n 0) (a 0) t x y + mono (basicMode n 1) (a 1) t x y +
      mono (basicMode n 2) (a 2) t x y + mono (basicMode n 3) (a 3) t x y := by
    funext t x y
    rw [plain,expansion,Fin.sum_univ_four]
    rfl
  rw [e]
  exact plus_grade (plus_grade (plus_grade (piece_grade n 0 (a 0)) (piece_grade n 1 (a 1)))
    (piece_grade n 2 (a 2))) (piece_grade n 3 (a 3))

theorem plain_row (n : ℕ) (a : FourCoeffs) (i : Fin 4) :
    row (plain n a) i.val = basic (n+3-i.val) (a i) 0 1 := by
  funext y
  have e : (fun t => plain n a t 1 y) = ∑ j : Fin 4, (fun t : ℂ =>
      t^(2*j.val) * basic (n+3-j.val) (a j) 0 1 y) := by
    funext t
    simp only [plain,expansion,Finset.sum_apply,one_piece,basic]
  rw [row,e,map_sum,sum_eq_single_of_mem i (mem_univ _),read_pow]
  intro j _ l
  rw [mono_read,ite_eq_right (by intro b; exact l (Fin.ext (by omega)))]

def axisCoeffs (g : Tri) : FourCoeffs := fun i => entry g i.val 0

def Mixed (k : ℕ) (g : Tri) (i j : ℕ) :=
  entry g i j - extract (2*j) (basic (k-i) (entry g i 0) 0 1)

theorem mixed_zero (k : ℕ) (g : Tri) (i : ℕ) : Mixed k g i 0 = 0 := by
  have b := (gradeBasic (k-i) (entry g i 0)).poly
  rw [Mixed,Nat.mul_zero,extract_zero (on_line b (cn1 0) (cn1 1) var1)]
  simp [basic]

theorem match_plain (n : ℕ) (v : ∀ i j, 0 < j → i+j < 4 → Mixed (n+3) g i j = 0) :
    Before (n+3) 4 (fun t x y => g t x y - plain n (axisCoeffs g) t x y) := by
  intro i j l _
  have e : row (fun t x y => g t x y - plain n (axisCoeffs g) t x y) i =
      fun y => row g i y - row (plain n (axisCoeffs g)) i y := funext fun y => read_minus _ _ _
  have z := plain_row n (axisCoeffs g) ⟨i,by omega⟩
  rw [entry,e,read_minus,z]
  change Mixed (n+3) g i j = 0
  rcases Nat.eq_zero_or_pos j with rfl|w
  · exact mixed_zero _ _ _
  exact v _ _ w l

#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.Elimination.Layer.plain_grade
#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.Elimination.Layer.plain_row
#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.Elimination.Layer.match_plain
end Layer
end Elimination
end Probe

end
end TasakaFour.EvenRows.Graph.EdgeOrder
