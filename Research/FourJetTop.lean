import FourJetDetect

/-! The leading binary equation is invariant under transpose. At the
seventh layer the readings of (i,j) and (j,i) therefore have opposite signs. -/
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

def face (i j : ℕ) (t x : ℂ) := rim t x * (t^(2*i)*x^(2*j))

theorem source_frame (d : Mode) : Frame (source 0 d) := by
  let f : Tri := fun t x y => t^(2*d.t) * basic d.u 1 t x y * delta x y^(2*d.v)
  have e : (source 0 d : Tri) = dress f := by
    funext t x y
    simp only [f,source,dress,basic,delta,shell,disc,fence,wave,pow_zero,one_mul,
      mul_one,pow_mul]
  have t := grade_power d.t
  have b := gradeBasic d.u 1
  have v := grade_delta d.v
  have p : Poly3 f := fun _ _ _ i j l =>
    ((i.pow _).mul (b.poly _ _ _ i j l)).mul (v.poly _ _ _ i j l)
  rw [e]
  apply (frame_dress p).mpr
  refine ⟨p,?_,?_,?_,?_⟩
  · intro t' x y; unfold f; rw [t.even t' x y,b.even]
  · intro t' x y; unfold f; rw [b.flip,v.flip t' x y]
  · intro t' x y; unfold f; rw [b.sym,v.sym t' x y]
  intro t' x y; unfold f; rw [b.mirror,v.mirror t' x y]

theorem source_top (a : i+j=7) (b : i+3*j ≤ n+9) :
    Top (source 0 (modes (n+9) i j)) (2*n+12+1) ∧
      tip (source 0 (modes (n+9) i j)) (2*n+12+1) = face i j := by
  have h (t x : ℂ) :
      Head (2*n+12+1) (source 0 (modes (n+9) i j) t x) (face i j t x) := by
    have v := (shell_head t x).mul (hMode (modes (n+9) i j) 1 t x)
    simp only [modes,mul_one,show 9+(2*(n+9-(i+3*j))+4*j)=2*n+12+1 by omega] at v
    exact v
  have e : tip (source 0 (modes (n+9) i j)) (2*n+12+1) = face i j :=
    funext fun t => funext fun x => (h t x).2
  refine ⟨⟨⟨2,1,?_⟩,fun t x _ l => (h t x).1.zeroAbove l⟩,e⟩
  rw [e,face]
  exact mul_ne_zero (by norm_num [rim]) (mul_ne_zero
    (pow_ne_zero _ (by norm_num)) (pow_ne_zero _ one_ne_zero))

theorem face_read (a : i+j=7) (b : i+3*j ≤ n+9) (c : ℂ) :
    extract (2*n+12) (test (source 0 (modes (n+9) i j)) 1 c) =
      -(2*((2*n+12:ℕ) + (1:ℂ))) * equation (face i j) 1 c := by
  have e : Even (2*n+12) := ⟨n+6,by omega⟩
  obtain ⟨t,u⟩ := source_top a b
  have z : test (source 0 (modes (n+9) i j)) 1 c =
      fun d => test (source 0 (modes (n+9) i j)) 1 c d := rfl
  rw [z]
  simp only [test,eight,read_plus,read_minus,read_mul,read_four (source_frame _) e t,u,
    equation,mix,add_zero,sub_zero]
  ring

theorem above {l : ℕ} (b : i+3*j ≤ n+9) (a : 7 ≤ i+j) (e : 2*n+13 < 2*n+order l) :
    readMode n l i j = 0 := by
  let z := (point l:ℂ)
  let G : Tri := source 0 (modes (n+9) i j)
  have v (t x : ℂ) : Cap (2*n+13) (G t x) := by
    have r := (shell_head t x).1.mul (hMode (modes (n+9) i j) 1 t x).1
    simp only [mul_one] at r
    exact r.mono (by simp only [modes]; omega)
  have u (t b x : ℂ) : Cap (2*n+13) (fun y => four G t b x y) := by
    have y : Cap 1 (fun d : ℂ => -d) := by simpa using Cap.id.times (-1)
    have c := Cap.const 1 b
    exact (((cap_comp (v t (x-b)) (Cap.id.sub c)).add
      (cap_comp (v t (x-b)) (y.sub c))).add
      (cap_comp (v t (x+b)) (Cap.id.add c))).add (cap_comp (v t (x+b)) (y.add c))
  have b (i j q x : ℂ) : Cap (2*n+13) (fun y => eight G i j q x y) :=
    ((u (i-j) q x).times (i+j)).add ((u (i+j) q x).times (i-j))
  have w : Cap (2*n+13) (test G 1 z) :=
    (((((b 1 0 0 z).add (b z 0 0 1)).sub (b 1 0 1 z)).add (b z 0 1 z)).add
      (b 1 z 0 1)).sub (b 1 z 0 z)
  unfold readMode
  rw [w.zeroAbove e,mul_zero]

theorem swap (h : i+j=7) (b : i+3*j ≤ n+9) (c : j+3*i ≤ n+9) (l : ℕ) :
    readMode n l i j = - readMode n l j i := by
  have m : equation (face i j) 1 (point l) = -equation (face j i) 1 (point l) := by
    have o (a b : ℕ) (t x : ℂ) : face a b (-t) x = -face a b t x := by
      simp only [face,rim,pow_mul,neg_sq]
      ring
    have v (t x : ℂ) : face j i t x = -face i j x t := by
      rw [face,face,rim,rim]
      ring
    simp only [equation,mix,show (1:ℂ)-point l = -((point l:ℂ)-1) by ring,o,
      add_comm (1:ℂ) (point l),v]
    ring
  have w := limits l
  by_cases u : order l = 12
  · rw [readMode,readMode,u,face_read h b,face_read (by omega : j+i=7) c,m]
    ring
  have e : 2*n+12+1 < 2*n+order l := by unfold order level at *; split_ifs at * <;> omega
  rw [above b (by omega) e,above c (by omega) e,neg_zero]

#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.Elimination.Layer.Jet.source_frame
#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.Elimination.Layer.Jet.source_top
#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.Elimination.Layer.Jet.face_read
#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.Elimination.Layer.Jet.swap
end Jet
end Layer
end Elimination
end Probe

end
end TasakaFour.EvenRows.Graph.EdgeOrder
