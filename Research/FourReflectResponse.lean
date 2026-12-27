import FourReflectSlice

/-! After cancelling t^q, the four first coordinates used in the
identity are 2, 1+u, 1-u, and -2u. Extracting d^j leaves blocks of
width at most r-j, independently of q. -/
namespace TasakaFour.EvenRows.Graph.EdgeOrder
noncomputable section
open Finset BrownThree Polynomial
variable {f g : Tri}

namespace Probe
namespace Elimination
open Drift
variable {q r m j : ℕ}

def rise (g : Tri) (u d : ℂ) :=
  -2*(four g (1+u) (1-u) (1+u) d + four g (1+u) 0 (1-u) d)

def fall (g : Tri) (u d : ℂ) :=
  -2*(four g (1-u) 0 (1+u) d - four g (1-u) (1-u) (1+u) d)

def lastBlock (g : Tri) (q : ℕ) (u d : ℂ) :=
  (2*(-2)^q)*(four g (-2*u) 0 (1+u) d - four g (-2*u) 0 (1-u) d)

def front (f : Tri) (j : ℕ) (u : ℂ) := extract j (fun d => Wall.response f d u)

def midline (f : Tri) (j : ℕ) (x : ℂ) := extract j (Wall.trace f x)

theorem decompose (e : ∀ t x y, f t x y = t^q*g t x y) (j : ℕ) (u : ℂ) :
    front f j u = ((1+u)^(q+1)*extract j (rise g u) +
      (1-u)^(q+1)*extract j (fall g u)) + u^q*extract j (lastBlock g q u) := by
  have t (a b c d : ℂ) : four f a b c d = a^q*four g a b c d := by
    simp only [four,e,mul_add]
  have y (d : ℂ) : Wall.response f d u = ((1+u)^(q+1)*rise g u d +
      (1-u)^(q+1)*fall g u d) + u^q*lastBlock g q u d := by
    simp only [Wall.response,eight,add_zero,sub_zero,t,rise,fall,lastBlock,pow_succ,mul_pow]
    ring
  simp only [front,y,read_plus,read_mul]

theorem rear_caps (p : Poly3 g) (h : Scale r g) (v : j ≤ r) (q : ℕ) :
    Cap (r-j) (fun u => extract j (rise g u)) ∧
    Cap (r-j) (fun u => extract j (fall g u)) ∧
    Cap (r-j) (fun u => extract j (lastBlock g q u)) := by
  have a := (Cap.const 1 1).add Cap.id
  have b := (Cap.const 1 1).sub Cap.id
  have n := Cap.const 1 0
  have c := Cap.id.times (-2)
  unfold rise fall lastBlock
  simp only [read_plus,read_minus,read_mul]
  exact ⟨((four_cap p h v a b a).add (four_cap p h v a n b)).times (-2),
    ((four_cap p h v b n a).sub (four_cap p h v b b a)).times (-2),
    ((four_cap p h v c n a).sub (four_cap p h v c n b)).times _⟩

theorem front_eq (h : Leader f) (j : ℕ) (u : ℂ) :
    front f j u = 4*u*(midline f j (1+u)-midline f j (1-u)) := by
  simp only [front,Wall.center h,read_mul,read_minus,midline]

theorem mid_cap (p : Poly3 g) (h : Scale r g) (v : j ≤ r)
    (e : ∀ t x y, f t x y = t^q*g t x y) {x : ℂ → ℂ} (w : Cap 1 x) :
    Cap (r-j) (fun u => midline f j (x u)) := by
  have i := slice_cap p h v (Cap.const 1 2) w (Cap.const 1 0) 1
  have k := slice_cap p h v (Cap.const 1 2) w (Cap.const 1 0) (-1)
  unfold midline Wall.trace
  simp only [e,read_plus,read_mul]
  simpa only [zero_add,neg_mul,one_mul] using (i.times (2^q)).add (k.times (2^q))

theorem front_zero (h : Leader f) (p : Poly3 g) (s : Scale r g) (v : j ≤ r)
    (e : ∀ t x y, f t x y = t^q*g t x y) (high : 3*(r-j)+3 < q) :
    ∀ u, front f j u = 0 := by
  obtain ⟨a,b,c⟩ := rear_caps p s v q
  have i := mid_cap p s v e ((Cap.const 1 1).add Cap.id)
  have k := mid_cap p s v e ((Cap.const 1 1).sub Cap.id)
  have cap : Cap (r-j+1) (front f j) := by
    rw [funext (front_eq h j)]
    simpa only [Nat.one_add] using (Cap.id.times 4).mul (i.sub k)
  apply gap cap a b c.poly _ high (decompose e j)
  intro u
  rw [front_eq h,front_eq h,sub_neg_eq_add,← sub_eq_add_neg]
  ring

#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.Elimination.decompose
#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.Elimination.front_zero
end Elimination
end Probe

end
end TasakaFour.EvenRows.Graph.EdgeOrder
