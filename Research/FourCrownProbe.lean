import FourCrownOscillation

/-! Integer evaluation of the six-term equation. Multiplication by eight
clears both sign averages. No powers involving the common energy are fixed. -/
namespace TasakaFour.EvenRows.Graph.EdgeOrder
noncomputable section
open Finset BrownThree
variable {f g : Tri}

namespace Probe

structure Mode where
  t : ℕ
  u : ℕ
  v : ℕ

structure Point where
  b : ℤ
  c : ℤ
  d : ℤ

def wave {K : Type} [CommRing K] (m : ℕ) (r : Mode) (t x y : K) :=
  (t^2+x^2+y^2+(x-y)^2)^m * (t^2)^r.t * (x^2-x*y+y^2)^r.u * ((x*y*(x-y))^2)^r.v

def source {K : Type} [CommRing K] (m : ℕ) (r : Mode) (t x y : K) :=
  x*y*(x-y)*(x+y)*(2*x-y)*(x-2*y) * (t*(t^2-x^2)*(t^2-y^2)*(t^2-(x-y)^2)) *
    wave m r t x y

def four {K : Type} [CommRing K] (f : K → K → K → K) (t p x y : K) :=
  f t (x-p) (y-p) + f t (x-p) (-y-p) + f t (x+p) (y+p) + f t (x+p) (-y+p)

def eight {K : Type} [CommRing K] (f : K → K → K → K) (b c p x y : K) :=
  (b+c)*four f (b-c) p x y + (b-c)*four f (b+c) p x y

def test {K : Type} [CommRing K] (f : K → K → K → K) (b c d : K) :=
  eight f b 0 0 c d + eight f c 0 0 b d - eight f b 0 b c d + eight f c 0 b c d +
  eight f b c 0 b d - eight f b c 0 c d

theorem test_eq (f : Tri) (b c d : ℂ) : test f b c d = 8 * balance (lead f) b c d := by
  have e (i j p x y : ℂ) : eight f i j p x y = 8*lead f i j p x y := by
    have u (t : ℂ) : four f t p x y = 4*around f t p x y := by
      rw [four,around]; ring
    rw [eight,lead,u,u]; ring
  simp only [test,balance,e]
  ring

variable {s : ℕ}

def expansion (m : ℕ) (r : Fin s → Mode) (a : Fin s → ℂ) : Tri := fun t x y =>
  ∑ j, wave m (r j) t x y * a j

theorem test_sum (m : ℕ) (r : Fin s → Mode) (a : Fin s → ℂ) (b c d : ℂ) :
    test (dress (expansion m r a)) b c d =
      ∑ j, test (source m (r j)) b c d * a j := by
  have v (t x y : ℂ) : dress (expansion m r a) t x y = ∑ j, source m (r j) t x y * a j := by
    rw [dress,expansion,mul_sum]
    apply sum_congr rfl
    intro i _
    exact (mul_assoc (shell t x y) (wave m (r i) t x y) (a i)).symm
  have z (i j p x y : ℂ) : eight (dress (expansion m r a)) i j p x y =
      ∑ k, eight (source m (r k)) i j p x y * a k := by
    have w (t : ℂ) : four (dress (expansion m r a)) t p x y =
        ∑ k, four (source m (r k)) t p x y * a k := by
      simp only [four,v,add_mul,sum_add_distrib]
    simp only [eight,w,add_mul,mul_sum,sum_add_distrib,mul_assoc]
  simp only [test,z,add_mul,sub_mul,sum_add_distrib,sum_sub_distrib]

def entry (m : ℕ) (r : Mode) (z : Point) : ℤ := test (source m r) z.b z.c z.d

theorem cast_entry {K : Type} [CommRing K] (m : ℕ) (r : Mode) (z : Point) :
    (entry m r z : K) = test (source m r) (z.b:K) z.c z.d := by
  have a (t x y : ℤ) : ((source m r t x y : ℤ) : K) = source m r (t:K) x y := by
    simp [source,wave]
  have w (t p x y : ℤ) : ((four (source m r) t p x y : ℤ) : K) =
      four (source m r) (t:K) p x y := by
    simp only [four,Int.cast_add,a,Int.cast_sub,Int.cast_neg]
  have e (b c p x y : ℤ) : ((eight (source m r) b c p x y : ℤ) : K) =
      eight (source m r) (b:K) c p x y := by
    simp only [eight,Int.cast_add,Int.cast_mul,w,Int.cast_sub]
  simp only [entry,test,Int.cast_add,Int.cast_sub,e,Int.cast_zero]

#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.test_sum
#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.cast_entry
end Probe

end
end TasakaFour.EvenRows.Graph.EdgeOrder
