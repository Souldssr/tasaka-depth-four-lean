import FourEdgeMean

/-! # Every term with a shrinking edge inherits its order along a moving triangle -/
namespace TasakaFour.EvenRows
noncomputable section
open Finset BrownThree
namespace Graph
variable {n : ℕ} {u : Quad n} {v : Rows n}
variable {K : ℕ → Bi}
namespace EdgeOrder
variable {F G : Box} {f g : Tri} {i j k m : ℕ}

theorem contract (K : ℕ → Bi) (sym : Symmetric K) (v : Rows n) (a b c d e : ℂ) :
    area K v a b c 0 d e = area K v 0 e d a b c := by
  rw [area_swap K v,area_rev sym,neg_neg]

theorem shrink_line (h : Order k (thinArea distance v)) (hi : i < k)
    {p : ℂ → ℂ} (hp : Poly1 p) (b c d s : ℂ) :
    extract i (fun a => area distance v (p a) b c 0 d (s*a)) = 0 := by
  obtain ⟨G,q,e⟩ := h.factor (thin_reg v)
  have sub1 (x : ℂ) : Poly1 (fun a => x-p a) := by
    obtain ⟨f,r⟩ := hp
    exact ⟨Polynomial.C x - f,fun a => by simp only [Polynomial.eval_sub,Polynomial.eval_C,r]⟩
  have t : (fun a => area distance v (p a) b c 0 d (s*a)) =
      fun a => a^k * (s^k * G (s*a) d (b-p a) (c-p a)) := by
    funext a
    rw [contract distance distance_sym v,area_translate,sub_zero,sub_zero]
    change thinArea distance v (s*a) d (b-p a) (c-p a) = _
    rw [e,mul_pow]
    ring
  rw [t]
  apply extract_low _ hi
  obtain ⟨f,r⟩ := q.line (times1 s) (cn1 d) (sub1 b) (sub1 c)
  exact ⟨Polynomial.C (s^k)*f,fun a => by rw [Polynomial.eval_mul,Polynomial.eval_C,← r]⟩

theorem shrink_signs (h : Order k (thinArea distance v)) (hi : i < k)
    {p : ℂ → ℂ} (hp : Poly1 p) (b c d : ℂ) :
    extract i (fun a => area evenShift v (p a) b c 0 d a) = 0 := by
  have u : Poly1 (fun a => -p a) := by
    obtain ⟨f,r⟩ := hp
    exact ⟨-f,fun a => by simp only [Polynomial.eval_neg,r]⟩
  have t {r : ℂ → ℂ} (pr : Poly1 r) (y : ℂ) :
      extract i (fun a => area distance v (r a) b y 0 d a) = 0 ∧
      extract i (fun a => area distance v (r a) b y 0 d (-a)) = 0 := by
    simpa only [one_mul,neg_one_mul] using
      And.intro (shrink_line h hi pr b y d 1) (shrink_line h hi pr b y d (-1))
  have sum (r l : ℂ → ℂ) : extract i (fun a => r a + l a) =
      extract i r + extract i l := map_add (extract i) r l
  have mul (r : ℂ → ℂ) : extract i (fun a => 8 * r a) = 8 * extract i r :=
    map_smul (extract i) (8:ℂ) r
  have z := congrArg (extract i) (funext (fun a => area_mean v (p a) b c d a))
  simp only [sum,mul,(t hp c).1,(t hp c).2,(t hp (-c)).1,(t hp (-c)).2,
    (t u c).1,(t u c).2,(t u (-c)).1,(t u (-c)).2,add_zero] at z
  exact (mul_eq_zero.mp z).resolve_left (by norm_num)

#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.shrink_signs
end EdgeOrder
end Graph
end
end TasakaFour.EvenRows
