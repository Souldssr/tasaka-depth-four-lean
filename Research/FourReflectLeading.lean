import FourReflectQuotient

/-! At the highest y-degree, the six-term relation retains the sum
H(t,x)+H(x,t). This symmetry is a statement about that coefficient. -/
namespace TasakaFour.EvenRows.Graph.EdgeOrder
noncomputable section
open Finset BrownThree Polynomial
variable {f g : Tri}

namespace Probe
namespace Elimination
open Drift
variable {q r m j : ℕ}

abbrev Binary := ℂ → ℂ → ℂ

def tip (f : Tri) (n : ℕ) (t x : ℂ) := extract n (f t x)

def Top (f : Tri) (n : ℕ) : Prop :=
  (∃ t x, tip f n t x ≠ 0) ∧ ∀ t x i, n < i → extract i (f t x) = 0

theorem has_top (h : Frame f) (ne : f ≠ 0) : ∃ j, Even j ∧ Top f (j+1) := by
  obtain ⟨t,x,y,a⟩ : ∃ t x y, f t x y ≠ 0 := by
    by_contra! z
    exact ne (funext fun t => funext fun x => funext fun y => z t x y)
  have p : Regular (fun y t x _ => f t x y) := h.poly _ _ _ (.var 1) (.var 2) (.var 0)
  obtain ⟨n,⟨b,c,_,w⟩,v⟩ := p.choose_top y t x 0 a
  change extract n (f b c) ≠ 0 at w
  have q (t x : ℂ) (i : ℕ) (l : n < i) : extract i (f t x) = 0 := v i l t x 0
  have s : Poly1 (f b c) := on_line h.poly (cn1 _) (cn1 _) var1
  have i := reflected_read s (m:=n) (fun k l => q b c k (by omega)) c
  have e : (fun u => f b c (c-u)) = (-1:ℂ) • f b c := by
    funext u
    rw [h.mirror,Pi.smul_apply,smul_eq_mul,neg_one_mul]
  rw [e,map_smul,smul_eq_mul,neg_one_mul,q b c (n+1) (by omega),
    mul_zero,zero_mul,add_zero] at i
  rcases Nat.even_or_odd n with l|⟨k,rfl⟩
  · rw [l.neg_one_pow,mul_one] at i
    exact False.elim (w (by linear_combination -i/2))
  exact ⟨2*k,even_two_mul _,⟨b,c,w⟩,q⟩

theorem shifted_pair (h : Frame f) (l : Even j) (v : Top f (j+1)) (t x z : ℂ) :
    extract j (fun d => f t x (d+z)+f t x (-d+z)) =
      ((j:ℂ)+1)*(2*z-x)*tip f (j+1) t x := by
  have p : Poly1 (f t x) := on_line h.poly (cn1 _) (cn1 _) var1
  have a := reflected_read p (v.2 t x) x
  have e : (fun u => f t x (x-u)) = (-1:ℂ) • f t x := by
    funext u
    rw [h.mirror,Pi.smul_apply,smul_eq_mul,neg_one_mul]
  rw [e,map_smul,smul_eq_mul,neg_one_mul,l.neg_one_pow,mul_one] at a
  rw [read_plus,show (fun d => f t x (-d+z)) = (fun d => f t x (z-d)) by
      funext d; rw [sub_eq_add_neg,add_comm],
    shifted_read p (v.2 t x),reflected_read p (v.2 t x),l.neg_one_pow,tip]
  linear_combination -a

def mix (H : Binary) (t b c : ℂ) :=
  (c+b)*H t (c-b) + (c-b)*H t (c+b)

theorem read_four (h : Frame f) (l : Even j) (v : Top f (j+1)) (t b c : ℂ) :
    extract j (fun d => four f t b c d) = -((j:ℂ)+1)*mix (tip f (j+1)) t b c := by
  have t4 (d : ℂ) : four f t b c d =
      (f t (c-b) (d-b) + f t (c-b) (-d-b)) + (f t (c+b) (d+b) + f t (c+b) (-d+b)) :=
    add_assoc _ _ _
  simp only [t4,sub_eq_add_neg _ b]
  rw [read_plus,shifted_pair h l v,shifted_pair h l v,mix,sub_eq_add_neg c b]
  ring

def equation (H : Binary) (b c : ℂ) :=
  b*(2*c*H b c-mix H b b c) + c*(2*b*H c b+mix H c b c) +
  (b+c)*(b*H (b-c) b - c*H (b-c) c) + (b-c)*(b*H (b+c) b - c*H (b+c) c)

theorem leading_eq (h : Leader f) (l : Even j) (v : Top f (j+1)) (b c : ℂ) :
    equation (tip f (j+1)) b c = 0 := by
  have a : (fun d => test f b c d) = 0 := by
    funext d
    rw [test_eq,h.sum,mul_zero]
    rfl
  have t := congrArg (extract j) a
  rw [map_zero] at t
  simp only [test,eight,read_plus,read_minus,read_mul,read_four h.frame l v] at t
  have s : 2*((j:ℂ)+1) ≠ 0 := mul_ne_zero (by norm_num) (by exact_mod_cast Nat.succ_ne_zero j)
  apply mul_left_cancel₀ s
  rw [mul_zero]
  simp only [equation,mix,add_zero,sub_zero] at t ⊢
  linear_combination -t

theorem tip_first (h : Frame f) (n : ℕ) (a b : ℂ) :
    tip f n (-a) b = -tip f n a b := by
  have s : f (-a) b = -(f a b) := funext fun d => h.odd a b d
  rw [tip,tip,s,map_neg]

theorem tip_second (h : Frame f) (l : Odd j) (a b : ℂ) :
    tip f j a (-b) = -tip f j a b := by
  have s : f a (-b) = (fun d => f a b (-d)) := by
    funext d
    have w := h.flip a b (-d)
    rwa [neg_neg] at w
  have p : Poly1 (f a b) := on_line h.poly (cn1 a) (cn1 b) var1
  rw [tip,tip,s,opposite_read p,l.neg_one_pow,mul_neg_one]

theorem transpose_eq (h : Leader f) (l : Even j) (v : Top f (j+1)) (b c : ℂ) :
    equation (fun t x => tip f (j+1) x t) b c = 0 := by
  have a := leading_eq h l v b c
  have k : Odd (j+1) := l.add_odd (by decide : Odd 1)
  simp only [equation,mix,show b-c = -(c-b) by ring,tip_first h.frame,tip_second h.frame k] at a ⊢
  simp only [add_comm b c] at a ⊢
  linear_combination a

#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.Elimination.transpose_eq
#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.Elimination.has_top
#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.Elimination.shifted_pair
#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.Elimination.leading_eq
end Elimination
end Probe

end
end TasakaFour.EvenRows.Graph.EdgeOrder
