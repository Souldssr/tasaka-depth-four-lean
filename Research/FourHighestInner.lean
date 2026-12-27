import FourFischerPositive

/-!
# The even part of the original binary forms

H(x,y) can be any cyclic form of odd degree ≥ 3 (cyclically permuting
x,y,-x-y). Thus this includes xy(x+y) times every polynomial in
x²+xy+y² and x²y²(x+y)² of the required degree. No choice of basis is
needed. The coefficient of x^k y^(d-k) has weight k!(d-k)!.
-/
namespace TasakaFour.SliceForm
noncomputable section
open Finset

variable {n m : ℕ} {a b c d : Seq}

def scale (r : ℚ) (a : Seq) : Seq := fun i => r * a i

theorem poly_scale (n : ℕ) (r : ℚ) (a : Seq) (x y : ℚ) :
    poly n (scale r a) x y = r * poly n a x y := by
  simp only [poly,scale,mul_sum,mul_assoc]

theorem inner_scale (n : ℕ) (p q : ℚ) (a b : Seq) :
    inner n (scale p a) (scale q b) = p*q*inner n a b := by
  unfold inner scale
  rw [mul_sum]
  apply sum_congr rfl
  intro i _
  ring

theorem poly_rev (n : ℕ) (a : Seq) (x y : ℚ) :
    poly n (rev n a) x y = poly n a y x := by
  unfold poly rev
  rw [← sum_range_reflect _ (n+1)]
  apply sum_congr rfl
  intro i hi
  have := mem_range.mp hi
  rw [show n+1-1-i=n-i by omega,show n-(n-i)=i by omega,mul_comm (x^_)]

theorem poly_project (n : ℕ) (a : Seq) (x y : ℚ) :
    poly n (project 1 n a) x y = (poly n a x y + poly n a y x)/2 := by
  rw [← poly_rev n a x y]
  unfold poly project rev
  rw [← sum_add_distrib,div_eq_mul_inv,sum_mul]
  apply sum_congr rfl
  intro i _
  ring

theorem poly_hom (n : ℕ) (a : Seq) (r x y : ℚ) :
    poly n a (r*x) (r*y) = r^n * poly n a x y := by
  unfold poly
  rw [mul_sum]
  apply sum_congr rfl
  intro i hi
  have := mem_range.mp hi
  rw [mul_pow,mul_pow,show r^n=r^i*r^(n-i) by rw [← pow_add,show i+(n-i)=n by omega]]
  ring

theorem change_pair
    (ha : ∀ u v, poly n c u v = poly n a (u+v) (u-v))
    (hb : ∀ u v, poly n d u v = poly n b (u+v) (u-v)) :
    inner n c d = 2^n * inner n a b := by
  have e : inner n c d = inner n a (scale (2^n) b) := by
    apply adjoint 1 1 1 (-1)
    · intro x y
      simpa only [one_mul,neg_one_mul,sub_eq_add_neg] using ha x y
    · intro x y
      rw [poly_scale,hb,← poly_hom]
      congr 1 <;> ring
  rw [e,inner,inner,mul_sum]
  apply sum_congr rfl
  intro i _
  unfold scale
  ring

def A (H : Binary) (x y : ℚ) : ℚ :=
  (x-y)*(x+y)^4*H x y

def B (H : Binary) (x y : ℚ) : ℚ :=
  (x-y)*(2*x+y)*(x+2*y)*(x^2+x*y+y^2)*H x y

def evenPart (f : Binary) (x y : ℚ) := (f x y + f x (-y))/2

def Cycle (H : Binary) := ∀ x y, H x y = H y (-x-y)

theorem Cycle.traces {H : Binary} (h : Cycle H) (x y : ℚ) :
    B H x y = A H x y + A H y (-x-y) + A H (-x-y) x := by
  have e := h y (-x-y)
  rw [show -y-(-x-y)=x by ring] at e
  unfold A B
  rw [← e,← h x y]
  ring

theorem Cycle.rotated {H : Binary} (h : Cycle H)
    (e : ∀ u v, poly n a u v = H (u+v) (u-v)) : Cyclic n a := by
  intro u v
  rw [e,e,h (u+v) (u-v)]
  congr 1 <;> ring

theorem left_change {H : Binary} (h : ∀ u v, poly n a u v = H (u+v) (u-v)) (u v : ℚ) :
    poly (n+5) (scale 32 (left n a)) u v = A H (u+v) (u-v) := by
  rw [poly_scale,poly_left,h,A]
  ring

theorem right_change {H : Binary} (h : ∀ u v, poly n a u v = H (u+v) (u-v)) (u v : ℚ) :
    poly (n+5) (scale 2 (right n a)) u v = B H (u+v) (u-v) := by
  rw [poly_scale,poly_right,h,B]
  ring

theorem even_change {H : Binary} {r : ℚ} (h : ∀ u v, poly n (scale r a) u v = H (u+v) (u-v))
    (u v : ℚ) : poly n (scale r (project 1 n a)) u v = evenPart H (u+v) (u-v) := by
  rw [poly_scale,poly_project,evenPart,← h,show -(u-v)=v-u by ring,add_comm u v,← h,
    poly_scale,poly_scale]
  ring

theorem even_inner {H : Binary} (h : ∀ u v, poly n a u v = H (u+v) (u-v))
    (hb : ∀ x y, poly (n+5) b x y = evenPart (A H) x y)
    (hc : ∀ x y, poly (n+5) c x y = evenPart (B H) x y) :
    2^(n+5)*inner (n+5) b c =
    64*inner (n+5) (project 1 (n+5) (left n a)) (project 1 (n+5) (right n a)) := by
  have r := change_pair (a:=b) (b:=c)
    (fun u v => (even_change (left_change h) u v).trans (hb _ _).symm)
    (fun u v => (even_change (right_change h) u v).trans (hc _ _).symm)
  rw [inner_scale] at r
  linarith only [r]

theorem highest_estimate {H : Binary} (hm : 1 ≤ m) (hn : n=2*m+1) (cy : Cycle H)
    (h : ∀ u v, poly n a u v = H (u+v) (u-v))
    (hb : ∀ x y, poly (n+5) b x y = evenPart (A H) x y)
    (hc : ∀ x y, poly (n+5) c x y = evenPart (B H) x y)
    (hd : ∀ x y, poly (n+5) d x y = A H x y) :
    inner (n+5) d d ≤ 24*inner (n+5) b c := by
  have r := change_pair (a:=d) (b:=d)
    (fun u v => (left_change h u v).trans (hd _ _).symm)
    (fun u v => (left_change h u v).trans (hd _ _).symm)
  rw [inner_scale] at r
  apply le_of_mul_le_mul_left _ (show (0:ℚ)<2^(n+5) by positivity)
  linarith only [r,even_inner h hb hc,(cy.rotated h).estimate (σ:=1) (by norm_num) hm hn]

theorem highest_positive {H : Binary} (hm : 1 ≤ m) (hn : n=2*m+1) (cy : Cycle H)
    (h : ∀ u v, poly n a u v = H (u+v) (u-v))
    (hb : ∀ x y, poly (n+5) b x y = evenPart (A H) x y)
    (hc : ∀ x y, poly (n+5) c x y = evenPart (B H) x y)
    (ne : ∃ x y, H x y ≠ 0) : 0 < inner (n+5) b c := by
  have ex : ∃ k, k ≤ n ∧ a k ≠ 0 := by
    by_contra! z
    obtain ⟨x,y,e⟩ := ne
    apply e
    have t := h ((x+y)/2) ((x-y)/2)
    rw [show (x+y)/2+(x-y)/2=x by ring,show (x+y)/2-(x-y)/2=y by ring] at t
    rw [← t,poly]
    exact sum_eq_zero fun i hi => by rw [z i (Nat.le_of_lt_succ (mem_range.mp hi)),zero_mul]
  apply pos_of_mul_pos_right _ (show (0:ℚ)≤2^(n+5) by positivity)
  rw [even_inner h hb hc]
  exact mul_pos (by norm_num) ((cy.rotated h).positive (by norm_num) hm hn ex)

#print axioms TasakaFour.SliceForm.highest_estimate
#print axioms TasakaFour.SliceForm.highest_positive

end
end TasakaFour.SliceForm
