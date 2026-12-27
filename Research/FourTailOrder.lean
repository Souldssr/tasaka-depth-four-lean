import FourOrderedTest
import FourHalfFlat

/-!
# Swapping the last two entries above the first entry

There is one such test for each a<c<d, with b free. At a=0
the equations supply the one missing difference on each diagonal.
-/
namespace TasakaFour.Column
noncomputable section
open Finset
variable {n m : ℕ} {q : Tensor}

def TailOrder (q : Tensor) : Prop :=
  ∀ a b c d, a<c → a<d → q a b c d = q a b d c

def tailCheck (n : ℕ) : Module.End ℚ (Rows n) where
  toFun w v := values w v.b v.a v.c v.d - values w v.b v.a v.d v.c
  map_add' w r := by
    funext u
    simp only [Pi.add_apply,values_add]
    ring
  map_smul' x w := by
    funext u
    simp only [RingHom.id_apply,Pi.smul_apply,smul_eq_mul,values_smul]
    ring

theorem tailOrder_iff {w : Rows n} :
    TailOrder (values w) ↔ ∀ v : Quad n, v.b < v.c → v.c < v.d → tailCheck n w v = 0 := by
  constructor
  · intro h v h' h''
    exact sub_eq_zero.mpr (h _ _ _ _ h' (h'.trans h''))
  intro h
  have ord (a b c d : ℕ) (e : a<c) (t : c<d) : values w a b c d = values w a b d c := by
    by_cases ht : a+b+c+d=n
    · exact sub_eq_zero.mp (h ⟨b,a,c,d,by omega⟩ e t)
    rw [off_weight w _ _ _ _ ht,off_weight w a b d c (by omega)]
  intro a b c d hc hd
  rcases lt_trichotomy c d with lt|rfl|gt
  · exact ord a b c d hc lt
  · rfl
  · exact (ord a b d c hd gt).symm

theorem tailOrder_sufficient
    (h : ∀ w : Rows n, Vanishes (Z n) w → TailOrder (values w) → w = 0) :
    TasakaSpec.IsomorphismAt (2*n+12) :=
  order_sufficient (tailCheck n) fun w hw ht => h w hw (tailOrder_iff.mpr ht)

theorem last_initial (he : Equation n q) (hb : Box n m q)
    (a b s : ℕ) : pair s s (fun i j => q a b i j) = 0 := by
  have z (i j k : ℕ) : q i j k 0 = 0 := by
    simpa [jump] using move_all he hb 0 i j k
  have e := move_all he hb s a b 0
  have l : jump s a (fun i j => q i j b 0) = 0 := jump_vanish (fun i j _ => (z i j b).trans (z j i b).symm)
  have r : jump s b (fun i j => q a i j 0) = 0 := jump_vanish (fun i j _ => (z a i j).trans (z a j i).symm)
  rw [l,r,add_zero,add_zero] at e
  have t := jump_flip s 0 (fun i j => q a b i j)
  rw [z,Nat.add_zero,zero_add] at t
  exact t.trans e

theorem TailOrder.extend (h : TailOrder q) (he : Equation n q) (hb : Box n m q)
    {a b : ℕ} (hl : ∀ i j, i<a → q a b i j = q a b j i) (x y : ℕ) :
    q a b x y = q a b y x := by
  have p : Band (fun i j => q a b i j) (x+y) a 0 := by
    intro i j _ lt ne
    have lo : a ≤ i := le_of_not_gt (fun hi => ne (hl i j hi))
    have hi : i ≤ a := le_of_not_gt (fun hi => ne (h a b i j hi (by omega)))
    omega
  refine p.initial ?_ x y rfl
  intro k hk
  rw [show k=0 by omega,Nat.sub_zero]
  exact last_initial he hb a b _

theorem TailOrder.first (h : TailOrder q) (he : Equation n q) (hb : Box n m q)
    (b x y : ℕ) : q 0 b x y = q 0 b y x :=
  h.extend he hb (fun i _ hi => (Nat.not_lt_zero i hi).elim) x y

#print axioms TasakaFour.Column.tailOrder_sufficient
#print axioms TasakaFour.Column.last_initial
#print axioms TasakaFour.Column.TailOrder.first
end
end TasakaFour.Column
