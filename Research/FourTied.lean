import FourFaceReflect
import FourSkipLast

/-!
# How a fully symmetric last pair would force a three-way tie

The bounds are on the four separate maxima. No common maximizing
word is assumed. On the remaining last face the depth-three
equations and a second symmetry hold simultaneously.
-/
namespace TasakaFour.Column
noncomputable section
variable {n A B C D : ℕ} {q : Rows n}

def LastSym (f : Tensor) : Prop := ∀ a b c d, f a b c d = f a b d c

theorem Peaks.val (p : Peaks q A B C D) (a b c d : ℕ) (e : values q a b c d ≠ 0) :
    a ≤ A ∧ b ≤ B ∧ c ≤ C ∧ d ≤ D := by
  unfold values at e
  split at e
  next ht => exact p.top ⟨a,b,c,d,ht⟩ e
  next => exact (e rfl).elim

theorem Peaks.side (p : Peaks q A B C D) (hq : Vanishes (Z n) q)
    (h : ∀ a b c, values q a b c D = values q a b D c) :
    C=D ∧ D ≤ B := by
  have hc := (p.caps hq).2
  obtain ⟨v,hv,hd⟩ := p.last
  have ne : values q v.a v.b v.c D ≠ 0 := by rw [← hd,values_at]; exact hv
  have ne' := ne
  rw [h] at ne'
  refine ⟨le_antisymm hc (p.val _ _ _ _ ne').2.2.1,?_⟩
  by_contra! lt
  apply ne
  exact maximal_last_zero (equation_of_column hq) (unbounded_box q)
    (fun a b c d e => by have := p.val a b c d e; omega) h _ _ _

theorem LastLayer.side (p : LastLayer q A B C D)
    (h : ∀ a b c, values q a b c D = values q a b D c) :
    C=D ∧ B=D ∧ A+1=D := by
  have := p.toPeaks.side p.vanish h
  have := p.a_lt
  have := p.cap
  have := p.b_le
  omega

theorem Peaks.tied (p : Peaks q A B C D) (hq : Vanishes (Z n) q)
    (h : LastSym (values q)) : A+1=B ∧ B=C ∧ C=D := by
  have he := equation_of_column hq
  have hb := unbounded_box q
  obtain ⟨cd,db⟩ := p.side hq (fun a b c => h a b c D)
  have ba := (p.caps hq).1
  have ab : A < B := by
    by_contra! le
    obtain ⟨v,hv,e⟩ := p.first
    have z := maximal_first_zero he hb
      (fun a b c d ne => show a ≤ A ∧ b ≤ A by have := p.val a b c d ne; omega)
      (h A) v.b v.c v.d
    rw [← e,values_at] at z
    exact hv z
  have bc : B ≤ C := by
    by_contra! lt
    obtain ⟨v,hv,e⟩ := p.second
    have hn : values q v.a B v.c v.d ≠ 0 := by rw [← e,values_at]; exact hv
    have ht := (hb _ _ _ _ hn).1
    have t : Tail B (values q) := fun a b c d ne => by have := p.val a b c d ne; omega
    have r := second_face he t v.c v.a v.d (by omega)
    have z (x y : ℕ) : values q x y B v.d = 0 := by
      by_contra ne
      exact lt.not_ge (p.val _ _ _ _ ne).2.2.1
    rw [pair_sym (g := fun x y => values q v.a B x y) (fun i j _ => h v.a B i j),
      jump_vanish (fun i j _ => (z i j).trans (z j i).symm),add_zero,neg_zero] at r
    exact hn r
  omega

theorem Peaks.overlap (p : Peaks q A B C D) (hq : Vanishes (Z n) q)
    (h : LastSym (values q)) (b c d : ℕ) :
    two (fun i j => values q b i j D) c d = values q b D c d := by
  have e := equation_of_column hq
  have hb := unbounded_box q
  obtain ⟨_,bc,cd⟩ := p.tied hq h
  have f := maximal_last_full e hb
    (fun a b c d ne => show c ≤ D ∧ d ≤ D by have := p.val a b c d ne; omega)
    (fun a b c => h a b c D)
  have u := f c d b
  unfold triL at u
  have v := move_all e hb c b D d
  have z : jump c D (fun i j => values q b i j d) = 0 := by
    apply jump_vanish
    intro i j hi
    have l (i j : ℕ) (lo : D < i ∨ D < j) : values q b i j d = 0 := by
      by_contra ne
      have := p.val b i j d ne
      omega
    rw [l _ _ (by omega),l _ _ (by omega)]
  have g : (fun i j => values q i j D d) = fun i j => values q i j d D :=
    funext fun i => funext fun j => h i j D d
  rw [h b D d c,g,z,jump_vanish (g := fun i j => values q b D i j) (fun i j _ => h b D i j)] at v
  unfold two
  linear_combination u - v

#print axioms TasakaFour.Column.LastLayer.side
#print axioms TasakaFour.Column.Peaks.tied
#print axioms TasakaFour.Column.Peaks.overlap
end
end TasakaFour.Column
