import BrownEval

/- Recover an even polynomial from its rational array, by averaging
   two independent signs in even total degree. -/
namespace BrownThree
noncomputable section
variable {d : ℕ} {p : Q3}

def averageXY (q : Q3) : Q3 := fun x y z =>
  (q x y z + q (-x) y z + (q x (-y) z + q (-x) (-y) z)) / 4

theorem H.array (hp : H (2*d) p) : ∃ r : Coeff d, ev0 d r = averageXY p := by
  induction hp with
  | zero =>
    refine ⟨0,?_⟩
    rw [map_zero]
    funext x y z
    simp [averageXY]
  | @add f g _ _ a b =>
    obtain ⟨r,hr⟩ := a
    obtain ⟨s,hs⟩ := b
    refine ⟨r+s,?_⟩
    rw [map_add,hr,hs]
    funext x y z
    simp only [Pi.add_apply,averageXY]
    ring
  | atom a b c t h =>
    rcases Nat.even_or_odd a with ha|ha
    · rcases Nat.even_or_odd b with hb|hb
      · have ha' := ha.neg_pow (α := ℚ)
        have hb' := hb.neg_pow (α := ℚ)
        obtain ⟨i,hi⟩ := ha
        obtain ⟨j,hj⟩ := hb
        let u : Idx d := ⟨i,j,c/2,by omega⟩
        refine ⟨Pi.single u t,?_⟩
        funext x y z
        simp only [ev0_apply,Pi.single_apply,ite_mul,zero_mul,Finset.sum_ite_eq',
          Finset.mem_univ,ite_true,averageXY,ha',hb']
        rw [show 2*u.a=a by change 2*i=a; omega,show 2*u.b=b by change 2*j=b; omega,
          show 2*u.c=c by change 2*(c/2)=c; omega]
        ring
      · refine ⟨0,?_⟩
        rw [map_zero]
        funext x y z
        simp only [averageXY,hb.neg_pow,Pi.zero_apply]
        ring
    · refine ⟨0,?_⟩
      rw [map_zero]
      funext x y z
      simp only [averageXY,ha.neg_pow,Pi.zero_apply]
      ring

theorem Total.array (ht : Total p) (hp : H (2*d) p) :
    ∃ r : symmetric d, ev0 d r.val = p := by
  have h : averageXY p = p := by
    funext x y z
    simp only [averageXY,ht.fst,ht.snd]
    ring
  obtain ⟨r,hr⟩ := hp.array
  rw [h] at hr
  subst p
  exact ⟨⟨r,symmetric_of_ev0 ht⟩,rfl⟩

end
end BrownThree
