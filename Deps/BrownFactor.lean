import BrownPoly

/- Divide by the eight signed linear forms. Distinctness is checked at a
   single separating vector, then cancellation is polynomial cancellation. -/
namespace BrownThree
noncomputable section

def repl (t : ℂ) (x : D) : D := ![t, x 1, x 2, x 3]

theorem Poly.replVar {r : Four} (hr : Poly r) (i : Fin 4) :
    Poly (fun x => repl (r x) x i) := by
  fin_cases i
  · exact hr
  · exact Poly.var 1
  · exact Poly.var 2
  · exact Poly.var 3

theorem Poly.repl {f r : Four} (hf : Poly f) (hr : Poly r) :
    Poly (fun x => f (BrownThree.repl (r x) x)) :=
  hf.comp (v := fun x => BrownThree.repl (r x) x) hr.replVar

private theorem repl_sub (x : D) (s : ℂ) (i : Fin 4) :
    x i - repl s x i = (x 0 - s) * (if i = 0 then 1 else 0) := by
  fin_cases i <;> simp [repl]

theorem Poly.split {f r : Four} (hf : Poly f) (hr : Poly r) :
    ∃ q : Four, Poly q ∧ ∀ x, f x - f (BrownThree.repl (r x) x) = (x 0 - r x)*q x := by
  induction hf with
  | cn c => exact ⟨_, Poly.cn 0, fun x => by simp⟩
  | add _ _ ha hb =>
    obtain ⟨a, pa, ea⟩ := ha
    obtain ⟨b, pb, eb⟩ := hb
    refine ⟨_, pa.add pb, fun x => ?_⟩
    dsimp only
    linear_combination ea x + eb x
  | @mulVar f hf i ih =>
    obtain ⟨a, pa, ea⟩ := ih
    let c : ℂ := if i = 0 then 1 else 0
    refine ⟨_, (pa.mulVar i).add ((hf.repl hr).mul (Poly.cn c)), fun x => ?_⟩
    dsimp only [c]
    linear_combination x i * ea x + f (BrownThree.repl (r x) x) * repl_sub x (r x) i

abbrev Signs := ℂ × ℂ × ℂ

def root (s : Signs) (x : D) : ℂ := s.1*x 1 + s.2.1*x 2 + s.2.2*x 3

theorem poly_root (s : Signs) : Poly (root s) :=
  ((Poly.cn s.1).mulVar 1 |>.add ((Poly.cn s.2.1).mulVar 2)).add
    ((Poly.cn s.2.2).mulVar 3)

def factorProduct (l : List Signs) (x : D) : ℂ :=
  (l.map (fun s => x 0 - root s x)).prod

def testPoint : D := ![0,1,2,4]

theorem divide_forms (l : List Signs)
    (hd : (l.map (fun s => root s testPoint)).Nodup)
    {f : Four} (hf : Poly f)
    (hz : ∀ s ∈ l, ∀ x, f (repl (root s x) x) = 0) :
    ∃ q : Four, Poly q ∧ ∀ x, f x = factorProduct l x * q x := by
  induction l generalizing f with
  | nil => exact ⟨f, hf, fun x => by simp [factorProduct]⟩
  | cons s l ih =>
    rw [List.map_cons, List.nodup_cons] at hd
    obtain ⟨g, pg, eg⟩ := hf.split (poly_root s)
    have hfg (x : D) : f x = (x 0 - root s x)*g x := by
      simpa only [hz s List.mem_cons_self x, sub_zero] using eg x
    have hg (t) (ht : t ∈ l) (x : D) : g (repl (root t x) x) = 0 := by
      have ne : root t testPoint - root s testPoint ≠ 0 := by
        exact sub_ne_zero.mpr (fun eq => hd.1 (List.mem_map.mpr ⟨t,ht,eq⟩))
      apply Poly.cancel ((poly_root t).sub (poly_root s)) (pg.repl (poly_root t)) testPoint ne _ x
      intro y
      exact (hfg (repl (root t y) y)).symm.trans (hz t (List.mem_cons_of_mem s ht) y)
    obtain ⟨q,pq,eq⟩ := ih hd.2 pg hg
    refine ⟨q,pq,fun x => ?_⟩
    rw [hfg, eq]
    simp only [factorProduct,List.map_cons,List.prod_cons,mul_assoc]

def signs : List Signs :=
  [(1,1,1),(1,1,-1),(1,-1,1),(1,-1,-1),
   (-1,1,1),(-1,1,-1),(-1,-1,1),(-1,-1,-1)]

theorem signs_sep : (signs.map (fun s => root s testPoint)).Nodup := by
  norm_num [signs,root,testPoint,List.nodup_cons]

def coordProd (x : D) : ℂ := x 0*x 1*x 2*x 3
def quartic (x : D) : ℂ :=
  x 0^4+x 1^4+x 2^4+x 3^4 -
  2*(x 0^2*x 1^2+x 0^2*x 2^2+x 0^2*x 3^2+x 1^2*x 2^2+x 1^2*x 3^2+x 2^2*x 3^2)
def discr (x : D) : ℂ := quartic x ^ 2 - 64 * coordProd x ^ 2

set_option maxHeartbeats 2000000 in
theorem product_eq (x : D) : factorProduct signs x = discr x := by
  simp only [factorProduct,signs,root,List.map_cons,List.map_nil,List.prod_cons,
    List.prod_nil,discr,quartic,coordProd]
  ring

def IsEven4 (f : Four) : Prop := ∀ a b c d : ℂ,
  f ![-a,b,c,d] = f ![a,b,c,d] ∧ f ![a,-b,c,d] = f ![a,b,c,d] ∧
  f ![a,b,-c,d] = f ![a,b,c,d] ∧ f ![a,b,c,-d] = f ![a,b,c,d]

theorem eight_factors {f : Four} (hf : Poly f) (he : IsEven4 f)
    (hz : ∀ a b c d : ℂ, a+b+c+d=0 → f ![a,b,c,d]=0) :
    ∃ q : Four, Poly q ∧ ∀ x, f x = discr x * q x := by
  have hm (a b c d : ℂ) := (he a b c d).2.1
  have hn (a b c d : ℂ) := (he a b c d).2.2.1
  have ho (a b c d : ℂ) := (he a b c d).2.2.2
  have hv (b c d : ℂ) := hz (-(b+c+d)) b c d (by ring)
  have hall : ∀ s ∈ signs, ∀ x, f (repl (root s x) x) = 0 := by
    intro s hs x
    simp only [signs,List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · simpa only [repl,root,one_mul,neg_add,neg_neg,hm,hn,ho] using hv (-x 1) (-x 2) (-x 3)
    · simpa only [repl,root,one_mul,neg_one_mul,neg_add,neg_neg,hm,hn] using hv (-x 1) (-x 2) (x 3)
    · simpa only [repl,root,one_mul,neg_one_mul,neg_add,neg_neg,hm,ho] using hv (-x 1) (x 2) (-x 3)
    · simpa only [repl,root,one_mul,neg_one_mul,neg_add,neg_neg,hm] using hv (-x 1) (x 2) (x 3)
    · simpa only [repl,root,one_mul,neg_one_mul,neg_add,neg_neg,hn,ho] using hv (x 1) (-x 2) (-x 3)
    · simpa only [repl,root,one_mul,neg_one_mul,neg_add,neg_neg,hn] using hv (x 1) (-x 2) (x 3)
    · simpa only [repl,root,one_mul,neg_one_mul,neg_add,neg_neg,ho] using hv (x 1) (x 2) (-x 3)
    · simpa only [repl,root,one_mul,neg_one_mul,neg_add,neg_neg] using hv (x 1) (x 2) (x 3)
  obtain ⟨q,pq,eq⟩ := divide_forms signs signs_sep hf hall
  exact ⟨q,pq,fun x => by rw [eq,product_eq]⟩

end
end BrownThree
