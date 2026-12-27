import FourEdgeBox
import FourLateStep
import FourHalf
import FourCost

/-! # Recording the possible exceptions on three large indices -/
namespace TasakaFour.Column
noncomputable section
open LinearMap Module
variable {n m p : ℕ}

abbrev EdgeRecord (p : ℕ) := (Fin 3 × Quad p) → ℚ

/-- The smaller complementary index is u. Of the other three, two have
the form m-u-x and the third has the form m-z. The four parameters
x,y,z,u have sum p. -/
def sample (m : ℕ) (q : Tensor) (k : Fin 6) (v : Quad p) : ℚ :=
  let i := m-v.d-v.a
  let j := m-v.d-v.b
  let w := m-v.c
  let u := v.d
  match k with
  | 0 => q i j u w - q j i u w
  | 1 => q i j w u - q j i w u
  | 2 => q u i j w - q u j i w
  | 3 => q w i j u - q w j i u
  | 4 => q u w i j - q u w j i
  | 5 => q w u i j - q w u j i

theorem val_add (q r : Rows n) : values (q+r) = values q + values r := by
  funext a b c d
  simp only [values,Pi.add_apply]
  split <;> simp

theorem val_smul (x : ℚ) (q : Rows n) : values (x • q) = x • values q := by
  funext a b c d
  simp only [values,Pi.smul_apply]
  split <;> simp

/-- Encode the two orders of the complementary indices by the strict
order between the first two coordinates of v. -/
def orderSlot (k : Fin 3) (v : Quad p) : Fin 6 :=
  if v.b < v.a then ⟨2*k.val,by omega⟩ else ⟨2*k.val+1,by omega⟩

def record (n m p : ℕ) : Rows n →ₗ[ℚ] EdgeRecord p where
  toFun q v := sample m (values q) (orderSlot v.1 v.2) v.2
  map_add' q r := by
    funext ⟨k,v⟩
    change sample m (values (q+r)) (orderSlot k v) v =
      sample m (values q) (orderSlot k v) v + sample m (values r) (orderSlot k v) v
    rw [val_add]
    generalize orderSlot k v = i
    fin_cases i <;> simp [sample] <;> ring
  map_smul' x q := by
    funext ⟨k,v⟩
    change sample m (values (x • q)) (orderSlot k v) v = x • sample m (values q) (orderSlot k v) v
    rw [val_smul]
    generalize orderSlot k v = i
    fin_cases i <;> simp [sample,mul_sub]

theorem sample_thin {q : Tensor} (hb : Box n m q) (hn : n+p=3*m)
    (h : ∀ k, ∀ v : Quad p, sample m q (orderSlot k v) v = 0) : SparseEdge q m := by
  have eq (i j r t : ℕ) (hi : i<j) (hj : j+max 1 (min r t) ≤ m) :
      q i j r t = q j i r t ∧ q r i j t = q r j i t ∧ q r t i j = q r t j i := by
    by_cases ok : i+j+r+t=n ∧ r≤m ∧ t≤m
    · let u := min r t
      let w := max r t
      let v : Quad p := ⟨m-u-i,m-u-j,m-w,u,by unfold u w; omega⟩
      have e₁ : m-v.d-v.a = i := by dsimp [v,u]; omega
      have e₂ : m-v.d-v.b = j := by dsimp [v,u]; omega
      have e₃ : m-v.c = w := by dsimp [v,w]; omega
      rcases le_total r t with hr|ht
      · have ht' : v.b < v.a := by dsimp [v,u]; omega
        have c₁ := h 0 v
        have c₂ := h 1 v
        have c₃ := h 2 v
        simp only [orderSlot,ite_eq_left ht'] at c₁ c₂ c₃
        have hu : v.d=r := min_eq_left hr
        have hw : w=t := max_eq_right hr
        simp only [sample,e₁,e₂,e₃] at c₁ c₂ c₃
        simp only [hu,hw,sub_eq_zero] at c₁ c₂ c₃
        exact ⟨c₁,c₂,c₃⟩
      · let v' : Quad p := ⟨v.b,v.a,v.c,v.d,by have := v.total; omega⟩
        have ht' : ¬ v'.b < v'.a := by dsimp [v',v,u]; omega
        have c₁ := h 0 v'
        have c₂ := h 1 v'
        have c₃ := h 2 v'
        have hu : v.d=t := min_eq_right ht
        have hw : w=r := max_eq_left ht
        simp only [orderSlot,ite_eq_right ht'] at c₁ c₂ c₃
        simp only [sample,v',e₁,e₂,e₃] at c₁ c₂ c₃
        simp only [hu,hw,sub_eq_zero] at c₁ c₂ c₃
        exact ⟨c₁.symm,c₂.symm,c₃.symm⟩
    · have z (a b c d) (he : a+b+c+d ≠ n ∨ m<a ∨ m<b ∨ m<c ∨ m<d) : q a b c d = 0 := by
        by_contra ne
        have := hb a b c d ne
        omega
      rw [z i j r t (by omega),z j i r t (by omega),z r i j t (by omega),
        z r j i t (by omega),z r t i j (by omega),z r t j i (by omega)]
      exact ⟨rfl,rfl,rfl⟩
  exact ⟨fun c d _ _ i j hi hj => (eq i j c d hi hj).1,
    fun a d _ i j hi hj => (eq i j a d hi hj).2.1,
    fun a b i j hi hj => (eq i j a b hi hj).2.2⟩

theorem box_record_zero {q : Rows n} (hz : Vanishes (Z n) q)
    (hw : ∀ v, q v ≠ 0 → v.a ≤ m ∧ v.b ≤ m ∧ v.c ≤ m ∧ v.d ≤ m)
    (hn : n+p=3*m) (hp : 3*p < m) (hr : record n m p q = 0) : q = 0 := by
  have h := boxed hw
  have he := sample_thin h hn (fun k v => congrFun hr (k,v))
  have e := thin_zero (equation_of_column hz) h hn (end_zero hz) hp he
  funext v
  exact (values_at q v).symm.trans (e _ _ _ _)

def boundedSpace (n m : ℕ) : Submodule ℚ (Rows n) where
  carrier := { q | Vanishes (Z n) q ∧
    ∀ v, q v ≠ 0 → v.a ≤ m ∧ v.b ≤ m ∧ v.c ≤ m ∧ v.d ≤ m }
  zero_mem' := ⟨vanishes_iff.mpr (map_zero _),fun _ hv => (hv rfl).elim⟩
  add_mem' := by
    rintro q r ⟨hq,hq'⟩ ⟨hr,hr'⟩
    refine ⟨vanishes_iff.mpr (by rw [map_add,vanishes_iff.mp hq,vanishes_iff.mp hr,add_zero]),?_⟩
    intro v hv
    by_cases h : q v=0
    · exact hr' v (by simpa [h] using hv)
    · exact hq' v h
  smul_mem' := by
    rintro x q ⟨hq,hq'⟩
    refine ⟨vanishes_iff.mpr (by rw [map_smul,vanishes_iff.mp hq,smul_zero]),?_⟩
    intro v hv
    exact hq' v (fun he => hv (by simp [he]))

theorem bounded_dim (hn : n+p=3*m) (hp : 3*p < m) :
    finrank ℚ (boundedSpace n m) ≤ 3 * (p+3).choose 3 := by
  let f := (record n m p).domRestrict (boundedSpace n m)
  have hin : Function.Injective f := by
    intro q r he
    have hh := (q-r).property
    have z : record n m p (q-r).val = 0 := (map_sub (record n m p) q.val r.val).trans
      (sub_eq_zero.mpr he)
    exact sub_eq_zero.mp (Subtype.ext (box_record_zero hh.1 hh.2 hn hp z))
  have d := finrank_le_finrank_of_injective hin
  rwa [finrank_pi,Fintype.card_prod,Fintype.card_fin,card_Quad] at d

#print axioms TasakaFour.Column.bounded_dim
end
end TasakaFour.Column
