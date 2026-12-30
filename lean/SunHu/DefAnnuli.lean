import SunHu.DefNets

/-! A simultaneous, deterministic choice of maximal nets and disjoint
annuli. These arguments hold for the quotient metric as well. -/
open Finset Real SunHu.Nets
open scoped Classical
noncomputable section
namespace SunHu.Defect

variable {α : Type*} [MetricSpace α]

theorem maximal (P : Finset α) (r : ℝ) (hr : 0 ≤ r) :
    ∃ N ⊆ P, Sparse N r ∧ Covers P N r := by
  let T := P.powerset.filter (fun S => Sparse S r)
  have e : ∅ ∈ T := mem_filter.mpr ⟨mem_powerset.mpr (empty_subset _),by simp [Sparse]⟩
  obtain ⟨N,h,k⟩ := exists_max_image T card ⟨_,e⟩
  obtain ⟨u,v⟩ := mem_filter.mp h
  have a := mem_powerset.mp u
  refine ⟨N,a,v,?_⟩
  intro x hx
  by_cases i : x ∈ N
  · exact ⟨x,i,by simpa using hr⟩
  by_contra! b
  have w : Sparse (insert x N) r := by
    intro y hy z hz ne
    rcases mem_insert.mp hy with rfl|uy <;> rcases mem_insert.mp hz with rfl|uz
    · exact (ne rfl).elim
    · exact b _ uz
    · rw [dist_comm]
      exact b _ uy
    · exact v _ uy _ uz ne
  have c := k (insert x N) (mem_filter.mpr
    ⟨mem_powerset.mpr (insert_subset hx a),w⟩)
  rw [card_insert_of_notMem i] at c
  omega

/-- The choices can be made with arbitrary d as small as needed;
using the parameters from the paper rather than fixing the annuli. -/
structure Geometry where
  B : ℝ
  d : ℝ
  A : ℝ
  c : ℝ
  C : ℝ
  growth : 4 ≤ B
  dpos : 0 < d
  Cpos : 0 < C
  width : c < C
  wide : 2*C < A
  room : 2*A+4*d < d*B
  inner : d+C/B < c
  outer : C < A-d-C/B

namespace Geometry
variable (g : Geometry) {m : Marks α} {β : ℝ}
theorem bpos : 0 < g.B := by linarith [g.growth]
theorem dlt : g.d < g.c := by linarith [g.inner,div_pos g.Cpos g.bpos]
theorem Alt : 2*g.C < g.A := g.wide
theorem Apos : 0 < g.A := by linarith [g.Cpos,g.Alt]
def R (β : ℝ) := Scale.R β g.B
theorem rp (h : 1 ≤ β) (i : ℕ) : 0 < g.R β i :=
  lt_of_lt_of_le (sq_pos_of_pos (zero_lt_one.trans_le h))
    (Scale.lower (by linarith [g.growth]) _ _)
theorem next (β : ℝ) (i) : g.R β (i+1) = g.B*g.R β i := by
  unfold R Scale.R
  rw [pow_succ]; ring
theorem increase (h : 1 ≤ β) : Monotone (g.R β) := by
  apply monotone_nat_of_le_succ
  intro i
  rw [g.next]
  exact le_mul_of_one_le_left (g.rp h _).le (by linarith [g.growth])
theorem ratio (h : 1 ≤ β) {i j : ℕ} (e : i < j) :
    g.C*g.R β i ≤ g.C/g.B * g.R β j := by
  have t : g.R β (i+1) ≤ g.R β j := g.increase h e
  rw [g.next] at t
  rw [div_mul_eq_mul_div,le_div_iff₀ g.bpos]
  linarith [mul_le_mul_of_nonneg_left t g.Cpos.le]

variable (m β)
def net (i : ℕ) :=
  (maximal (m.active β g.B i) (g.d*g.R β i) (mul_nonneg g.dpos.le
    (by have := g.bpos; unfold R Scale.R; positivity))).choose
theorem net_data (i : ℕ) : g.net m β i ⊆ m.active β g.B i ∧
    Sparse (g.net m β i) (g.d*g.R β i) ∧ Covers (m.active β g.B i) (g.net m β i)
    (g.d*g.R β i) := by
  unfold net
  exact (maximal _ _ (mul_nonneg g.dpos.le
    (by have := g.bpos; unfold R Scale.R; positivity))).choose_spec
def isoAt (i : ℕ) := isolated (g.net m β i) (g.A*g.R β i)
def annuli (j : ℕ) : Finset (ℕ × α) :=
  (range j).biUnion fun i => (g.isoAt m β i).image (Prod.mk i)

theorem mem_annuli {i j : ℕ} {x : α} :
    (i,x) ∈ g.annuli m β j ↔ i < j ∧ x ∈ g.isoAt m β i := by
  simp [annuli]
theorem card_annuli (j : ℕ) :
    (g.annuli m β j).card = ∑ i ∈ range j, (g.isoAt m β i).card := by
  unfold annuli
  rw [card_biUnion]
  · apply sum_congr rfl
    intro i _
    exact card_image_of_injective _ (fun _ _ e => (Prod.mk.inj e).2)
  · intro i _ l _ e
    apply disjoint_left.mpr
    intro z a b
    obtain ⟨x,_,rfl⟩ := mem_image.mp a
    obtain ⟨y,_,w⟩ := mem_image.mp b
    exact e (Prod.mk.inj w).1.symm

variable {β} {m}
theorem nets_bound (h : 1 ≤ β) {j : ℕ} (present : (m.active β g.B j).Nonempty) :
    (∑ i ∈ range (j+1), ((g.net m β i).card:ℝ)) ≤ 2*m.W + (g.annuli m β j).card ∧
    (j:ℝ)+1 ≤ 4*(m.W + (g.annuli m β j).card) := by
  obtain ⟨x,y⟩ := present
  obtain ⟨v,w,_⟩ := (g.net_data m β j).2.2 x y
  have a : ∀ i < j, Sparse (g.net m β (i+1)) (2*(g.d*g.R β i + g.A*g.R β i)) := by
    intro i _ u hu v hv ne
    have e := (g.net_data m β (i+1)).2.1 _ hu _ hv ne
    rw [g.next] at e
    linarith [mul_lt_mul_of_pos_right g.room (g.rp h i),mul_pos g.dpos (g.rp h i)]
  have b : ∀ i < j, Sparse (g.net m β j) (2*(g.d*g.R β i)) := by
    intro i ij u hu v hv ne
    have t := (g.net_data m β j).2.1 _ hu _ hv ne
    have l : g.R β (i+1) ≤ g.R β j := g.increase h ij
    rw [g.next] at l
    linarith [mul_lt_mul_of_pos_right g.room (g.rp h i),mul_pos g.dpos (g.rp h i),
      mul_pos g.Apos (g.rp h i),mul_le_mul_of_nonneg_left l g.dpos.le]
  obtain ⟨o,k⟩ := Nets.total j (m.monotone (by linarith [g.growth]))
    (fun i _ => (g.net_data m β i).1) (fun i _ => (g.net_data m β i).2.2)
    (a:=fun i => g.A*g.R β i) (fun i _ => (mul_pos g.Apos (g.rp h i)).le)
    a b ⟨v,w⟩
  change _ ≤ 2*(m.active β g.B j).card + ∑ i ∈ range j, (g.isoAt m β i).card at o
  change _ ≤ 2*(m.active β g.B j).card + (∑ i ∈ range j, (g.isoAt m β i).card)
    + _ at k
  rw [←g.card_annuli] at o k
  have oc := (Nat.cast_le (α:=ℝ)).mpr o
  have kc := (Nat.cast_le (α:=ℝ)).mpr k
  push_cast at oc kc
  have d := m.delay_bound g.growth h j
  constructor <;> linarith [m.card_le β g.B j, Nat.cast_nonneg (α:=ℝ) (g.annuli m β j).card]



def band (β : ℝ) (p : ℕ × α) :=
  {u : α | g.c*g.R β p.1 ≤ dist u p.2 ∧ dist u p.2 ≤ g.C*g.R β p.1}

theorem separation {j : ℕ} {z x : α}
    (iso : z ∈ g.isoAt m β j) (e : x ∈ m.active β g.B j) :
    dist x z ≤ g.d*g.R β j ∨ (g.A-g.d)*g.R β j < dist x z := by
  obtain ⟨y,t,u⟩ := (g.net_data m β j).2.2 _ e
  by_cases k : z = y
  · exact Or.inl (k.symm ▸ u)
  have p := (mem_filter.mp iso).2 _ t k
  exact Or.inr (by linarith [dist_triangle z x y,dist_comm x z])

theorem no_active (h : 1 ≤ β) {j : ℕ} {x z : α}
    (iso : z ∈ g.isoAt m β j) (mem : x ∈ g.band β (j,z)) : x ∉ m.active β g.B j := by
  intro e
  change g.c*g.R β j ≤ dist x z ∧ dist x z ≤ g.C*g.R β j at mem
  have k : g.C < g.A-g.d := by linarith [g.outer,div_pos g.Cpos g.bpos]
  rcases g.separation iso e with a|a
  · linarith [mem.1,mul_lt_mul_of_pos_right g.dlt (g.rp h j)]
  · linarith [mem.2,mul_lt_mul_of_pos_right k (g.rp h j)]

theorem different (h : 1 ≤ β) {i k : ℕ} {x z : α}
    (a : x ∈ g.isoAt m β i) (b : z ∈ g.isoAt m β k) (lt : i < k) :
    Disjoint (g.band β (i,x)) (g.band β (k,z)) := by
  have m' := m.monotone (β:=β) (B:=g.B) (by linarith [g.growth])
  have v : x ∈ m.active β g.B k := m' lt.le
    ((g.net_data m β i).1 (mem_filter.mp a).1)
  apply Set.disjoint_left.mpr
  rintro y ⟨_,(u : dist y x ≤ g.C*g.R β i)⟩ ⟨(l : g.c*g.R β k ≤ dist y z),w⟩
  change dist y z ≤ g.C*g.R β k at w
  have d := g.ratio h lt
  rcases g.separation b v with e|e
  · linarith [dist_triangle y x z,mul_lt_mul_of_pos_right g.inner (g.rp h k)]
  · linarith [dist_triangle x y z,dist_comm y x,mul_lt_mul_of_pos_right g.outer (g.rp h k)]

/-- All enlarged annuli in a single realization are disjoint, including
annuli selected at different levels from nets that need not be nested. -/
theorem disjoint (h : 1 ≤ β) (m : Marks α) (j : ℕ) :
    (↑(g.annuli m β j) : Set (ℕ × α)).PairwiseDisjoint (g.band β) := by
  rintro ⟨i,x⟩ hi ⟨k,z⟩ hk ne
  have a := (g.mem_annuli m β).mp hi
  have b := (g.mem_annuli m β).mp hk
  rcases lt_trichotomy i k with e|rfl|e
  · exact g.different h a.2 b.2 e
  · have v : x ≠ z := fun eq => ne (by rw [eq])
    have u := (mem_filter.mp a.2).2 z (mem_filter.mp b.2).1 v
    apply Set.disjoint_left.mpr
    rintro y ⟨_,h₁⟩ ⟨_,h₂⟩
    change dist y x ≤ g.C*g.R β i at h₁
    change dist y z ≤ g.C*g.R β i at h₂
    linarith [dist_triangle_left x z y,mul_lt_mul_of_pos_right g.wide (g.rp h i)]
  · exact (g.different h b.2 a.2 e).symm

def delayed (m : Marks α) (β : ℝ) (j : ℕ) :=
  (g.annuli m β j).filter fun a => ∃ y ∈ m.selected, y.2 ∈ g.band β a

theorem delayed_count (h : 1 ≤ β) (m : Marks α) (j : ℕ) :
    (g.delayed m β j).card ≤ m.selected.card := by
  let U := g.delayed m β j
  let Q := fun x => m.selected.filter (fun y => y.2 ∈ g.band β x)
  have pos (x) (hx : x ∈ U) : 1 ≤ (Q x).card := by
    obtain ⟨y,l,t⟩ := (mem_filter.mp hx).2
    exact card_pos.mpr ⟨y,mem_filter.mpr ⟨l,t⟩⟩
  have s : (U : Set (ℕ × α)).PairwiseDisjoint Q := by
    intro x hx y hy ne
    apply disjoint_left.mpr
    intro z l k
    exact Set.disjoint_left.mp
      (g.disjoint h m j (mem_filter.mp hx).1 (mem_filter.mp hy).1 ne)
      (mem_filter.mp l).2 (mem_filter.mp k).2
  have sub : U.biUnion Q ⊆ m.selected := by
    intro z hz
    obtain ⟨y,_,q⟩ := mem_biUnion.mp hz
    exact (mem_filter.mp q).1
  have a := sum_le_sum pos
  rw [sum_const,smul_eq_mul,mul_one,←card_biUnion s] at a
  exact a.trans (card_le_card sub)

def usable (m : Marks α) (β : ℝ) (j : ℕ) :=
  g.annuli m β j \ g.delayed m β j

theorem clean_band (h : 1 ≤ β) {j : ℕ} {x : ℕ × α}
    (a : x ∈ g.usable m β j) {u : α} (e : u ∈ g.band β x) :
    u ∉ m.failures ∧ ∀ y ∈ m.selected, y.2 ≠ u := by
  obtain ⟨k,t⟩ := mem_sdiff.mp a
  obtain ⟨i,z⟩ := x
  refine ⟨fun v => g.no_active h ((g.mem_annuli m β).mp k).2 e
    (m.in_active.mpr (Or.inl v)),?_⟩
  rintro y hy rfl
  exact t (mem_filter.mpr ⟨k,y,hy,e⟩)

/-- The scale gain survives dropping every annulus that contains any
selected point, whether the corresponding bit was ever installed or not. -/
theorem horizon (h : 1 ≤ β) {j : ℕ} (present : (m.active β g.B j).Nonempty) :
    (j:ℝ)+1 ≤ 8*(m.W + (g.usable m β j).card) := by
  have d := g.delayed_count h m j
  have a : (g.annuli m β j).card ≤ (g.usable m β j).card + m.selected.card := by
    unfold usable
    have b := card_sdiff_add_card_inter (g.annuli m β j) (g.delayed m β j)
    have c : (g.annuli m β j ∩ g.delayed m β j).card ≤ m.selected.card :=
      (card_le_card inter_subset_right).trans d
    omega
  have k := (Nat.cast_le (α:=ℝ)).mpr a
  rw [Nat.cast_add] at k
  linarith [(g.nets_bound h present).2,m.cardinal.1,
    Nat.cast_nonneg (α:=ℝ) m.failures.card,Nat.cast_nonneg (α:=ℝ) (g.usable m β j).card]

end Geometry
end SunHu.Defect
