import SunHu.DefTrigger

/-! From disjoint metric bands to additive costs at a common mean
configuration. Spatial contributions may be point masses (energy) or
diffuse (uncovered area). -/
open Real Finset MeasureTheory
open scoped Classical
noncomputable section
namespace SunHu.Defect

variable {g : Geometry} {β : ℝ} {j Z : ℕ} {u : Layout g β j Z}

theorem inside_enlargement {r x y : ℝ} (rp : 0 < r)
    (c : g.c ≤ 1/128) (C : 100 ≤ g.C)
    (perturb : |x-y| ≤ x/10)
    (inner : r/64 ≤ y) (outer : y ≤ 80*r) :
    g.c*r ≤ x ∧ x ≤ g.C*r := by
  obtain ⟨b,t⟩ := abs_le.mp perturb
  constructor <;> linarith [mul_le_mul_of_nonneg_right c rp.le,
    mul_le_mul_of_nonneg_right C rp.le]

theorem Layout.active_center {a : ℕ × u.α}
    (h : a ∈ u.bands) : a.2 ∈ u.marks.active β g.B a.1 := by
  obtain ⟨i,x⟩ := a
  have e := (g.mem_annuli u.marks β).mp (mem_sdiff.mp h).1
  exact (g.net_data _ _ i).1 (mem_filter.mp e.2).1

theorem active_support {α : Type*} [MetricSpace α] {m : Marks α}
    {a : ℕ × α} (h : a ∈ g.usable m β j) :
    a.2 ∈ m.active β g.B a.1 := by
  obtain ⟨i,x⟩ := a
  have e := (g.mem_annuli m β).mp (mem_sdiff.mp h).1
  exact (g.net_data _ _ i).1 (mem_filter.mp e.2).1

theorem fixed_center {α : Type*} [MetricSpace α] {m : Marks α} {K : Finset α}
    (f : m.failures ⊆ K) (r : ∀ a ∈ m.selected, a.2 ∈ K)
    {a : ℕ × α} (h : a ∈ g.usable m β j) : a.2 ∈ K := by
  rcases m.in_active.mp (active_support h) with e|⟨y,z,_,t⟩
  · exact f e
  · rw [←t]; exact r y z

/-- A resource tracked between the sample and the mean. No separate
bound on the number of annuli meeting a resource is imposed. -/
structure Allocation (u : Layout g β j Z) (L : ℝ) where
  S : Type
  [space : MeasurableSpace S]
  ν : Measure S
  [finite : IsFiniteMeasure ν]
  sample : S → u.α
  mean : S → u.α
  region : ℕ × u.α → Set S
  measurable : ∀ a ∈ u.bands, MeasurableSet (region a)
  cost : ν.real Set.univ ≤ L
  width : g.c ≤ 1/128 ∧ 100 ≤ g.C
  small : ∀ a ∈ u.bands, ∀ x ∈ region a,
    dist (sample x) (mean x) ≤ dist (sample x) a.2/10
  located : ∀ a ∈ u.bands, ∀ x ∈ region a,
    g.R β a.1/64 ≤ dist (mean x) a.2 ∧ dist (mean x) a.2 ≤ 80*g.R β a.1

attribute [instance] Allocation.space Allocation.finite
namespace Allocation
variable {L : ℝ} (q : Allocation u L)

def energy (a : ℕ × u.α) := q.ν.real (q.region a)
theorem energy_nn (a) : 0 ≤ q.energy a := measureReal_nonneg

theorem volume_charge (h : 1 ≤ β) : ∑ a ∈ u.bands, q.energy a ≤ L := by
  have k (a) (ha : a ∈ u.bands) (x) (hx : x ∈ q.region a) : q.sample x ∈ g.band β a := by
    have m := q.located a ha _ hx
    have e := abs_dist_sub_le (q.sample x) (q.mean x) a.2
    exact inside_enlargement (g.rp h _) q.width.1 q.width.2
      (e.trans (q.small a ha x hx)) m.1 m.2
  have d : (u.bands : Set (ℕ × u.α)).PairwiseDisjoint q.region := by
    intro a ha b hb ne
    apply Set.disjoint_left.mpr
    intro x hx hy
    exact Set.disjoint_left.mp (g.disjoint h u.marks j (mem_sdiff.mp ha).1
      (mem_sdiff.mp hb).1 ne) (k a ha x hx) (k b hb x hy)
  unfold energy
  rw [←measureReal_biUnion_finset d q.measurable]
  exact (measureReal_mono (Set.subset_univ _)).trans q.cost

end Allocation

def reserve (R : ℝ) := Wall.ψ (1-2/R)

theorem reserve_nn {R : ℝ} (h : 8 ≤ R) : 0 ≤ reserve R := by
  have r : 0 < R := by linarith
  exact (mul_nonneg penalty_pos.le (by positivity : 0 ≤ R^8)).trans
    (wall_cost h le_rfl (by linarith [show 0 < 2/R by positivity]))

theorem reserve_sum {ι τ : Type*} [Fintype ι] (b : BitFibre ι)
    (nn : ∀ i ∈ b.reserved, 0 ≤ b.wall i)
    (A : Finset τ) (assign : τ → ι)
    (sub : ∀ a ∈ A, assign a ∈ b.reserved)
    (distinct : Set.InjOn assign A) (R : τ → ℝ)
    (failed : ∀ a ∈ A, ∃ x : ℝ, 1-2/R a ≤ x ∧ x < 1 ∧ Wall.ψ x ≤ b.wall (assign a)) :
    ∑ a ∈ A, reserve (R a) ≤ ∑ i ∈ b.reserved, b.wall i := by
  apply le_trans (b:=∑ a ∈ A, b.wall (assign a))
  · apply sum_le_sum
    intro a h
    obtain ⟨x,t,p,m⟩ := failed a h
    apply le_trans _ m
    exact Wall.increasing (t.trans_lt p) p t
  rw [←sum_image distinct]
  exact sum_le_sum_of_subset_of_nonneg (image_subset_iff.mpr sub)
    (fun i h _ => nn i h)

end SunHu.Defect
