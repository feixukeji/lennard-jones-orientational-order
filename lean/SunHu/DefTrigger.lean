import SunHu.DefDomain
import SunHu.Jump

/-! Packing the genuine centre integrals of (3.2) and summing their
contribution over all successful tests. The measure in the statement
can be the area measure on the torus. For a fixed scale only the
Euclidean ball-volume identity in the injectivity radius is used. -/
open Real Finset MeasureTheory Metric
open scoped Classical
noncomputable section
namespace SunHu.Defect

variable {g : Geometry} {β κ : ℝ} {j Z : ℕ} (u : Layout g β j Z)

theorem Layout.bands_separated (u : Layout g β j Z)
    {p q : ℕ × u.α} (hp : p ∈ u.bands) (hq : q ∈ u.bands)
    (same : p.1 = q.1) (ne : p ≠ q) :
    g.A * g.R β p.1 < dist p.2 q.2 := by
  obtain ⟨i,x⟩ := p
  obtain ⟨k,y⟩ := q
  change i = k at same
  subst k
  have a := (g.mem_annuli _ _).mp (mem_sdiff.mp hp).1
  have b := (g.mem_annuli _ _).mp (mem_sdiff.mp hq).1
  exact (mem_filter.mp a.2).2 y (mem_filter.mp b.2).1
    (fun eq => ne (by rw [eq]))

theorem Layout.bands_time (u : Layout g β j Z)
    {p : ℕ × u.α} (hp : p ∈ u.bands) : p.1 < j := by
  obtain ⟨i,x⟩ := p
  exact ((g.mem_annuli _ _).mp (mem_sdiff.mp hp).1).1

def income (R κ β : ℝ) (p : ℝ) := Jump.exitRate (κ*β) p / R^2

theorem successful_stage {α τ : Type*} [MetricSpace α] [MeasurableSpace α]
    [BorelSpace α] (ν : Measure α) [IsFiniteMeasure ν]
    {S : Finset τ} (x : τ → α) {r R : ℝ}
    (rp : 0 < r) (size : 0 < R) (k : 0 < κ) (p : 0 < β)
    (sep : ∀ i ∈ S, ∀ h ∈ S, i ≠ h → 2*(r*R/4) < dist (x i) (x h))
    (area : ∀ i ∈ S, ν.real (closedBall (x i) (r*R/4)) = (r*R/4)^2*π)
    {w : α → ℝ} (m : Measurable w) (nn : ∀ y, 0 ≤ w y)
    (pass : ∀ i ∈ S, ∀ y ∈ closedBall (x i) (r*R/4), 1 ≤ w y) :
    (∑ _i ∈ S, π*r^2*κ*β/32) ≤ ∫ y, income R κ β (w y) ∂ν := by
  let D (i : τ) := closedBall (x i) (r*R/4)
  let f y := income R κ β (w y)
  have nonneg (y) : 0 ≤ f y := div_nonneg
    (Jump.exit_range (mul_pos k p).le (nn _)).1 (sq_nonneg _)
  have meas : Measurable f := by unfold f income Jump.exitRate;fun_prop
  have int : Integrable f ν := by
    apply Integrable.of_bound meas.aestronglyMeasurable (κ*β/R^2)
    apply ae_of_all
    intro y
    rw [Real.norm_eq_abs,abs_of_nonneg (nonneg _)]
    exact div_le_div_of_nonneg_right (Jump.exit_range (mul_pos k p).le (nn _)).2.1
      (sq_nonneg _)
  have inc (i) (hi : i ∈ S) : π*r^2*κ*β/32 ≤ ∫ y in D i, f y ∂ν := by
    have u : ∀ y ∈ D i, κ*β/2/R^2 ≤ f y := fun y hy =>
      div_le_div_of_nonneg_right ((Jump.exit_range (mul_pos k p).le (nn _)).2.2
        (pass i hi y hy)) (sq_nonneg _)
    apply le_trans _ (setIntegral_mono_on (integrableOn_const) int.integrableOn
      measurableSet_closedBall u)
    rw [setIntegral_const,smul_eq_mul,area i hi]
    exact le_of_eq (by field_simp;ring)
  have d : (S : Set τ).PairwiseDisjoint D := by
    intro i hi h hh ne
    apply Set.disjoint_left.mpr
    intro y a b
    have g := sep i hi h hh ne
    linarith [dist_triangle_left (x i) (x h) y,mem_closedBall.mp a,mem_closedBall.mp b]
  apply (sum_le_sum inc).trans
  rw [←integral_biUnion_finset S (fun _ _ => measurableSet_closedBall) d
    (fun _ _ => int.integrableOn)]
  exact setIntegral_le_integral int (ae_of_all _ nonneg)


/-- A common centre integration with the physical rates in (3.2).
The pointwise inequality on balls is the local chart test still needed
from the geometric construction. -/
structure Trigger (u : Layout g β j Z) (success : Finset (ℕ × u.α))
    (exitRate : ℝ) where
  α : Type
  [metric : MetricSpace α]
  [ms : MeasurableSpace α]
  [borel : BorelSpace α]
  ν : Measure α
  [finite : IsFiniteMeasure ν]
  center : u.α → α
  far : ∀ x y, dist x y ≤ dist (center x) (center y)
  cz : ℝ
  rate : ℝ
  cp : 0 < cz
  rp : 0 < rate
  room : cz/2 ≤ g.A
  fitted : success ⊆ u.bands
  area : ∀ a ∈ success,
    ν.real (closedBall (center a.2) (cz*g.R β a.1/4)) = (cz*g.R β a.1/4)^2*π
  w : ℕ → α → ℝ
  measurable : ∀ i < j, Measurable (w i)
  positive : ∀ i < j, ∀ y, 0 ≤ w i y
  pass : ∀ a ∈ success, ∀ y ∈ closedBall (center a.2) (cz*g.R β a.1/4), 1 ≤ w a.1 y
  formula : exitRate = ∑ i ∈ range j, ∫ y, income (g.R β i) rate β (w i y) ∂ν

attribute [instance] Trigger.metric Trigger.ms Trigger.borel Trigger.finite

variable {u} {success : Finset (ℕ × u.α)} {exitRate : ℝ}
theorem Trigger.paid (h : 1 ≤ β) (t : Trigger u success exitRate)
    (scale : κ ≤ π*t.cz^2*t.rate/32) :
    (∑ _i ∈ success, κ*β) ≤ exitRate := by
  have p := zero_lt_one.trans_le h
  rw [←sum_fiberwise_of_maps_to (s:=success) (t:=range j) (g:=Prod.fst)
    (fun a ha => mem_range.mpr (u.bands_time (t.fitted ha))),t.formula]
  apply sum_le_sum
  intro i hi
  have le := mem_range.mp hi
  have m : 0 < g.R β i := g.rp h i
  let A := success.filter (fun a => a.1 = i)
  have sep (a) (ha : a ∈ A) (b) (hb : b ∈ A) (ne : a ≠ b) :
      2*(t.cz*g.R β i/4) < dist (t.center a.2) (t.center b.2) := by
    obtain ⟨f,k⟩ := mem_filter.mp ha
    obtain ⟨q,e⟩ := mem_filter.mp hb
    have s := (u.bands_separated (t.fitted f) (t.fitted q) (k.trans e.symm) ne).trans_le
      (t.far _ _)
    rw [k] at s
    linarith [mul_le_mul_of_nonneg_right t.room m.le]
  have ar (a) (ha : a ∈ A) :
      t.ν.real (closedBall (t.center a.2) (t.cz*g.R β i/4)) = (t.cz*g.R β i/4)^2*π := by
    obtain ⟨s,k⟩ := mem_filter.mp ha
    simpa only [k] using t.area a s
  have ok (a) (ha : a ∈ A) : ∀ y ∈ closedBall (t.center a.2) (t.cz*g.R β i/4), 1 ≤ t.w i y := by
    obtain ⟨s,k⟩ := mem_filter.mp ha
    simpa only [k] using t.pass a s
  apply le_trans _ (successful_stage t.ν (S:=A) (fun a => t.center a.2) t.cp m t.rp p sep ar
    (t.measurable _ le) (t.positive _ le) ok)
  exact sum_le_sum fun _ _ => by linarith [mul_le_mul_of_nonneg_right scale p.le]

theorem reserved_paid {ι τ : Type*} [Fintype ι] (b : BitFibre ι)
    (nn : ∀ i ∈ b.reserved, 0 ≤ b.wall i)
    (A : Finset τ) (assign : τ → ι)
    (sub : ∀ a ∈ A, assign a ∈ b.reserved)
    (distinct : Set.InjOn assign A) (R : τ → ℝ)
    (big : ∀ a ∈ A, 8 ≤ R a)
    (failed : ∀ a ∈ A, ∃ x : ℝ, 1-2/R a ≤ x ∧ x < 1 ∧ Wall.ψ x ≤ b.wall (assign a)) :
    ∑ a ∈ A, penalty*(R a)^8 ≤ ∑ i ∈ b.reserved, b.wall i := by
  apply le_trans (b:=∑ a ∈ A, b.wall (assign a))
  · apply sum_le_sum
    intro a h
    obtain ⟨x,b,u,m⟩ := failed a h
    exact (wall_cost (big _ h) b u).trans m
  rw [←sum_image distinct]
  exact sum_le_sum_of_subset_of_nonneg (image_subset_iff.mpr sub)
    (fun i h _ => nn i h)

end SunHu.Defect
