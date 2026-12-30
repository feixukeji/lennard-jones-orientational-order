import SunHu.Stars

/-! Sections 9.2–9.4. The actual configuration sigma fields and unit square observables. -/
open LJ LJ.Local LJ.LowStatement MeasureTheory Set Topology Filter
open scoped ENNReal ComplexConjugate
noncomputable section
namespace SunHu

def Agrees (R : ℝ) (S T : Config) := ∀ x : Plane, ‖x‖ ≤ R → (x ∈ S.1 ↔ x ∈ T.1)

structure LocalTest (f : Config → ℂ) : Prop where
  measurable : Measurable f
  localizes : ∃ r : ℝ, ∀ S T, Agrees r S T → f S = f T

theorem Agrees.shift {r u : ℝ} {S T : Config} (eq : Agrees r S T)
    {y : Plane} (bound : u+‖y‖ ≤ r) :
    Agrees u (S.shift (-y)) (T.shift (-y)) := by
  intro x hx
  have h : ‖x+y‖ ≤ r := (norm_add_le _ _).trans (by linarith)
  have m (X : Config) : x ∈ (X.shift (-y)).1 ↔ x+y ∈ X.1 := by
    simpa using X.mem_shift (z:=-y) (x:=x+y)
  exact (m S).trans ((eq _ h).trans (m T).symm)

theorem Agrees.points {r : ℝ} {S T : Config} (eq : Agrees r S T)
    (W : Window) (h : W.bound ≤ r) : W.points S = W.points T := by
  ext x
  rw [Window.mem_points, Window.mem_points]
  by_cases hc : x ∈ W.carrier
  · rw [eq x ((mem_closedBall_zero_iff.mp (W.bounded hc)).trans h)]
  · simp [hc]

theorem local_h (l q : ℝ) : LocalTest (h l q) := by
  refine ⟨meas_h l q,1.3*|l|+2,?_⟩
  intro S T eq
  have a := eq.points (tile 1) (by change 2*1 ≤ _; linarith [abs_nonneg l])
  unfold h
  rw [←a]
  apply Finset.sum_congr rfl
  intro x hx
  have d : ‖x‖ ≤ 2 := by
    simpa [tile] using mem_closedBall_zero_iff.mp
      ((tile 1).bounded ((Window.mem_points _ _ _).mp hx).2)
  unfold b
  rw [(eq.shift (y:=x) (u:=1.3*l) (by linarith [le_abs_self l])).points (ringWindow l) le_rfl]

theorem local_countC : LocalTest countC := by
  refine ⟨meas_countC,2,?_⟩
  intro S T eq
  unfold countC N
  rw [eq.points (tile 1) (by simp [tile])]

abbrev exterior (n : ℕ) : MeasurableSpace Config :=
  MeasurableSpace.comap (fun S : Config => S.out (Metric.closedBall 0 n)) inferInstance

abbrev tail : MeasurableSpace Config := ⨅ n, exterior n

theorem exterior_le (n : ℕ) : exterior n ≤ (inferInstance : MeasurableSpace Config) := by
  exact measurable_iff_comap_le.mp (Config.measurable_out measurableSet_closedBall)

theorem tail_le : tail ≤ (inferInstance : MeasurableSpace Config) :=
  iInf_le_of_le 0 (exterior_le 0)

theorem erase_twice {A B : Set Plane} (h : A ⊆ B) (X : Config) :
    (X.out A).out B = X.out B := by
  apply Config.ext'
  ext y
  change (y ∈ X.1 ∧ y ∉ A) ∧ y ∉ B ↔ y ∈ X.1 ∧ y ∉ B
  exact ⟨fun e => ⟨e.1.1,e.2⟩,fun e => ⟨⟨e.1,mt (@h y) e.2⟩,e.2⟩⟩

theorem anti_exterior : Antitone exterior := by
  intro i j hij s hs
  obtain ⟨B,hB,rfl⟩ := MeasurableSpace.measurableSet_comap.mp hs
  refine MeasurableSpace.measurableSet_comap.mpr
    ⟨_, Config.measurable_out (measurableSet_closedBall (x:=(0:Plane)) (ε:=(j:ℝ))) hB, ?_⟩
  ext X
  simp only [mem_preimage]
  rw [erase_twice (Metric.closedBall_subset_closedBall (by exact_mod_cast hij))]

theorem is_tail {s : Set Config} (hs : MeasurableSet[tail] s) : Low.TailSet s := by
  intro z r _ X
  obtain ⟨n,hn⟩ := exists_nat_gt (‖z‖+2*r)
  have h : Local.square z r ⊆ Metric.closedBall (0:Plane) n := by
    intro y hy
    have b := mem_closedBall_iff_norm.mp (square_subset_ball z r hy)
    rw [mem_closedBall_zero_iff]
    linarith [norm_le_norm_sub_add y z]
  obtain ⟨B,_,rfl⟩ := MeasurableSpace.measurableSet_comap.mp
    (MeasurableSpace.measurableSet_iInf.mp hs n)
  simp only [mem_preimage,erase_twice h]

theorem LocalTest.far {f : Config → ℂ} (hf : LocalTest f) (n : ℕ) :
    ∀ᶠ y in Bornology.cobounded Plane, Measurable[exterior n] (obs f y) := by
  obtain ⟨r,hr⟩ := hf.localizes
  filter_upwards [tendsto_norm_cobounded_atTop.eventually (eventually_gt_atTop (r+n))] with y hy
  let out := fun S : Config => S.out (Metric.closedBall 0 n)
  have h : obs f y = obs f y ∘ out := by
    funext S
    apply hr
    intro x hx
    have e : ‖x+y‖ > (n:ℝ) := by
      have a := norm_sub_le (x+y) x
      rw [add_sub_cancel_left] at a
      linarith
    have m (X : Config) : x ∈ (X.shift (-y)).1 ↔ x+y ∈ X.1 := by
      simpa using X.mem_shift (z:=-y) (x:=x+y)
    rw [m,m]
    change x+y ∈ S.1 ↔ x+y ∈ S.1 ∧ x+y ∉ Metric.closedBall 0 n
    simp [not_le.mpr e]
  rw [h]
  exact (hf.measurable.comp (Config.measurable_shift' _)).comp (measurable_iff_comap_le.mpr le_rfl)

theorem count_L2 {p : Powers} {β μ : ℝ} {P : Measure Config} (g : GibbsState p.m p.n β μ P)
    (s : Stationary P) (hb : 0 < β) : MemLp N 2 P := by
  rw [memLp_two_iff_integrable_sq meas_N.aestronglyMeasurable]
  refine ⟨(meas_N.pow_const 2).aestronglyMeasurable,?_⟩
  rw [hasFiniteIntegral_iff_norm]
  have a := Low.second_Nr p.n_gt p.hm g s hb 0
  simp only [Low.Nr,Low.region_zero] at a
  apply lt_of_le_of_lt _ (lt_top_iff_ne_top.mpr a)
  apply lintegral_mono
  intro S
  dsimp only
  rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _),ENNReal.ofReal_pow (count_nonneg _), N_eq,
    ENNReal.ofReal_toReal (S.meas_lt_top_of_bdd (square_subset_ball_zero 1)).ne]

end SunHu
