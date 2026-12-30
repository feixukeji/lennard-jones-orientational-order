import SunHu.Assembly

/-! §9.2. The Gibbs resampling law is a measurable map to measures.
This makes passage from local events to the full DLR equations explicit. -/
open LJ LJ.Local LJ.LowStatement MeasureTheory Filter Topology Set
open scoped ENNReal Classical
noncomputable section
namespace SunHu.Spec

def adjoin (X : Config) (x : Plane) : Config :=
  ⟨insert x X.1,fun r => ((X.2 r).insert x).subset (by
    rintro y ⟨e,h⟩
    exact e.imp id (fun a => ⟨a,h⟩))⟩

theorem adjoin_meas : Measurable (Function.uncurry adjoin) := by
  apply Config.measurable_of_meas
  intro B m
  have f : Measurable (fun a : Config × Plane => a.1.meas {a.2}) :=
    Config.measurable_meas_set measurable_fst
      (B:=fun a : Config × Plane => {a.2})
      (measurableSet_eq_fun measurable_snd (measurable_snd.comp measurable_fst))
  have g : Measurable (fun a : Config × Plane => a.1.meas B) :=
    Config.measurable_meas_set measurable_fst (measurable_snd m)
  suffices e : (fun a : Config × Plane => (Function.uncurry adjoin a).meas B) =
      fun a => if a.2 ∈ B ∧ a.1.meas {a.2} = 0 then 1+a.1.meas B else a.1.meas B by
    rw [e]
    exact Measurable.ite ((measurable_snd m).inter (measurableSet_eq_fun f measurable_const))
      (measurable_const.add g) g
  funext a
  obtain ⟨X,x⟩ := a
  dsimp only [Function.uncurry]
  have eq : X.meas {x} = 0 ↔ x ∉ X.1 := by
    rw [←not_ne_iff,Config.meas_ne_zero_iff]; simp
  simp only [eq,Config.meas_apply X m, Config.meas_apply (adjoin X x) m]
  change Measure.count (B ∩ insert x X.1) = _
  by_cases hx : x ∈ X.1
  · simp [hx,insert_eq_of_mem hx]
  by_cases h : x ∈ B
  · rw [inter_insert_of_mem h,←singleton_union]
    rw [measure_union (by simp [hx]) (m.inter X.measurableSet_carrier)]
    simp [hx,h]
  · simp [inter_insert_of_notMem h,h]

theorem add_meas (k : ℕ) : Measurable (fun t : Config × (Fin k → Plane) => t.1.add t.2) := by
  induction k with
  | zero =>
    have e (t : Config × (Fin 0 → Plane)) : t.1.add t.2 = t.1 := by
      apply Config.ext'
      simp [Config.add]
    simp_rw [e]
    exact measurable_fst
  | succ k ih =>
    have e (t : Config × (Fin (k+1) → Plane)) :
        t.1.add t.2 = adjoin (t.1.add (Fin.tail t.2)) (t.2 0) := by
      apply Config.ext'
      have a := Fin.range_cons (t.2 0) (Fin.tail t.2)
      rw [Fin.cons_self_tail] at a
      simp [Config.add,adjoin,a,insert_union]
    simp_rw [e]
    exact adjoin_meas.comp ((ih.comp (measurable_fst.prodMk
      (Measurable.of_eval fun i : Fin k => (measurable_pi_apply i.succ).comp measurable_snd))).prodMk
        ((measurable_pi_apply 0).comp measurable_snd))

variable (p : Powers) (β μ : ℝ)
theorem boltz_meas (k : ℕ) :
    Measurable (fun t : Config × (Fin k → Plane) => LowStatement.boltz p.m p.n β μ t.1 t.2) := by
  have v : Measurable p.potential := by unfold Powers.potential Gen.V; fun_prop
  have h (i : Fin k) : Measurable (fun t : Config × (Fin k → Plane) =>
      ∑' y : t.1.1, p.potential (dist (t.2 i) y.val)) :=
    Cutoff.meas_series measurable_fst
      (f:=fun t : Config × (Fin k → Plane) => fun y => p.potential (dist (t.2 i) y))
      (v.comp ((((measurable_pi_apply i).comp measurable_snd).comp measurable_fst).dist measurable_snd))
  have a : Measurable (fun t : Config × (Fin k → Plane) => outerV p.m p.n t.2 t.1) :=
    Finset.measurable_sum _ (fun i _ => h i)
  have e : Measurable (fun t : Config × (Fin k → Plane) => Gen.energy p.m p.n t.2) := by
    unfold Gen.energy Gen.V
    fun_prop
  exact (measurable_const.mul ((e.add a).sub_const _)).exp.ennreal_ofReal




variable (D : Set Plane)

def law (ξ : Config) :=
  ENNReal.ofReal (Real.exp (-(volume D).toReal)) •
    Measure.sum (fun k : ℕ => (k.factorial:ℝ≥0∞)⁻¹ •
      (((volume.restrict (univ.pi fun _ : Fin k => D)).withDensity
        (fun x => LowStatement.boltz p.m p.n β μ ξ x)).map (fun x => ξ.add x)))

private theorem push {α : Type*} [MeasurableSpace α] (μ : Measure α)
    {w : α → ℝ≥0∞} {f : Config → ℝ≥0∞} {T : α → Config}
    (hw : Measurable w) (h : Measurable f) (t : Measurable T) :
    ∫⁻ X, f X ∂(μ.withDensity w).map T = ∫⁻ x, w x*f (T x) ∂μ := by
  rw [lintegral_map h t]
  exact lintegral_withDensity_eq_lintegral_mul _ hw (show Measurable (fun x => f (T x)) from h.comp t)

private theorem series_push
    (w : ∀ k : ℕ, (Fin k → Plane) → ℝ≥0∞) (T : ∀ k : ℕ, (Fin k → Plane) → Config)
    (hw : ∀ k, Measurable (w k)) (ht : ∀ k, Measurable (T k))
    {f : Config → ℝ≥0∞} (m : Measurable f) :
    (∫⁻ X, f X ∂(ENNReal.ofReal (Real.exp (-(volume D).toReal)) •
      Measure.sum (fun k : ℕ => (k.factorial:ℝ≥0∞)⁻¹ •
        (((volume.restrict (univ.pi fun _ : Fin k => D)).withDensity (w k)).map (T k))))) =
      poissonInt D (fun k x => w k x * f (T k x)) := by
  rw [lintegral_smul_measure,lintegral_sum_measure,smul_eq_mul,poissonInt]
  congr 1
  apply tsum_congr
  intro k
  rw [lintegral_smul_measure,smul_eq_mul,push _ (hw k) m (ht k)]

theorem boltz_section (ξ : Config) (k : ℕ) :
    Measurable (fun x : Fin k → Plane => LowStatement.boltz p.m p.n β μ ξ x) := by
  have h := (boltz_meas p β μ k).comp (measurable_prodMk_left (x:=ξ))
  simpa only [Function.comp_def] using h

theorem add_section (ξ : Config) (k : ℕ) :
    Measurable (fun x : Fin k → Plane => ξ.add x) := by
  have h := (add_meas k).comp (measurable_prodMk_left (x:=ξ))
  simpa only [Function.comp_def] using h

theorem expectation (ξ : Config) {f : Config → ℝ≥0∞} (m : Measurable f) :
    (∫⁻ X, f X ∂law p β μ D ξ) =
      poissonInt D (fun _ x => LowStatement.boltz p.m p.n β μ ξ x * f (ξ.add x)) :=
  series_push D (fun _ x => LowStatement.boltz p.m p.n β μ ξ x) (fun _ x => ξ.add x)
    (boltz_section p β μ ξ) (add_section ξ) m

theorem total (ξ : Config) :
    law p β μ D ξ univ = partOut p.m p.n β μ D ξ := by
  have e := expectation p β μ D ξ (f:=fun _ => 1) measurable_const
  simpa only [lintegral_one,mul_one,partOut] using e

theorem law_meas : Measurable (law p β μ D) := by
  apply Measure.measurable_of_measurable_coe
  intro B hB
  let f := B.indicator (1 : Config → ℝ≥0∞)
  have mf : Measurable f := measurable_one.indicator hB
  have e (ξ : Config) : law p β μ D ξ B = poissonInt D
      (fun _ x => LowStatement.boltz p.m p.n β μ ξ x * f (ξ.add x)) := by
    rw [←expectation p β μ D ξ mf,lintegral_indicator_one hB]
  simp_rw [e,poissonInt]
  apply measurable_const.mul
  apply Measurable.tsum
  intro n
  exact measurable_const.mul
    (((boltz_meas p β μ n).mul (mf.comp (add_meas n))).lintegral_prod_right')

theorem Z_meas : Measurable (partOut p.m p.n β μ D) := by
  simp_rw [show partOut p.m p.n β μ D = fun ξ => law p β μ D ξ univ from
    funext fun ξ => (total p β μ D ξ).symm]
  exact (Measure.measurable_coe MeasurableSet.univ).comp (law_meas p β μ D)

def kernel (X : Config) : Measure Config :=
  (partOut p.m p.n β μ D (X.out D))⁻¹ • law p β μ D (X.out D)

theorem kernel_meas (hD : MeasurableSet D) : Measurable (kernel p β μ D) := by
  apply Measure.measurable_of_measurable_coe
  intro B m
  simp only [kernel,Measure.smul_apply,smul_eq_mul]
  exact ((Z_meas p β μ D).inv.mul
    ((Measure.measurable_coe m).comp (law_meas p β μ D))).comp (Config.measurable_out hD)

theorem mass_le (X : Config) : kernel p β μ D X univ ≤ 1 := by
  rw [kernel,Measure.smul_apply,smul_eq_mul,total]
  exact ENNReal.inv_mul_le_one _

theorem integrated (hD : MeasurableSet D) (P : Measure Config)
    {f : Config → ℝ≥0∞} (m : Measurable f) :
    (∫⁻ X, f X ∂P.bind (kernel p β μ D)) =
      ∫⁻ X, (partOut p.m p.n β μ D (X.out D))⁻¹ *
        poissonInt D (fun _ x => LowStatement.boltz p.m p.n β μ (X.out D) x *
          f ((X.out D).add x)) ∂P := by
  rw [Measure.lintegral_bind (kernel_meas p β μ D hD).aemeasurable m.aemeasurable]
  apply lintegral_congr
  intro X
  rw [kernel,lintegral_smul_measure,smul_eq_mul,expectation p β μ D _ m]

end SunHu.Spec

