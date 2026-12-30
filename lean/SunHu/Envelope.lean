import SunHu.Compactness
import SunHu.Borel

/-! A common finite measure dominating the local laws up to an
arbitrarily small probability. The external field cutoff is uniform
in the observation event, the truncation and the period. -/
open LJ LJ.Local LJ.Low LJ.LowStatement SunHu.Cutoff MeasureTheory Filter Topology Set Real
open scoped ENNReal Classical
noncomputable section
namespace SunHu.Spec

variable {p : Powers} {X : Config} {D : Set Plane} {β μ : ℝ}

theorem reference_finite (p : Powers) (d : volume D ≠ ⊤) :
    IsFiniteMeasure (law p 0 0 D blank) := by
  refine ⟨?_⟩
  rw [total,partOut,poissonInt]
  apply lt_top_iff_ne_top.mpr
  apply ENNReal.mul_ne_top ENNReal.ofReal_ne_top
  have a := series_bound (K:=1) d ENNReal.one_ne_top
  simpa only [LowStatement.boltz,neg_zero,zero_mul,exp_zero,ENNReal.ofReal_one,
    setLIntegral_one,volume_pi_pi,Finset.prod_const,Finset.card_univ,Fintype.card_fin,
    one_mul] using a

theorem local_weight {K : ℝ≥0∞} {A : Set Config} {n : ℕ}
    (m : MeasurableSet D) (a : MeasurableSet A) (inc : Metric.closedBall 0 n ⊆ D)
    (h : ∀ k : ℕ, ∀ x : Fin k → Plane, Function.Injective x → (∀ i, x i ∈ D) →
      LowStatement.boltz p.m p.n β μ (X.out D) x ≤ K) :
    law p β μ D (X.out D) ((fun S => trim S n) ⁻¹' A) ≤
      K * law p 0 0 D blank ((fun S => trim S n) ⁻¹' A) := by
  let B := (fun S => trim S n) ⁻¹' A
  have b := trim_meas n a
  change law _ _ _ _ _ B ≤ K * law _ _ _ _ _ B
  rw [←lintegral_indicator_one (μ:=law p β μ D (X.out D)) b,
    ←lintegral_indicator_one (μ:=law p 0 0 D blank) b,
    expectation _ _ _ _ _ (measurable_one.indicator b),
    expectation _ _ _ _ _ (measurable_one.indicator b),
    poissonInt,poissonInt,mul_left_comm K]
  apply mul_le_mul_right
  rw [←ENNReal.tsum_mul_left]
  refine ENNReal.tsum_le_tsum fun k => ?_
  rw [mul_left_comm K]
  apply mul_le_mul_right
  have g : Measurable (fun x : Fin k → Plane =>
      LowStatement.boltz p.m p.n 0 0 blank x * B.indicator 1 (blank.add x)) :=
    (boltz_section _ _ _ _ _).mul
      ((measurable_one.indicator b).comp (add_section _ _))
  rw [←lintegral_const_mul K g]
  apply lintegral_mono_ae
  rw [ae_restrict_iff' (MeasurableSet.univ_pi (fun _ => m))]
  filter_upwards [Local.ae_injective k] with x inj u
  have eq : trim ((X.out D).add x) n = trim (blank.add x) n := by
    apply Config.ext'
    ext y
    rw [trim,trim,Config.inn_carrier,Config.inn_carrier]
    simp only [Config.add,Config.out,blank,mem_inter_iff,mem_union,Set.mem_sdiff,
      mem_empty_iff_false,or_false]
    exact ⟨fun e => ⟨e.1.resolve_right (fun l => l.2 (inc e.2)),e.2⟩,
      fun e => ⟨Or.inl e.1,e.2⟩⟩
  have p₀ : LowStatement.boltz p.m p.n 0 0 blank x = 1 := by simp [LowStatement.boltz]
  have f : B.indicator (1:Config → ℝ≥0∞) ((X.out D).add x) =
      B.indicator (1:Config → ℝ≥0∞) (blank.add x) := by
    simp only [B,indicator,mem_preimage,eq,Pi.one_apply]
  rw [f,p₀,one_mul]
  exact mul_le_mul_left (h k x inj (fun i => u i (mem_univ _))) _




theorem kernel_bound (p : Powers) {z : Plane} {L : ℝ} (hl : 0 < L) (hb : 0 < β)
    (μ M : ℝ) {n : ℕ} (inc : Metric.closedBall (0:Plane) n ⊆ Local.square z L) :
    ∃ ν : Measure Config, IsFiniteMeasure ν ∧ ∀ A, MeasurableSet A →
      ∀ X : Config, Decays p X → tailSum p X ≤ M → ∀ H,
        truncated p β μ (Local.square z L) ((fun S => trim S n) ⁻¹' A) H X ≤ ν.real A := by
  obtain ⟨K,kt,u⟩ := dominates_uniform p M (z:=z) hl hb μ
  let B := Local.square z L
  let c := (vac B)⁻¹ * K
  let ν := c • (law p 0 0 B blank).map (fun X => trim X n)
  have v : vac B ≠ 0 := (ENNReal.ofReal_pos.mpr (exp_pos _)).ne'
  have t : c ≠ ⊤ := ENNReal.mul_ne_top (ENNReal.inv_ne_top.mpr v) kt
  let := reference_finite (D:=B) p (by unfold B; rw [volume_square z hl.le]; finiteness)
  have a : IsFiniteMeasure ν := by
    constructor
    unfold ν
    rw [Measure.smul_apply,smul_eq_mul]
    exact (ENNReal.mul_ne_top t (measure_ne_top _ _)).lt_top
  refine ⟨ν,a,?_⟩
  intro A m X d e H
  apply ENNReal.toReal_mono (measure_ne_top ν _)
  change kernel p β μ B (trim X H) _ ≤ (c • (law p 0 0 B blank).map _) A
  rw [kernel,Measure.smul_apply,Measure.smul_apply,smul_eq_mul,smul_eq_mul,
    Measure.map_apply (trim_meas _) m]
  unfold c
  rw [mul_assoc]
  exact mul_le_mul' (ENNReal.inv_le_inv.mpr (GB.partOut_ge _ _ _ _ _ _))
    (local_weight (measurableSet_square z L) m inc (u X d e _
      (fun _ a => a.1.1)))

theorem dcy_integral {P : Measure Config} (s : Stationary P) (ni : Integrable N P)
    (q : ℝ) (hq : 2 < q) : Integrable ((fun X : Config => ∑' y : X.1, dcy q y.val)) P ∧
      ∫ X, ∑' y : X.1, dcy q y.val ∂P = (∫ X, N X ∂P)*(∫ x, dcy q x) := by
  have hd : density P ≠ ⊤ := by
    have f (X : Config) : X.meas (Local.square 0 1) = ENNReal.ofReal (N X) := by
      rw [N_eq,ENNReal.ofReal_toReal (GB.meas_square_ne_top _ _)]
    unfold density
    simp_rw [f]
    exact ni.lintegral_lt_top.ne
  have i : Integrable (dcy q) := integrable_one_add_norm (by simpa [Plane] using hq)
  have m := (GB.measurable_dcy q).ennreal_ofReal
  let F := fun X : Config => ∫⁻ x, ENNReal.ofReal (dcy q x) ∂X.meas
  have e : ∫⁻ X, F X ∂P = density P * ∫⁻ x, ENNReal.ofReal (dcy q x) :=
    intensity_lintegral s hd m
  have b : (∫⁻ X, F X ∂P) ≠ ⊤ := by rw [e]; exact ENNReal.mul_ne_top hd i.lintegral_lt_top.ne
  have fm : Measurable F := Config.measurable_lintegral measurable_id
    (f:=fun _ : Config => fun z => ENNReal.ofReal (dcy q z)) (m.comp measurable_snd)
  have eq : (fun X : Config => ∑' y : X.1, dcy q y.val) = fun X => (F X).toReal := by
    funext X
    unfold F
    rw [Config.lintegral_meas,ENNReal.tsum_toReal_eq (fun _ => ENNReal.ofReal_ne_top)]
    simp only [ENNReal.toReal_ofReal (dcy_pos _ _).le]
  have den : ∫ X, N X ∂P = (density P).toReal := by
    simp_rw [N_eq]
    exact integral_toReal (GB.measurable_cnt 0 1).aemeasurable
      (ae_of_all _ fun X => (GB.meas_square_ne_top _ _).lt_top)
  rw [eq]
  refine ⟨integrable_toReal_of_lintegral_ne_top fm.aemeasurable b,?_⟩
  rw [integral_toReal fm.aemeasurable (ae_lt_top fm b),e,ENNReal.toReal_mul,den,
    ←ofReal_integral_eq_lintegral_ofReal i (ae_of_all _ fun _ => (dcy_pos _ _).le),
    ENNReal.toReal_ofReal (integral_nonneg fun _ => (dcy_pos _ _).le)]

theorem weighted_integral {P : Measure Config} (s : Stationary P) (ni : Integrable N P)
    (p : Powers) : Integrable (tailSum p) P ∧
      ∫ X, tailSum p X ∂P = (∫ X, N X ∂P)*(∫ x, dcy p.n x) := by
  exact dcy_integral s ni p.n p.n_gt

end SunHu.Spec

