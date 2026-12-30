import SunHu.StaticSupport

/-! Dilation in each particle sector. Lebesgue volume contributes
two powers of the dilation per mobile particle. -/
open LJ LJ.Low LJ.LowStatement Filter Topology Real MeasureTheory
open scoped ENNReal Classical
noncomputable section
namespace SunHu.Thermal
variable {p : Powers} {k : ℕ} {d L t T β : ℝ}

theorem scale_integral (hd : 0 < d) (L : ℝ)
    {f : (Fin k → Plane) → ℝ≥0∞} (m : Measurable f) :
    (∫⁻ x in confs (squareBox L) k, f (dilate d x)) =
      ENNReal.ofReal (exp (-2*k*log d))* ∫⁻ y in confs (squareBox (d*L)) k, f y := by
  have e : (dilate (k:=k) d) ⁻¹' confs (squareBox (d*L)) k = confs (squareBox L) k := by
    ext x
    refine ⟨fun a => ?_,dilate_inside hd⟩
    change ∀ i, dilate d x i ∈ squareBox (d*L) at a
    have w := dilate_inside (inv_pos.mpr hd) a
    rw [dilate_mul,inv_mul_cancel₀ hd.ne',inv_mul_cancel_left₀ hd.ne'] at w
    simpa [dilate,confs] using w
  have g : Measurable (dilate (k:=k) d) :=
    (show Continuous (fun x : Fin k → Plane => d • x) by fun_prop).measurable
  have z : (volume : Measure (Fin k → Plane)).map (dilate d) =
      ENNReal.ofReal (exp (-2*k*log d)) • volume := by
    have r := Measure.map_addHaar_smul (volume : Measure (Fin k → Plane)) hd.ne'
    have fr : Module.finrank ℝ Plane = 2 := by simp [Plane]
    rw [Module.finrank_pi_fintype] at r
    simp only [fr,Fintype.card_fin,Finset.sum_const,Finset.card_univ,smul_eq_mul,
      abs_of_pos (inv_pos.mpr (pow_pos hd _))] at r
    have h : exp (-2*k*log d) = (d^(k*2))⁻¹ := by
      rw [show -2*k*log d = -(((k*2:ℕ):ℝ)*log d) by push_cast; ring,
        exp_neg,exp_nat_mul,exp_log hd]
    rw [h]
    exact r
  rw [←lintegral_map m g,←e,← Measure.restrict_map g (s:=confs (squareBox (d*L)) k) (measurableSet_pi
    (isCompact_squareBox _).isClosed.measurableSet),z,Measure.restrict_smul,
    lintegral_smul_measure,smul_eq_mul]

theorem energy_meas (p : Powers) (k : ℕ) :
    Measurable (fun x : Fin k → Plane => Gen.energy p.m p.n x) := by
  simp_rw [←HF_energy p.n_gt p.hm]
  exact measurable_HF _ _

theorem scale_LZ (A : Pairs p) (b : 1 < T) (g : T ≤ t) (bp : 0 < β)
    (lp : 0 < L) (k : ℕ) :
    let d := stretch p t/stretch p T
    LZ (squareBox L) (N:=k) (Gen.energy p.m p.n) (k*p.lat T) (β*coeff p t T) ≤
      -2*k*log d + LZ (squareBox (d*L)) (N:=k) (Gen.energy p.m p.n) (k*p.lat t) β := by
  intro d
  have dp : 0 < d := div_pos (sp p (zero_lt_one.trans (b.trans_le g))) (sp p (zero_lt_one.trans b))
  have cp' := cp p (b.trans_le g) b
  have i := sq_ens p.n_gt p.hm lp k (k*p.lat T)
  have j := sq_ens p.n_gt p.hm (mul_pos dp lp) k (k*p.lat t)
  apply exp_le_exp.mp
  apply (ENNReal.ofReal_le_ofReal_iff (exp_pos _).le).mp
  rw [exp_add,ENNReal.ofReal_mul (exp_pos _).le,← i.lintegral_eq (mul_pos bp cp').le,
    ← j.lintegral_eq bp.le,mul_left_comm (ENNReal.ofReal _)]
  apply mul_le_mul_right
  let f := fun y : Fin k → Plane =>
    ENNReal.ofReal (exp (-β*(Gen.energy p.m p.n y-k*p.lat t)))
  have m : Measurable f := (measurable_const.mul
    ((energy_meas p k).sub_const _)).exp.ennreal_ofReal
  rw [←scale_integral dp L m]
  apply lintegral_mono_ae
  filter_upwards [ae_restrict_of_ae (Local.ae_injective k)] with x inj
  apply ENNReal.ofReal_le_ofReal
  apply exp_le_exp.mpr
  have e := lower_comparison A b g inj
  unfold d
  linarith [mul_le_mul_of_nonneg_left e bp.le]

end SunHu.Thermal
