import Orient.Thin.Moment

/-! The tangent inequality at the logarithm of the moment bound gives a
linear area factor for the expected loss, also on very large tori. -/
noncomputable section
open MeasureTheory Set Filter LJ LJ.Local LJ.Exp
open scoped Classical ENNReal
namespace Orient.Thin

variable {p : Period} {β μ η : ℝ}

lemma size_eq (p : Period) (S : Config) : (size p S : ℝ≥0∞) = S.meas p.domain := by
  rw [Config.meas_apply _ p.measurable_domain,inter_comm]
  exact (Measure.count_apply_finite _ (p.central_finite S)).symm

def deleted (p : Period) (z : Config × Config) :=
  z.1.meas p.domain - z.2.meas p.domain

lemma deleted_meas (p : Period) : Measurable (deleted p) := by
  have h := (Measure.measurable_coe p.measurable_domain).comp Config.measurable_meas
  exact (h.comp measurable_fst).sub (h.comp measurable_snd)

lemma deleted_le (p : Period) (z : Config × Config) :
    deleted p (output z) ≤ size p z.2 := by
  have h : (merge z).meas ≤ z.2.meas + z.1.meas := Measure.restrict_union_le _ _
  rw [deleted,size_eq,tsub_le_iff_right]
  exact (h p.domain).trans (Measure.add_apply _ _ _).le

lemma tangent (p : Period) {D : ℝ} (hD : 0 ≤ D) (z : Config × Config) :
    deleted p (output z) + 1 ≤ ENNReal.ofReal D + ENNReal.ofReal (Real.exp (-D)) * tilt 1 p z.2 := by
  refine (add_le_add_left (deleted_le p z) _).trans ?_
  rw [tilt,← ENNReal.ofReal_mul (Real.exp_pos _).le,← Real.exp_add,
    ← ENNReal.ofReal_add hD (Real.exp_pos _).le,← ENNReal.ofReal_natCast,
    ← ENNReal.ofReal_one,← ENNReal.ofReal_add (by positivity) zero_le_one]
  exact ENNReal.ofReal_le_ofReal (by linarith [Real.add_one_le_exp (-D + (size p z.2 : ℝ)*1)])

theorem mean_deleted (w : Window) (hr : Repels w η) (hp : 4 < p.L)
    (hb : 1 ≤ β) (hμ : μ ≤ w.hi) (hη : 0 < η) (hη' : η ≤ 1) :
    (∫⁻ z, z.1.meas p.domain - z.2.meas p.domain ∂joint w β μ η p) ≤
      ENNReal.ofReal (p.area * Real.exp (-β)) * joint w β μ η p univ := by
  let J := joint w β μ η p
  let D := p.area * Real.exp (-β)
  let ν := (mQ p.domain).prod (mQ p.domain)
  let M := mass w β μ η p
  have mM : Measurable M := mass_meas _ _ _ _ _
  have hD : 0 ≤ D := by unfold D Period.area; positivity
  have hJ : J univ ≠ ⊤ := by
    unfold J
    rw [joint_total]
    exact p.raw_finite hp (by linarith [w.hn]) w.hm (by linarith) μ
  have hM : ∫⁻ z, M z ∂ν = J univ := by
    unfold J joint
    rw [Measure.map_apply output_meas MeasurableSet.univ,preimage_univ,withDensity_apply _
      MeasurableSet.univ, Measure.restrict_univ]
  have hT : ENNReal.ofReal (Real.exp (-D)) * (∫⁻ z, M z * tilt 1 p z.2 ∂ν) ≤ J univ := by
    refine (mul_le_mul_right (tilted_bound w hr hp hb hμ hη hη') _).trans ?_
    change _ * (ENNReal.ofReal (Real.exp D) * J univ) ≤ _
    rw [← mul_assoc,← ENNReal.ofReal_mul (Real.exp_pos _).le,← Real.exp_add,neg_add_cancel,
      Real.exp_zero,ENNReal.ofReal_one,one_mul]
  apply (ENNReal.add_le_add_iff_right hJ).mp
  change (∫⁻ z, deleted p z ∂J) + J univ ≤ _
  calc
    _ = ∫⁻ z, deleted p z + 1 ∂J := by rw [lintegral_add_left (deleted_meas p),lintegral_one]
    _ = ∫⁻ z, M z * (deleted p (output z) + 1) ∂ν :=
      joint_integral _ _ _ _ _ ((deleted_meas p).add_const 1)
    _ ≤ ∫⁻ z, ENNReal.ofReal D * M z + ENNReal.ofReal (Real.exp (-D)) *
          (M z * tilt 1 p z.2) ∂ν := by
      refine lintegral_mono fun z => (mul_le_mul_right (tangent p hD z) _).trans ?_
      exact le_of_eq (by ring)
    _ ≤ _ := by
      rw [lintegral_add_left (mM.const_mul _),lintegral_const_mul _ mM,hM,
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      exact add_le_add_right hT _

end Orient.Thin
