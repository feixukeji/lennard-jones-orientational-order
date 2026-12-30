import Orient.Vib.Trace

/-! At large mass the leading log integral per site is independent of the
period. Rescale the field before using dominated convergence. -/
noncomputable section
open MeasureTheory Filter Topology LJ Real Finset
namespace Orient.Vib

variable {M : ℕ}

def normalizer := ∫ z : Plane, Real.exp (-‖z‖^2)

lemma normalizer_pos : 0 < normalizer := by
  have a : Integrable (fun z : Plane => Real.exp (-‖z‖^2)) := by
    simpa using gauss_plane (t := 1) one_pos
  exact integral_pos_of_integrable_nonneg_nonzero (by fun_prop) a
    (fun z => (Real.exp_pos _).le) (x := 0) (Real.exp_pos _).ne'

lemma gaussian_eq (M : ℕ) : (∫ u : Field M, Real.exp (-squares u)) = normalizer^(M^2) := by
  have w := integral_fintype_prod_eq_prod (μ := fun _ : Sites M => volume)
    (fun _ (x : Plane) => Real.exp (-‖x‖^2))
  simp only [prod_const,card_univ,Fintype.card_prod,Fintype.card_fin] at w
  simp only [squares,← sum_neg_distrib,Real.exp_sum,pow_two M]
  exact w

lemma squares_scale (u : Field M) {t : ℝ} (ht : 0 < t) :
    -t*squares ((√t)⁻¹ • u) = -squares u := by
  unfold squares
  rw [mul_sum,← sum_neg_distrib]
  apply sum_congr rfl
  intro i _
  rw [Pi.smul_apply,norm_smul,Real.norm_of_nonneg (by positivity),mul_pow,inv_pow,
    sq_sqrt ht.le]
  field_simp

lemma field_dim (M : ℕ) : Module.finrank ℝ (Field M) = M^2*2 := by
  simp [Field,Plane,Module.finrank_pi_fintype,pow_two]

namespace Weight
variable {w : Field M → ℝ} (h : Weight w)
include h

lemma rescaled : Tendsto (fun t : ℝ => (√t)^(M^2*2)*partition w t) atTop
    (𝓝 (normalizer^(M^2))) := by
  let f := fun (t : ℝ) (u : Field M) => weighted w t ((√t)⁻¹ • u)
  have eq (t : ℝ) (ht : 0 < t) (u : Field M) :
      f t u = w ((√t)⁻¹ • u)*Real.exp (-squares u) := by
    unfold f weighted
    rw [squares_scale u ht]
  have c : Integrable (fun u : Field M => Real.exp (-squares u)) := by
    simpa [squares] using gauss_field one_pos M
  have d : Tendsto (fun t => ∫ u, f t u) atTop (𝓝 (∫ u : Field M, Real.exp (-squares u))) := by
    apply tendsto_integral_filter_of_dominated_convergence _ _ _ c
    · refine .of_forall fun u => ?_
      have l : Tendsto (fun t : ℝ => (√t)⁻¹ • u) atTop (𝓝 0) := by
        simpa using (tendsto_inv_atTop_zero.comp Real.tendsto_sqrt_atTop).smul
          (tendsto_const_nhds (x := u))
      have a := (h.cont.tendsto.comp l).mul_const (Real.exp (-squares u))
      rw [h.zero,one_mul] at a
      exact a.congr' ((eventually_gt_atTop 0).mono fun t ht => (eq t ht u).symm)
    · refine .of_forall fun t => ?_
      have q : Measurable (fun u : Field M => (√t)⁻¹ • u) := by fun_prop
      exact ((h.measurable t).comp q).aestronglyMeasurable
    · filter_upwards [eventually_gt_atTop 0] with t ht
      refine .of_forall fun u => ?_
      simpa only [squares_scale _ ht] using h.upper t ((√t)⁻¹ • u)
  rw [gaussian_eq] at d
  refine d.congr' (.of_forall fun t => ?_)
  unfold f
  rw [Measure.integral_comp_inv_smul_of_nonneg volume (weighted w t) (sqrt_nonneg t),
    field_dim,smul_eq_mul]
  rfl

theorem large_mass (hm : 0 < M) :
    Tendsto (fun t => freeLog w t+Real.log t) atTop (𝓝 (Real.log normalizer)) := by
  have p : 0 < (M:ℝ) := by exact_mod_cast hm
  have d := (h.rescaled.log (pow_pos normalizer_pos _).ne').div_const ((M:ℝ)^2)
  rw [Real.log_pow,Nat.cast_pow,mul_div_cancel_left₀ _ (by positivity)] at d
  refine d.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with t ht
  rw [Real.log_mul (by positivity) (h.pos ht).ne',Real.log_pow,Real.log_sqrt ht.le,freeLog]
  push_cast
  field_simp
  ring

end Weight
end Orient.Vib
