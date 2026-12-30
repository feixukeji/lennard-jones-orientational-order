import SunHu.Borel

/-! Higher moments of local particle counts. A summable convolution
of translated unit counts preserves each available Lᵖ bound. -/
open LJ LJ.Local LJ.Low LJ.LowStatement MeasureTheory Filter Topology Real Finset
open scoped ENNReal Classical
noncomputable section
namespace SunHu.Moments
variable {P : Measure Config} {p : Powers} {β μ : ℝ} {q : ℝ≥0∞}

def a (p : Powers) (i : ℤ × ℤ) := (3:ℝ)^p.n * dcy p.n (intPt i)
def T (i : ℤ × ℤ) := Config.shift (-intPt i)
def total (p : Powers) (X : Config) :=
  ∑' i : ℤ × ℤ, ENNReal.ofReal (a p i) * ENNReal.ofReal (N (T i X))

theorem pos (p : Powers) (i) : 0 < a p i := mul_pos (by positivity) (dcy_pos _ _)
theorem summable (p : Powers) : Summable (a p) :=
  (GB.summable_dcy_int p.n_gt).mul_left _

theorem measurable_total (p : Powers) : Measurable (total p) :=
  Measurable.tsum fun _ => measurable_const.mul
    (meas_N.comp (Config.measurable_shift' _)).ennreal_ofReal

theorem finite (s : Stationary P) (ni : Integrable N P) (p : Powers) :
    ∀ᵐ X ∂P, total p X < ⊤ := by
  apply ae_lt_top (measurable_total p)
  unfold total
  rw [lintegral_tsum (f:=fun i X => ENNReal.ofReal (a p i) * ENNReal.ofReal (N (T i X))) (fun _ => (measurable_const.mul
    (meas_N.comp (Config.measurable_shift' _)).ennreal_ofReal).aemeasurable)]
  have k (i) : (∫⁻ X, ENNReal.ofReal (a p i) * ENNReal.ofReal (N (T i X)) ∂P) =
      ENNReal.ofReal (a p i) * ∫⁻ X, ENNReal.ofReal (N X) ∂P := by
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,T,lintegral_shift s meas_N.ennreal_ofReal]
  simp_rw [k]
  rw [ENNReal.tsum_mul_right]
  exact ENNReal.mul_ne_top (summable p).tsum_ofReal_ne_top ni.lintegral_lt_top.ne

theorem total_lp (s : Stationary P) (hq : 1 ≤ q) (h : MemLp N q P) (p : Powers) :
    MemLp (fun X => (total p X).toReal) q P := by
  let := s.prob
  let F := fun i => a p i • (N ∘ T i)
  have mp (i) : MeasurePreserving (T i) P P := ⟨Config.measurable_shift' _,s.shift _⟩
  have m (i) : AEStronglyMeasurable (F i) P :=
    ((h.comp_measurePreserving (mp i)).const_smul _).aestronglyMeasurable
  have bound (B : Finset (ℤ × ℤ)) :
      eLpNorm (∑ i ∈ B, F i) q P ≤ (∑' i, ENNReal.ofReal (a p i))*eLpNorm N q P := by
    apply (eLpNorm_sum_le (s:=B) (f:=F) (μ:=P) hq).trans
    have e (i) : eLpNorm (F i) q P = ENNReal.ofReal (a p i)*eLpNorm N q P := by
      rw [show F i = a p i • (N ∘ T i) from rfl,eLpNorm_const_smul,
        Real.enorm_of_nonneg (pos _ _).le,eLpNorm_comp_measurePreserving
          meas_N.aestronglyMeasurable (mp _)]
    simp_rw [e]
    rw [←sum_mul]
    exact mul_le_mul_left (ENNReal.sum_le_tsum _) _
  have sm := (measurable_total p).ennreal_toReal.aestronglyMeasurable (μ:=P)
  refine lt_of_le_of_lt (Lp.eLpNorm_le_of_ae_tendsto
    (u:=atTop) (f:=fun B => ∑ i ∈ B, F i) (Eventually.of_forall bound)
    (fun B => B.aestronglyMeasurable_sum fun i _ => m i) sm ?_)
    (ENNReal.mul_ne_top (summable p).tsum_ofReal_ne_top h.eLpNorm_lt_top.ne).lt_top
  filter_upwards [finite s (h.integrable hq) p] with X e
  have k := (ENNReal.tendsto_toReal e.ne).comp
    (ENNReal.summable (f:=fun i => ENNReal.ofReal (a p i)*ENNReal.ofReal (N (T i X)))).hasSum
  apply k.congr
  intro B
  dsimp only [Function.comp_apply]
  rw [ENNReal.toReal_sum (fun _ _ => ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    ENNReal.ofReal_ne_top),Finset.sum_apply]
  simp only [F,Pi.smul_apply,Function.comp_apply,smul_eq_mul,ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (pos _ _).le,ENNReal.toReal_ofReal (count_nonneg _)]

theorem grid_le (p : Powers) (X : Config) :
    (∫⁻ y, ENNReal.ofReal (dcy p.n y) ∂X.meas) ≤ total p X := by
  apply (lintegral_le_grid X.meas (s:=1) one_pos (c:=fun i => ENNReal.ofReal (a p i)) ?_).trans
  · apply ENNReal.tsum_le_tsum
    intro i
    rw [one_smul,Maximal.square_count]
    exact le_rfl
  intro i y hy
  rw [one_smul] at hy
  have t := mem_square_norm hy
  have h := norm_le_norm_sub_add (intPt i) y
  rw [norm_sub_rev] at h
  have k := rpow_le_rpow_of_nonpos (by positivity : 0 < 1+‖intPt i‖)
    (show 1+‖intPt i‖ ≤ 3*(1+‖y‖) by linarith [norm_nonneg y]) (neg_nonpos.mpr p.n_pos.le)
  rw [Real.mul_rpow (by norm_num) (by positivity),Real.rpow_neg (by norm_num : (0:ℝ) ≤ 3),
    inv_mul_le_iff₀ (by positivity)] at k
  exact ENNReal.ofReal_le_ofReal k

end SunHu.Moments

