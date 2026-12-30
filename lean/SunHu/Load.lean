import SunHu.Repulsive

/-! Finite weighted pair intensity on the unit square. The source
is the conditional DLR energy including its singular part. -/
open LJ LJ.Local LJ.Low LJ.LowStatement MeasureTheory Real Filter Finset
open scoped ENNReal Classical
noncomputable section
namespace SunHu.Cutoff
variable {p : Powers} {β μ : ℝ} {P : Measure Config}
variable {k : Plane → ℝ}

def pairMark (k : Plane → ℝ) (X : Config) (x : Plane) : ℝ≥0∞ :=
  ∫⁻ y, ENNReal.ofReal (k (x-y)) ∂X.meas

theorem pairMark_meas (m : Measurable k) : Measurable (Function.uncurry (pairMark k)) :=
  Config.measurable_lintegral measurable_fst
    (f:=fun u : Config × Plane => fun y => ENNReal.ofReal (k (u.2-y)))
    (m.comp ((measurable_snd.comp measurable_fst).sub measurable_snd)).ennreal_ofReal

theorem pairMark_shift (k : Plane → ℝ) (X : Config) (z x : Plane) :
    pairMark k (X.shift z) (x+z) = pairMark k X x := by
  rw [pairMark,X.meas_shift,pairMark]
  simp only [add_sub_add_right_eq_sub]

theorem avg_load (g : GibbsState p.m p.n β μ P) (st : Stationary P) (hb : 0 < β)
    (nn : ∀ x, 0 ≤ k x)
    (sm : ∀ X, Decays p X → ∀ x, Summable fun y : X.1 => k (x-y.val)) :
    (∫⁻ X, ∫⁻ x in Local.square 0 1, pairMark k X x ∂X.meas ∂P) =
      ∫⁻ X, ENNReal.ofReal (loads (tile 1) k X) ∂P := by
  apply lintegral_congr_ae
  filter_upwards [root_decay g st hb] with X h
  change (∫⁻ x in (tile 1).carrier, pairMark k X x ∂X.meas) = _
  rw [Config.meas, Measure.restrict_restrict (tile 1).borel,Set.inter_comm,
    ←Window.coe_points, lintegral_finset,loads, ENNReal.ofReal_sum_of_nonneg
      (fun _ _ => tsum_nonneg fun _ => nn _)]
  apply sum_congr rfl
  intro x _
  rw [pairMark,Config.lintegral_meas,ENNReal.ofReal_tsum_of_nonneg (fun _ => nn _) (sm _ h x)]
  simp

theorem loads_nn (W : Window) (nn : ∀ x, 0 ≤ k x) (X : Config) :
    0 ≤ loads W k X := sum_nonneg fun _ _ => tsum_nonneg fun _ => nn _

theorem dec_int (g : GibbsState p.m p.n β μ P) (st : Stationary P) (hb : 0 < β) :
    Integrable (loads (tile 1) (dcy p.n)) P := by
  have m := loads_meas (tile 1) (GB.measurable_dcy p.n)
  have b := (avg_load g st hb (k:=dcy p.n) (fun _ => (dcy_pos _ _).le)
    (fun _ h => Decays.dsum h)).symm
  have a : (∫⁻ X, ENNReal.ofReal (loads (tile 1) (dcy p.n) X) ∂P) ≠ ⊤ :=
    b ▸ GB.pairs_ne_top p.n_gt p.hm g st hb p.n_gt
  refine ⟨m.aestronglyMeasurable,?_⟩
  rw [hasFiniteIntegral_iff_enorm]
  simp only [Real.enorm_of_nonneg (loads_nn _ (fun x => (dcy_pos _ x).le) _)]
  exact a.lt_top

theorem close_int (g : GibbsState p.m p.n β μ P) (st : Stationary P) (hb : 0 < β) :
    Integrable (loads (tile 1) (weight p)) P := by
  let := g.prob
  obtain ⟨C,D,hC,hD,e⟩ := weight_bound p
  have j := ((count_L2 (p:=p) g st hb).integrable (by norm_num)).const_mul μ
  have i := ((cost_int g).div_const β).add j
  have h := (i.const_mul (2*C)).add ((dec_int g st hb).const_mul (2*D))
  have m : Measurable (weight p) := by unfold weight; fun_prop
  apply h.mono' (loads_meas _ m).aestronglyMeasurable
  filter_upwards [root_decay g st hb] with X dec
  rw [Real.norm_eq_abs,abs_of_nonneg (loads_nn _ (fun x => by unfold weight; positivity) X)]
  apply (loads_bound (tile 1) dec hD e).trans
  apply add_le_add_left
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [Pi.add_apply,←sub_le_iff_le_add,le_div_iff₀ hb,mul_comm]
  exact le_max_left _ _

theorem close_finite (g : GibbsState p.m p.n β μ P) (st : Stationary P) (hb : 0 < β) :
    (∫⁻ X, ∫⁻ x in Local.square 0 1, pairMark (weight p) X x ∂X.meas ∂P) ≠ ⊤ := by
  rw [avg_load g st hb (fun x => by unfold weight; positivity) (fun _ h => Decays.wsum h)]
  exact (close_int g st hb).lintegral_lt_top.ne

end SunHu.Cutoff

