import Orient.Thin.MarkedIntegral

/-! The first periodic operation, with constants uniform in the sector,
the labels, the period and the chemical potential. -/
noncomputable section
open MeasureTheory Set Filter Topology LJ LJ.Local LJ.Exp
open scoped Classical ENNReal
namespace Orient.Thin
variable {p : Period} {η β μ M C D K : ℝ} {w : Window} {k : ℕ}
  {x : Fin k → Plane} {i : Fin k} {u : Plane}

lemma deriv_move (x : Fin k → Plane) (i : Fin k) (u : Plane) (t : ℝ) :
    HasDerivAt (move x i u) (Function.update (0 : Fin k → Plane) i u) t := by
  rw [hasDerivAt_pi]
  intro j
  by_cases e : j = i
  · subst j
    simp only [move,Function.update_self]
    simpa using ((hasDerivAt_id' t).smul_const u).const_add (x i)
  simp only [move,Function.update_of_ne e,Pi.zero_apply]
  exact hasDerivAt_const _ _

lemma deriv_part (h : Regime w p β μ η M) (hx : x ∈ sectorSet η p k)
    (i : Fin k) (u : Plane) :
    HasDerivAt (fun t => (part w β μ η p (labelled p (move x i u t) Finset.univ)).toReal)
      (∫ T, variation w β η p x i u T ∂p.raw w.m w.n β μ) 0 := by
  have hb : 0 < β := by linarith [h.hb]
  have hp : 4*η < p.L := by linarith [h.hp,h.hs]
  let c := move x i u
  let v := Function.update (0 : Fin k → Plane) i u
  let F := fun t T => kernel w β η p Finset.univ (c t) T
  let G := fun t T => deriv (fun t => F t T) t
  let Q := p.raw w.m w.n β μ
  have hm (t) : Measurable (F t) := kernel_meas w h.hp hb η _ _
  have hg : Measurable (G 0) := variation_meas h hx i u
  have hi : Integrable (F 0) Q :=
    kernel_integrable w h.hp hb h.hη hp μ _ (by unfold c; rwa [move_zero])
  let s := c ⁻¹' sectorSet η p k
  have hs : s ∈ 𝓝 (0 : ℝ) :=
    (move_diff x i u).continuousAt ((sector_open η p k).mem_nhds (by rwa [move_zero]))
  have hd (T) (t) (ht : t ∈ s) : HasDerivAt (fun t => F t T)
      ((fderiv ℝ (fun z => kernel w β η p Finset.univ z T) (c t)) v) t :=
    (((kernel_smooth w h.hp hb h.hη hp Finset.univ T).contDiffAt
      ((sector_open η p k).mem_nhds ht)).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt
        t (deriv_move x i u t)
  obtain ⟨a,ha⟩ := kernel_bound w h.hp hb h.hη hp (Finset.univ : Finset (Fin k)) 1
  have hB := (raw_moment w h.hp hb μ a).mul_const ‖v‖
  have hbound (T) (t) (ht : t ∈ s) : ‖G t T‖ ≤ Real.exp (a * size p T) * ‖v‖ := by
    rw [show G t T = _ from (hd T t ht).deriv]
    have h1 := ha T (c t) ht
    rw [norm_iteratedFDeriv_one] at h1
    exact (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_right h1 (norm_nonneg _))
  have h1 := hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := F) (F' := G) hs
    (Eventually.of_forall fun t => (hm t).aestronglyMeasurable) hi hg.aestronglyMeasurable
    (Eventually.of_forall hbound) hB (Eventually.of_forall fun T t ht =>
      (hd T t ht).differentiableAt.hasDerivAt)
  refine h1.2.congr_of_eventuallyEq ?_
  filter_upwards [hs] with t ht
  exact part_toReal w h.hp hb h.hη μ Finset.univ ht

lemma variation_bound (hr : Reserve w η K) (hc : GradCosts w η C D)
    (h : Regime w p β μ η M) (hx : x ∈ sectorSet η p k) (i : Fin k) (hu : ‖u‖ ≤ 1) :
    |∫ T, variation w β η p x i u T ∂p.raw w.m w.n β μ| ≤
      gradConst w (feeConst C D K) * Real.exp (-β) *
        (part w β μ η p (conf (labels p x))).toReal := by
  let H := feeConst C D K
  let X := labels p x
  have hX := labels_dom p x
  have hh : hard η p X ≠ 0 := hard_labels h.hη hx _
  have hH : 0 ≤ H := by
    have := hc.1; have := hc.2.1
    unfold H feeConst; positivity
  have hg : 0 ≤ gradConst w H := mul_nonneg
    (mul_nonneg hH (integral_nonneg fun _ => (kd_pos _ _).le)) (Real.exp_pos _).le
  let G := variation w β η p x i u
  have mg : Measurable G := variation_meas h hx i u
  have hw := (p.measurable_weight (by linarith [w.hn] : 2 < w.n) w.hm β μ).ennreal_ofReal
  let Q := p.raw w.m w.n β μ
  have h1 : (∫⁻ T, ENNReal.ofReal ‖G T‖ ∂Q) ≤
      ENNReal.ofReal (gradConst w H * Real.exp (-β)) * part w β μ η p (conf X) := by
    unfold Q
    rw [Period.raw,lintegral_withDensity_eq_lintegral_mul _ hw mg.norm.ennreal_ofReal]
    refine (mecke_le (hw.mul mg.norm.ennreal_ofReal)
      (markBound_meas w β μ η H p X (x i)) X ?_).trans (markBound_int h hX hh hH _)
    intro Y hY
    simp only [Pi.mul_apply,Real.norm_eq_abs]
    exact variation_marked hr hc h hx i hu hY
  rw [← Real.norm_eq_abs]
  refine (norm_integral_le_integral_norm G).trans ?_
  rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun _ => norm_nonneg _)
    mg.norm.aestronglyMeasurable]
  have h2 := ENNReal.toReal_mono
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (h.part_finite hX hh)) h1
  rw [ENNReal.toReal_mul,ENNReal.toReal_ofReal (mul_nonneg hg (Real.exp_pos _).le)] at h2
  exact h2

theorem coordinate_bound (hr : Reserve w η K) (hc : GradCosts w η C D)
    (h : Regime w p β μ η M) (hx : x ∈ sectorSet η p k)
    (V : Config → ℝ) (σ : Fin k → Bits) (i : Fin k) (j : Fin 2) :
    |mixed [(i,some j)] (sector (some p) (correction w β μ η V) σ) x Finset.univ| ≤
      gradConst w (feeConst C D K) * Real.exp (-β) := by
  let u := EuclideanSpace.single j (1 : ℝ)
  have hu : ‖u‖ ≤ 1 := by simp [u]
  have hX := labels_dom p x
  have hh : hard η p (labels p x) ≠ 0 := hard_labels h.hη hx _
  have hz : 0 < (part w β μ η p (conf (labels p x))).toReal :=
    ENNReal.toReal_pos (one_pos.trans_le (part_ge_one _ _ _ _ _ _)).ne' (h.part_finite hX hh)
  let F := fun t => (part w β μ η p (labelled p (move x i u t) Finset.univ)).toReal
  have h0 : 0 < F 0 := by unfold F; rw [move_zero]; exact hz
  have h1 := ((deriv_part h hx i u).log h0.ne').deriv
  simp only [mixed,sector,correction,sector_points]
  change |deriv (fun t => Real.log (F t)) 0| ≤ _
  unfold F at *
  rw [h1,abs_div,abs_of_pos h0,div_le_iff₀ h0,move_zero]
  exact variation_bound hr hc h hx i hu

theorem periodic_first (w : Window) : ∃ η₀ : ℝ, 0 < η₀ ∧ ∀ η, 0 < η → η ≤ η₀ →
    ∃ B : ℝ, 0 < B ∧ ∀ β, 4 ≤ β → ∀ μ ∈ Icc w.lo w.hi, ∀ V,
      opBound η 5 (correction w β μ η V) 1 (B * Real.exp (-β)) false := by
  obtain ⟨t,M,ht,hr⟩ := regime_exists w
  refine ⟨min t (1/4),by positivity,fun η hη hη' => ?_⟩
  obtain ⟨C,D,hc⟩ := gradCosts w hη (le_min_iff.mp hη').2
  obtain ⟨K,_,hs⟩ := reserve_exists w hη
  let G := gradConst w (feeConst C D K)
  refine ⟨max 4 G,by positivity,fun β hb μ hμ V q hq k x σ o ho => ?_⟩
  cases q with
  | none => contradiction
  | some p =>
    change 5 ≤ p.L at hq
    have h := hr hη (le_min_iff.mp hη').1 (by linarith : 1 ≤ β) hμ.2 (by linarith : 4 < p.L)
    have htree : tree (some p) x o = 1 := by
      simp [tree,Fin.forall_fin_one,Finset.filter_singleton]
    rw [htree,mul_one,List.ofFn_succ,List.ofFn_zero]
    rcases ho with ⟨hx,_⟩
    rcases e : o 0 with ⟨i,_|j⟩
    · exact (h.deletion_bound hb hx V σ Finset.univ i).trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le)
    · exact (coordinate_bound hs hc h hx V σ i j).trans
        (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_pos _).le)

end Orient.Thin
