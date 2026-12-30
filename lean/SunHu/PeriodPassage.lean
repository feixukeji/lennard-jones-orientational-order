import SunHu.PeriodIntegrate

/-! Conditional comparison and compactness for increasing periods. -/
open LJ LJ.Local LJ.Low LJ.LowStatement SunHu.Cutoff SunHu.Spec
open MeasureTheory Filter Real Topology Set
open scoped ENNReal Classical
noncomputable section
namespace SunHu.Period

variable {p : Powers} {β μ ε M : ℝ} {c : Cell} {Q : Measure Config}
    {D : Window} {A : Set Config} {H : ℕ}

theorem integrated_error (D : Window)
    {f : Config → ℝ≥0∞} (mf : Measurable f) (bf : ∀ X, f X ≤ 1)
    (ep : 0 < ε) (mp : 0 < M) (s : Stationary Q) (i : Integrable load Q)
    (ga : ∀ᵐ X ∂Q, Good X)
    (h : let z := Q A
         let y := ∫⁻ X, f X ∂Q
         let e := ∫⁻ X, ENNReal.ofReal (totalError ε M ((X.inn c.W.carrier).out D.carrier)) ∂Q
         z ≤ y + e ∧ y ≤ z + e) :
    |Q.real A - (∫ X, (f X).toReal ∂Q)| ≤ ε + (∫ X, load X ∂Q)/M := by
  let := s.prob
  let E := ∫⁻ X, ENNReal.ofReal (totalError ε M X) ∂Q
  have u : E = ENNReal.ofReal (ε + (∫ X, load X ∂Q)/M) := by
    have a : Integrable (totalError ε M) Q := (integrable_const ε).add (i.div_const M)
    unfold E
    rw [←ofReal_integral_eq_lintegral_ofReal a (ae_of_all _ fun X =>
      add_nonneg ep.le (div_nonneg (load_pos _) mp.le))]
    unfold totalError
    rw [integral_add (integrable_const _) (i.div_const M),integral_const,
      probReal_univ,one_smul,integral_div]
  have t : (∫⁻ X, ENNReal.ofReal (totalError ε M ((X.inn c.W.carrier).out D.carrier)) ∂Q) ≤ E := by
    apply lintegral_mono_ae
    filter_upwards [ga] with X g
    have v := (good_sub (Y:=(X.inn c.W.carrier).out D.carrier) g (fun _ a => a.1.1)).2
    exact ENNReal.ofReal_le_ofReal
      (add_le_add_right (div_le_div_of_nonneg_right v mp.le) _)
  have b : (∫⁻ X, f X ∂Q) ≠ ⊤ := by
    apply ne_top_of_le_ne_top _ (lintegral_mono (show f ≤ fun _ => 1 from bf))
    simp
  have en : E ≠ ⊤ := u ▸ ENNReal.ofReal_ne_top
  have l := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨b,en⟩)
    (h.1.trans (add_le_add_right t _))
  have r := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨measure_ne_top Q A,en⟩)
    (h.2.trans (add_le_add_right t _))
  rw [ENNReal.toReal_add b en] at l
  rw [ENNReal.toReal_add (measure_ne_top Q A) en] at r
  have e := congrArg ENNReal.toReal u
  rw [ENNReal.toReal_ofReal (add_nonneg ep.le (div_nonneg (integral_nonneg load_pos) mp.le))] at e
  rw [measureReal_def,integral_toReal mf.aemeasurable (ae_lt_top mf b),abs_sub_le_iff]
  exact ⟨by linarith,by linarith⟩

theorem trim_out {X : Config}
    (b : Metric.closedBall (0:Plane) H ⊆ c.W.carrier) :
    trim ((X.inn c.W.carrier).out D.carrier) H = (trim X H).out D.carrier := by
  rw [←commute]
  congr 1
  apply Config.ext'
  simp only [trim,Config.inn_carrier,inter_assoc,inter_eq_self_of_subset_right b]




theorem discrepancy (data : InCell p β μ c Q) (s : Stationary Q) (ni : Integrable N Q)
    (i : Integrable load Q) (d : D.carrier ⊆ c.W.carrier)
    (b : Metric.closedBall (0:Plane) H ⊆ c.W.carrier)
    (a : MeasurableSet A) (loc : ∀ X Y, Agrees H X Y → (X ∈ A ↔ Y ∈ A))
    (ep : 0 < ε) (mp : 0 < M)
    (h : ∀ Y : Config, Y.1 ⊆ (reduced c.W D).carrier →
      RatioBound D A Y (newD p c.R β μ (reduced c.W D) Y)
      (kernel p β μ D.carrier (trim Y H) A) (ENNReal.ofReal (totalError ε M Y))) :
    |Q.real A - (∫ X, truncated p β μ D.carrier A H X ∂Q)| ≤ ε + (∫ X, load X ∂Q)/M := by
  let f := fun X => kernel p β μ D.carrier (trim X H) A
  have m : Measurable f := (Measure.measurable_coe a).comp
    ((kernel_meas p β μ _ D.borel).comp (trim_meas _))
  have u (X) : f X ≤ 1 := (measure_mono (subset_univ _)).trans (mass_le _ _ _ _ _)
  have em : Measurable fun Y => ENNReal.ofReal (totalError ε M Y) :=
    (measurable_const.add (load_meas.div_const _)).ennreal_ofReal
  have t := data.integrated (divide d) a m em
    (fun _ => (u _).trans_lt ENNReal.one_lt_top |>.ne)
    (fun _ => ENNReal.ofReal_ne_top) h
  have re (X : Config) : f ((X.inn c.W.carrier).out D.carrier) = f X := by
    unfold f
    rw [trim_out b,kernel,kernel,erase_twice (Set.Subset.rfl)]
  have e (X : Config) : A.indicator (1:Config → ℝ≥0∞) (X.inn c.W.carrier) =
      A.indicator 1 X := by
    have a := loc (X.inn c.W.carrier) X (by
      intro y hy
      rw [Config.inn_carrier]
      exact and_iff_left (b (mem_closedBall_zero_iff.mpr hy)))
    simp only [indicator,a,Pi.one_apply]
  apply integrated_error (c:=c) (A:=A) D m u ep mp s i (good_ae s ni)
  simp only [e,re,lintegral_indicator_one a] at t
  exact t

theorem comparison {Q : ℕ → Measure Config} {cells : ℕ → Cell}
    (h : ∀ j, InCell p β μ (cells j) (Q j)) (s : ∀ j, Stationary (Q j))
    (ni : Uniform Q N) (large : Tendsto (fun j => (cells j).R) atTop atTop)
    (bp : 0 < β) : Comparison Q p β μ := by
  rintro z L hl A ⟨a,r,loc⟩ ε hp
  let D : Window := ⟨Local.square z L,measurableSet_square _ _,2*L+‖z‖,
    fun x e => mem_closedBall_zero_iff.mpr ((norm_le_norm_sub_add x z).trans
      (add_le_add_left (mem_closedBall_iff_norm.mp (square_subset_ball z L e)) _))⟩
  obtain ⟨B,t,g⟩ := load_mean s ni
  let M := B/(ε/2)
  have m : 0 < M := by unfold M; positivity
  have e := compare p bp m (half_pos hp) μ (D:=D) (z:=z) hl rfl
  filter_upwards [e,tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop r),
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop D.bound)] with H u hr hd
  filter_upwards [large.eventually (eventually_ge_atTop (4*(H:ℝ)))] with j hj
  have b : Metric.closedBall (0:Plane) H ⊆ (cells j).W.carrier :=
    Set.Subset.trans (Metric.closedBall_subset_closedBall (by
      change 4*(H:ℝ) ≤ (cells j).R at hj
      linarith)) (cells j).inside
  have d := D.bounded.trans ((Metric.closedBall_subset_closedBall hd).trans b)
  have v : ∀ X Y, Agrees H X Y → (X ∈ A ↔ Y ∈ A) :=
    fun X Y l => loc X Y (fun x hx => l x (hx.trans hr))
  have g₁ := (g j).1
  obtain ⟨_,nn⟩ := ni
  apply (discrepancy (h j) (s j) (nn j).1 g₁ d b a v (half_pos hp) m
    (fun Y hy => u (cells j) (by linarith [Nat.cast_nonneg (α:=ℝ) H])
      _ (divide d) Y hy A a v)).trans
  have q : (∫ X, load X ∂Q j)/M ≤ ε/2 := by
    rw [div_le_iff₀ m,show ε/2*M=B by unfold M; field_simp]
    exact (g j).2
  linarith

end SunHu.Period

