import SunHu.Nested

/-! Consistency of the specifications, used at the end of §9.2. -/
open LJ LJ.Local LJ.LowStatement SunHu.Cutoff SunHu.Unordered MeasureTheory Finset Filter
open scoped ENNReal Classical
noncomputable section
namespace SunHu.Spec
variable {p : Powers} {β μ : ℝ} {X : Config} {W U V : Window}

def vac (D : Set Plane) := ENNReal.ofReal (Real.exp (-(volume D).toReal))

theorem square_enclosure (W : Window) :
    ∃ z : Plane, ∃ s : ℝ, 0 < s ∧ W.carrier ⊆ Local.square z s := by
  obtain ⟨_,z,s,h,e,inc⟩ := container (R:=max W.bound 1) (lt_max_of_lt_right zero_lt_one)
  rw [e] at inc
  exact ⟨z,s,h,(W.bounded.trans (Metric.closedBall_subset_closedBall (le_max_left _ _))).trans inc⟩

theorem Z_finite (h : Decays p X) (hb : 0 < β) (μ : ℝ) (W : Window) :
    partOut p.m p.n β μ W.carrier X ≠ ⊤ := by
  obtain ⟨z,s,hs,inc⟩ := square_enclosure W
  obtain ⟨K,ht,a⟩ := dominates h (z:=z) hs hb μ
  have b : volume W.carrier ≠ ⊤ :=
    ne_top_of_le_ne_top (by rw [volume_square _ hs.le]; finiteness) (measure_mono inc)
  apply ENNReal.mul_ne_top ENNReal.ofReal_ne_top
  apply ne_top_of_le_ne_top (series_bound b ht)
  apply ENNReal.tsum_le_tsum
  intro k
  apply mul_le_mul_right
  have e : (∫⁻ _x in region W.carrier k, K) = K * volume W.carrier^k := by
    simp [Unordered.region,volume_pi_pi]
  rw [←e]
  apply lintegral_mono_ae
  rw [ae_restrict_iff' (MeasurableSet.univ_pi (fun _ => W.borel))]
  filter_upwards [Local.ae_injective k] with x hx i
  exact a _ Set.Subset.rfl k _ hx (fun j => inc (i j (Set.mem_univ _)))

theorem fresh_out (h : ∀ x ∈ X.1, x ∉ W.carrier) : X.out W.carrier = X := by
  apply Config.ext'
  ext z
  exact ⟨fun r => r.1,fun m => ⟨m,h z m⟩⟩

theorem base_factor (p : Powers) (β μ : ℝ) (W : Window) {f : Config → ℝ≥0∞}
    (m : Measurable f) (h : ∀ x ∈ X.1, x ∉ W.carrier) :
    vac W.carrier * base W.carrier X (fun Y => factor p β μ W Y*f Y) =
      ∫⁻ Y, f Y ∂law p β μ W.carrier X := by
  rw [expectation p β μ W.carrier X m]
  unfold vac base poissonInt
  congr 1
  apply tsum_congr
  intro k
  congr 1
  apply lintegral_congr_ae
  rw [Filter.EventuallyEq,ae_restrict_iff' (region_meas W.borel k)]
  filter_upwards [Local.ae_injective k] with x hx i
  have g (j) := i j (Set.mem_univ j)
  have e := labels p W X hx g
  have a := (assembled W X g).1
  rw [fresh_out h] at e a
  simp only [factor,e,a,Low.card_im hx,Fintype.card_fin,LowStatement.boltz]

theorem nested_integral (d : Division W U V) (p : Powers) (β μ : ℝ) {X : Config}
    (h : ∀ x ∈ X.1, x ∉ V.carrier) (dec : Decays p X)
    (f : Config → ℝ≥0∞) :
    base V.carrier X (fun Y => factor p β μ W Y*f Y) =
      factor p β μ U X * base V.carrier X (fun Y => factor p β μ V Y*f Y) := by
  unfold base
  rw [←ENNReal.tsum_mul_left]
  apply tsum_congr
  intro k
  rw [mul_left_comm (factor p β μ U X),
    ←lintegral_const_mul' _ _ (show factor p β μ U X ≠ ⊤ from ENNReal.ofReal_ne_top)]
  congr 1
  apply setLIntegral_congr_fun (region_meas V.borel k)
  intro x hx
  have e := Config.out_add (S:=X) (Λ:=V.carrier) (x:=x)
    (fun i => hx i (Set.mem_univ _))
  rw [fresh_out h] at e
  simp only [d.factor_split (add_decays dec x),e,mul_assoc]

theorem inside_integral (d : Division W U V) (dec : Decays p X)
    (hb : 0 < β) (μ : ℝ) (h : ∀ x ∈ X.1, x ∉ V.carrier)
    {A : Set Config} (m : MeasurableSet A) :
    base V.carrier X (fun Y => factor p β μ W Y * kernel p β μ V.carrier Y A) =
      base V.carrier X (fun Y => factor p β μ W Y * A.indicator 1 Y) := by
  rw [nested_integral d p β μ h dec (fun Y => kernel p β μ V.carrier Y A),
    nested_integral d p β μ h dec (A.indicator 1)]
  congr 1
  have v : vac V.carrier ≠ 0 := (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne'
  apply (ENNReal.mul_right_inj v ENNReal.ofReal_ne_top).mp
  have c : base V.carrier X (fun Y => factor p β μ V Y * kernel p β μ V.carrier Y A) =
      base V.carrier X (fun Y => factor p β μ V Y * kernel p β μ V.carrier X A) := by
    apply tsum_congr
    intro k
    congr 1
    apply setLIntegral_congr_fun (region_meas V.borel k)
    intro x hx
    have e := Config.out_add (S:=X) (Λ:=V.carrier) (x:=x)
      (fun i => hx i (Set.mem_univ _))
    rw [fresh_out h] at e
    simp only [kernel,e,fresh_out h]
  rw [c,base_factor p β μ V (f:=fun _ => kernel p β μ V.carrier X A) measurable_const h,
    base_factor p β μ V (f:=A.indicator 1) (measurable_one.indicator m) h,
    lintegral_const,lintegral_indicator_one m, kernel,Measure.smul_apply,smul_eq_mul,
    total,fresh_out h,mul_comm]
  apply ENNReal.mul_inv_cancel_left _ (Z_finite dec hb _ _)
  exact ((ENNReal.ofReal_pos.mpr (Real.exp_pos _)).trans_le (Low.GB.partOut_ge _ _ _ _ _ _)).ne'

end SunHu.Spec

