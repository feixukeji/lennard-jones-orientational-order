import Orient.Swap.Str.Events

/-! Fourth moment of the singular factor actually used by `wall_change`. -/
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal
namespace Orient.Swap.Str

variable {X : Type} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]

def series (k : ℕ) := ∑' n : ℕ, ((n:ℝ)+2)^k * Real.exp (-n)

lemma series_summable (k : ℕ) :
    Summable fun n : ℕ => ((n:ℝ)+2)^k * Real.exp (-n) := by
  have h := Real.summable_pow_mul_exp_neg_nat_mul k one_pos
  convert! (h.comp_injective (i := fun n : ℕ => n+2)
    (fun _ _ e => Nat.add_right_cancel e)).mul_right (Real.exp 2) using 1
  funext n
  simp only [Function.comp_apply,Nat.cast_add,Nat.cast_ofNat,mul_assoc,← Real.exp_add]
  ring_nf

lemma bins {f g : X → ℝ} {A : Set X} (ma : MeasurableSet A)
    (mf : Measurable f) (mg : Measurable g) (nf : ∀ x, 0 ≤ f x)
    {K C : ℝ} (hk : 0 ≤ K) (hc : 0 ≤ C) (k : ℕ)
    (tail : ∀ n : ℕ, μ.real (A ∩ {x | (n:ℝ) ≤ g x}) ≤ C*Real.exp (-n))
    (bound : ∀ᵐ x ∂μ, f x = 0 ∨ (x ∈ A ∧ 0 ≤ g x ∧ f x ≤ K*(1+g x)^k)) :
    Integrable f μ ∧ (∫ x, f x ∂μ) ≤ K*C*series k := by
  let S (n : ℕ) := A ∩ {x | (n:ℝ) ≤ g x}
  let p (n : ℕ) := K*((n:ℝ)+2)^k
  let u (n : ℕ) := (S n).indicator (fun _ => ENNReal.ofReal (p n))
  have m (n) : MeasurableSet (S n) := ma.inter (measurableSet_le measurable_const mg)
  have z (n) : Measurable (u n) := measurable_const.indicator (m n)
  have h : (∫⁻ x, ENNReal.ofReal (f x) ∂μ) ≤ ENNReal.ofReal (K*C*series k) := by
    calc
      _ ≤ ∫⁻ x, ∑' n, u n x ∂μ := by
        apply lintegral_mono_ae
        filter_upwards [bound] with x hx
        rcases hx with e | ⟨a,b,d⟩
        · simp [e]
        let i := ⌊g x⌋₊
        have mem : x ∈ S i := ⟨a,Nat.floor_le b⟩
        refine le_trans ?_ (ENNReal.le_tsum (f := fun n => u n x) i)
        simp only [u,indicator_of_mem mem]
        have l : 1+g x ≤ (i:ℝ)+2 := by unfold i; linarith [Nat.lt_floor_add_one (g x)]
        exact ENNReal.ofReal_le_ofReal (d.trans
          (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) l _) hk))
      _ = ∑' n, ∫⁻ x, u n x ∂μ := lintegral_tsum (fun n => (z n).aemeasurable)
      _ ≤ _ := by
        rw [series,← tsum_mul_left,ENNReal.ofReal_tsum_of_nonneg (fun n => by positivity)
          ((series_summable k).mul_left _)]
        refine ENNReal.tsum_le_tsum fun n => ?_
        unfold u
        rw [lintegral_indicator (m n),setLIntegral_const]
        have pp : 0 ≤ p n := by unfold p; positivity
        rw [← ENNReal.ofReal_toReal (measure_ne_top μ (S n)),← ENNReal.ofReal_mul pp]
        exact ENNReal.ofReal_le_ofReal ((mul_le_mul_of_nonneg_left (tail n) pp).trans_eq
          (by unfold p; ring))
  have i := (lintegral_ofReal_ne_top_iff_integrable mf.aestronglyMeasurable
    (.of_forall nf)).mp (ne_top_of_le_ne_top ENNReal.ofReal_ne_top h)
  refine ⟨i,?_⟩
  rw [← ofReal_integral_eq_lintegral_ofReal i (.of_forall nf)] at h
  have k' : 0 ≤ series k := tsum_nonneg fun n => by positivity
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp h

private def major := (4:ℝ)^8 + Real.exp 12

private lemma major_nn : 0 ≤ major := by unfold major; positivity

private lemma inverse {z : ℝ} (hz : z < 1) :
    ((1-z)^8)⁻¹ ≤ major*(1+ψ z) := by
  have u : 0 ≤ ψ z := ENNReal.toReal_nonneg
  by_cases h : z ≤ 3/4
  · have t := inv_anti₀ (by norm_num : 0 < ((1:ℝ)/4)^8)
      (pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1/4) (by linarith : 1/4 ≤ 1-z) 8)
    exact t.trans (le_trans (by unfold major; linarith [Real.exp_pos 12] : _ ≤ major)
      (le_mul_of_one_le_right major_nn (by linarith)))
  have den : 0 < (1-z)^8 := pow_pos (sub_pos.mpr hz) _
  have m : Real.exp (-12) ≤ expNegInvGlue ((z-1/2)/3) := by
    have e : 0 < (z-1/2)/3 := by linarith
    rw [expNegInvGlue,ite_eq_right (not_le.mpr e)]
    apply Real.exp_le_exp.mpr
    have b := inv_anti₀ (by norm_num : (0:ℝ) < 1/12)
      (by linarith : 1/12 ≤ (z-1/2)/3)
    linarith
  have w : Real.exp (-12) * ((1-z)^8)⁻¹ ≤ ψ z := by
    rw [ψ_formula hz,div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_right m (by positivity)
  rw [Real.exp_neg] at w
  exact ((inv_mul_le_iff₀ (Real.exp_pos _)).mp w).trans
    (mul_le_mul (by unfold major; linarith) (by linarith) u major_nn)

def wallConstant := major^5 * (2*Real.exp (2*ψ (9/16))) * series 5

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {d : ℕ}

theorem wall_moment (G : Gibbs d) (mt : MidpointTransport)
    {L : Vec d → E} {α : ℝ} (w : G.SingleWall L α) (nn : 0 ≤ α)
    (typical : (1:ℝ)/2 ≤ G.P.real {z | ‖L z‖ ≤ 1/8}) :
    Integrable (fun z => wallH (L z)^4) G.P ∧
      (∫ z, wallH (L z)^4 ∂G.P) ≤ wallConstant*Real.exp (-α/32) := by
  let A := {x | 1/4 ≤ ‖L x‖}
  have m : MeasurableSet A := measurableSet_le measurable_const w.meas
  have f : Measurable (fun z => wallH (L z)^4) := by
    have a := w.meas
    unfold wallH
    exact (Measurable.ite m ((measurable_const.sub a).pow_const 10).inv measurable_const).pow_const 4
  have t (n : ℕ) : G.P.real (A ∩ {z | (n:ℝ) ≤ ψ ‖L z‖}) ≤
      (2*Real.exp (2*ψ (9/16) - α/32))*Real.exp (-n) := by
    rw [mul_assoc,← Real.exp_add,← sub_eq_add_neg]
    exact G.wall_tail mt w nn typical _
  have a : 0 ≤ major^5 := pow_nonneg major_nn _
  obtain ⟨i,b⟩ := bins m f (Gibbs.wall_meas.comp w.meas) (fun z => by positivity) a
    (by positivity : 0 ≤ 2*Real.exp (2*ψ (9/16) - α/32)) 5 t (by
      filter_upwards [G.feasible] with z hz
      by_cases h : 1/4 ≤ ‖L z‖
      · refine Or.inr ⟨h,ENNReal.toReal_nonneg,?_⟩
        have k := pow_le_pow_left₀ (by positivity) (inverse (w.interior z hz)) 5
        simp only [wallH,ite_eq_left h,inv_pow,← pow_mul,mul_pow,Function.comp_apply] at k ⊢
        exact k
      exact Or.inl (by rw [wallH,ite_eq_right h]; norm_num))
  refine ⟨i,b.trans_eq ?_⟩
  rw [wallConstant,Real.exp_sub,neg_div,Real.exp_neg]
  ring

end Orient.Swap.Str
