import Orient.PerLim.Integrals

/-! The argument of `LJ.Exp.Hf_mean`, with the moment hypothesis separated
from `IsLocal`. The latter requires the exact cell DLR equation. -/
noncomputable section
open MeasureTheory Set Filter Topology LJ LJ.Local LJ.Exp
open scoped ENNReal
namespace Orient.PerLim
variable {Q : ℕ → Measure Config} {n β κ : ℝ}

private def tailWeight (n : ℝ) (R : ℕ) (r : ℤ × ℤ) :=
  if r ∈ boxR R then 0 else kw n (0 - r)

private lemma tail_pos (n : ℝ) (R : ℕ) : ∑' r, tailWeight n R r ≠ 0 := by
  have h : ((R : ℤ)+1, (0 : ℤ)) ∉ boxR R := by
    rw [boxR, Finset.mem_product, Finset.mem_Icc]; simp
  have hl := ENNReal.le_tsum (f := tailWeight n R) ((R : ℤ)+1, 0)
  simp only [tailWeight, ite_eq_right h] at hl
  exact (lt_of_lt_of_le (ENNReal.ofReal_pos.mpr (kd_pos n _)) hl).ne'

private lemma product_exp {x y c t a : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (ha : 0 ≤ a)
    (h : y ≤ c * t) :
    Real.exp (a * (x * y)) ≤ Real.exp (a * x ^ (2 : ℝ)) + Real.exp (a * c^2 * t^2) := by
  rw [Real.rpow_two]
  rcases le_total y x with hxy|hxy
  · refine le_add_of_le_of_nonneg (Real.exp_le_exp.mpr ?_) (Real.exp_pos _).le
    exact mul_le_mul_of_nonneg_left (by nlinarith) ha
  · refine le_add_of_nonneg_of_le (Real.exp_pos _).le (Real.exp_le_exp.mpr ?_)
    rw [mul_assoc, ← mul_pow]
    exact mul_le_mul_of_nonneg_left (by nlinarith [pow_le_pow_left₀ hy h 2]) ha

theorem Tails.truncation (ht : Tails n Q) (hn : 2 < n) (hb : 0 < β) (hκ : 0 < κ) (j : ℕ) :
    ∃ δ : ℕ → ℝ≥0∞, Tendsto δ atTop (𝓝 0) ∧ ∀ᶠ R in atTop, ∀ i,
      ∀ {Λ : Set Plane}, Λ ⊆ box j → ∫⁻ S, Hf n β κ Λ R S ∂Q i ≤ δ R := by
  let c : ℝ := (1 + 2 * j) ^ n
  have hc : 0 < c := by unfold c; positivity
  obtain ⟨C,_,hC⟩ := ht.exp (β * κ) (by positivity)
  obtain ⟨D,_,hD⟩ := ht.exp (β * κ * c^2) (by positivity)
  let k := fun R => ∑' r, tailWeight n R r
  have hk : Tendsto k atTop (𝓝 0) := tendsto_tail (g := fun r => kw n (0-r))
    (by rw [tsum_kw]; exact kap_ne_top hn)
  refine ⟨fun R => k R * (ENNReal.ofReal C + ENNReal.ofReal D), ?_, ?_⟩
  · have h := ENNReal.Tendsto.mul_const (b := ENNReal.ofReal C + ENNReal.ofReal D) hk
      (Or.inr (ENNReal.add_ne_top.mpr ⟨ENNReal.ofReal_ne_top,ENNReal.ofReal_ne_top⟩))
    rwa [zero_mul] at h
  filter_upwards [hk.eventually (gt_mem_nhds one_pos)] with R hR i Λ hΛ
  have hkt : k R ≠ ⊤ := ne_top_of_lt hR
  have hkp : k R ≠ 0 := tail_pos n R
  let w := fun r => (k R)⁻¹ * tailWeight n R r
  have hw : ∑' r, w r = 1 := by
    unfold w
    rw [ENNReal.tsum_mul_left]; exact ENNReal.inv_mul_cancel hkp hkt
  let F := fun r S => ENNReal.ofReal (Real.exp (β * κ * (Tf n S r).toReal ^ (2 : ℝ)))
  let G := fun S => ENNReal.ofReal (Real.exp (β * κ * c ^ 2 * (Tf n S 0).toReal ^ 2))
  have hpt : ∀ᵐ S ∂Q i, Hf n β κ Λ R S ≤ k R * ((∑' r, w r * F r S) + G S) := by
    filter_upwards [ht.tf i 0, ae_all_iff.mpr (ht.tf i)] with S hS hSr
    let X := ∑' r, w r * cnt S r
    have e : tl n R S = k R * X := by
      unfold X
      rw [tl_eq, ← ENNReal.tsum_mul_left]
      refine tsum_congr fun r => ?_
      unfold w tailWeight
      rw [← mul_assoc, ← mul_assoc, ENNReal.mul_inv_cancel hkp hkt, one_mul]
      split_ifs <;> simp
    have hX : X ≠ ⊤ := by
      intro h
      have := ne_top_of_le_ne_top hS (tl_le n R S)
      rw [e,h,ENNReal.mul_top hkp] at this
      exact this rfl
    have hN : (S.meas Λ).toReal ≤ c * (Tf n S 0).toReal := by
      have h := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hS)
        ((measure_mono hΛ).trans (meas_box_le (by linarith : 0 ≤ n) j S))
      rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal hc.le] at h
    have hθ : (k R).toReal ≤ 1 := by
      simpa using ENNReal.toReal_mono ENNReal.one_ne_top hR.le
    have hJ := jensen_expPow hw (fun r => cnt_ne_top S r) hX
      (a := β * κ) (p := 2) (by positivity) (by norm_num)
    have he : β * (κ * (tl n R S).toReal * (S.meas Λ).toReal) =
        (k R).toReal * (β * κ * (X.toReal * (S.meas Λ).toReal)) := by
      rw [e, ENNReal.toReal_mul]; ring
    unfold LJ.Exp.Hf
    rw [he]
    refine (ENNReal.ofReal_le_ofReal ((exp_sub_one_le ENNReal.toReal_nonneg hθ).trans
      (mul_le_mul_of_nonneg_left (product_exp ENNReal.toReal_nonneg ENNReal.toReal_nonneg
        (by positivity : 0 ≤ β * κ) hN) ENNReal.toReal_nonneg))).trans ?_
    rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hkt,
      ENNReal.ofReal_add (Real.exp_pos _).le (Real.exp_pos _).le]
    refine mul_le_mul_right (add_le_add_left (hJ.trans ?_) _) _
    refine ENNReal.tsum_le_tsum fun r => mul_le_mul_right ?_ _
    refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ?_
      (by positivity)))
    exact Real.rpow_le_rpow ENNReal.toReal_nonneg
      (ENNReal.toReal_mono (hSr r) (cnt_le_Tf n S r)) (by norm_num)
  have mG : Measurable G :=
    (((measurable_Tf n 0).ennreal_toReal.pow_const 2).const_mul _).exp.ennreal_ofReal
  have mF (r) : Measurable (F r) := measurable_expPow (β * κ) 2 (measurable_Tf n r)
  refine (lintegral_mono_ae hpt).trans ?_
  rw [lintegral_const_mul' _ _ hkt, lintegral_add_right _ mG,
    lintegral_tsum fun r => ((mF r).const_mul _).aemeasurable]
  refine mul_le_mul_right (add_le_add ?_ (hD i 0)) _
  calc ∑' r, ∫⁻ S, w r * F r S ∂Q i
      ≤ ∑' r, w r * ENNReal.ofReal C := by
        refine ENNReal.tsum_le_tsum fun r => ?_
        rw [lintegral_const_mul _ (mF r)]
        exact mul_le_mul_right (by simpa only [F,Real.rpow_two] using hC i r) _
    _ = _ := by rw [ENNReal.tsum_mul_right, hw, one_mul]

end Orient.PerLim
