import Orient.PerLim.Refill

/-! Uniform Gaussian moments for periodic weighted counts. We use `Zf` with
zero intercept: `sq_le_rpow` absorbs any desired square into the cell energy.
Both exterior fields are bounded by the counts *after* insertion. -/
noncomputable section
open MeasureTheory Set Filter Topology LJ LJ.Local LJ.Exp
open scoped ENNReal
namespace Orient.PerLim
variable {m n β μ : ℝ} {Q : ℕ → Measure Config}

private lemma cell_lower (hn : 2 < n) (hm : n < m) (μ : ℝ) :
    ∃ c D : ℝ, 0 < c ∧ 0 < D ∧ ∀ (r : ℤ × ℤ) (ξ T : Config),
      ξ.val ⊆ T.val → Tf n T r ≠ ⊤ → ∀ {N : ℕ} {x : Fin N → Plane},
      Function.Injective x → (∀ i, x i ∈ cell r) →
      c * (N : ℝ) ^ (1 + m / 2) - D * (N : ℝ)^2 - D * (Tf n T r).toReal * N - μ * N ≤
        ham m n μ ξ x := by
  obtain ⟨c,D,hc,hD,hw⟩ := weight_le hn hm
  refine ⟨c,D,hc,hD,fun r ξ T hs ht N x hi hx => ?_⟩
  have hl := Tf_mono n hs r
  have htξ := ne_top_of_le_ne_top ht hl
  have h := hw 1 μ zero_le_one ξ r htξ N x hi hx
  have hnb (i) : nb n ξ (x i) ≠ ⊤ :=
    ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top htξ)
      (nb_le_Tf (by linarith : 0 ≤ n) ξ (hx i))
  unfold Exp.gWeight at h
  rw [ite_eq_left (fun i => (Exp.summable_iff hn hm ξ (x i)).mpr (hnb i)),
    ENNReal.ofReal_le_ofReal_iff (Real.exp_pos _).le, Real.exp_le_exp] at h
  unfold Exp.ham Exp.wx
  have he := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (ENNReal.toReal_mono ht hl) hD.le) (Nat.cast_nonneg (α := ℝ) N)
  linarith

private lemma excess_bound (hn : 2 < n) (hm : n < m) (hb : 0 < β) (μ : ℝ)
    {ε a : ℝ} (hε : 0 < ε) (ha : 0 ≤ a) :
    ∃ C : ℝ, 0 < C ∧ ∀ r R S put w, Fiber m n β μ (cell r) R S put w →
      ∀ {N : ℕ} {x : Fin N → Plane}, Function.Injective x → (∀ i, x i ∈ cell r) →
      w (cf x) * ENNReal.ofReal (Real.exp (a * (Zf n ε 0 (put (cf x)) r).toReal ^ 2)) ≤
        w (cf x) + ENNReal.ofReal C := by
  obtain ⟨c,D,hc,hD,he⟩ := cell_lower hn hm μ
  obtain ⟨C,hC,hq⟩ := sq_le_rpow (θ := β*c) (κ := β * (D + D/ε + |μ|) + a)
    (p := 1 + m / 2) (by positivity) (by positivity) (by linarith)
  refine ⟨Real.exp C, Real.exp_pos _, fun r R S put w F N x hi hx => ?_⟩
  let T := put (cf x)
  by_cases hZ : Zf n ε 0 T r = 0
  · simp [show Zf n ε 0 (put (cf x)) r = 0 from hZ]
  have hcT : cnt T r = N := F.meas_put (measurableSet_cell r) hi hx
  have htf : Tf n T r ≠ ⊤ := F.tf_put hn hi hx r
  have hlt : ε * (Tf n T r).toReal < N := by
    have h : ENNReal.ofReal ε * Tf n T r < N := by
      by_contra! h
      apply hZ
      rw [Zf,hcT,ENNReal.ofReal_zero,zero_add,tsub_eq_zero_of_le h]
    rw [← ENNReal.ofReal_toReal htf, ← ENNReal.ofReal_mul hε.le, ← ENNReal.ofReal_natCast,
      ENNReal.ofReal_lt_ofReal_iff_of_nonneg (by positivity)] at h
    exact h
  have hn0 : (0 : ℝ) < N := lt_of_le_of_lt (by positivity) hlt
  have hn1 : (1 : ℝ) ≤ N := by exact_mod_cast (show 0 < N by exact_mod_cast hn0)
  have hμ : μ * N ≤ |μ| * (N : ℝ)^2 :=
    (mul_le_mul_of_nonneg_right (le_abs_self μ) hn0.le).trans
      (mul_le_mul_of_nonneg_left (by nlinarith) (abs_nonneg μ))
  have ht : (Tf n T r).toReal ≤ N / ε := by rw [le_div_iff₀ hε,mul_comm]; exact hlt.le
  have hD' : D * (Tf n T r).toReal * N ≤ D / ε * (N : ℝ)^2 := by
    calc D * (Tf n T r).toReal * N ≤ D * (N / ε) * N := by gcongr
      _ = _ := by ring
  have hZ' : (Zf n ε 0 T r).toReal ≤ N := by
    simpa using ENNReal.toReal_mono (ENNReal.natCast_ne_top N) ((Zf_le_cnt n ε 0 T r).trans hcT.le)
  have hq' := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ENNReal.toReal_nonneg hZ' 2) ha
  have h1 := he r S T (F.insert hi hx).1 htf hi hx
  have h2 := he r (T.out (cell r)) T sdiff_subset htf hi hx
  have h3 : c * (N : ℝ) ^ (1 + m / 2) - (D + D/ε + |μ|) * (N : ℝ)^2 ≤
      (ham m n μ S x + ham m n μ (T.out (cell r)) x)/2 := by linarith
  refine le_trans ?_ le_add_self
  rw [(F.insert hi hx).2.2.2.2, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
  refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_)
  linarith [hq N hn0.le, mul_le_mul_of_nonneg_left h3 hb.le]

private lemma excess_moment (hn : 2 < n) (hm : n < m) (hb : 0 < β)
    (hp : ∀ i, IsProbabilityMeasure (Q i))
    (hr : ∀ i r, Refill m n β μ (cell r) 0 (Q i)) {ε a : ℝ} (hε : 0 < ε) (ha : 0 ≤ a) :
    ∃ C : ℝ, 0 < C ∧ ∀ i r,
      ∫⁻ S, ENNReal.ofReal (Real.exp (a * (Zf n ε 0 S r).toReal ^ 2)) ∂Q i ≤ ENNReal.ofReal C := by
  obtain ⟨C,hC,h⟩ := excess_bound hn hm hb μ hε ha
  refine ⟨1 + C * Real.exp 1,by positivity,fun i r => ?_⟩
  let f := fun S => ENNReal.ofReal (Real.exp (a * (Zf n ε 0 S r).toReal ^ 2))
  have mf : Measurable f :=
    (((measurable_Zf n ε 0 r).ennreal_toReal.pow_const 2).const_mul a).exp.ennreal_ofReal
  let B := ENNReal.ofReal (1 + C * Real.exp 1)
  refine le_trans (hr i r f (fun _ => B) mf measurable_const ?_) (by
    rw [lintegral_const, measure_univ, mul_one])
  intro S put w F
  refine (lintegral_mQ_mono (measurableSet_cell r) (F.mw.mul (mf.comp F.mp))
    (F.mw.add_const (ENNReal.ofReal C)) (fun N x hi hx => h r 0 S put w F hi hx)).trans ?_
  have hv : volume (cell r) = 1 := by rw [Exp.cell,volume_square _ zero_le_one]; simp
  have h1 : 1 ≤ ∫⁻ T, w T ∂mQ (cell r) := F.vacuum ▸ vacuum_le F.mw (cell r)
  rw [lintegral_add_left F.mw,lintegral_const,mQ_univ (by rw [hv]; exact ENNReal.one_ne_top),
    hv,ENNReal.toReal_one,lintegral_mul_const _ F.mw]
  unfold B
  rw [ENNReal.ofReal_add zero_le_one (by positivity),ENNReal.ofReal_one,ENNReal.ofReal_mul hC.le,
    mul_add,mul_one]
  exact add_le_add_right (le_mul_of_one_le_left zero_le h1) _

theorem tails_of_refill (hn : 2 < n) (hm : n < m) (hb : 0 < β)
    (hp : ∀ i, IsProbabilityMeasure (Q i)) (ht : ∀ i r, ∀ᵐ S ∂Q i, Tf n S r ≠ ⊤)
    (hr : ∀ i r, Refill m n β μ (cell r) 0 (Q i)) : Tails n Q := by
  refine ⟨hp,ht,fun a ha => ?_⟩
  have hκ := kap_ne_top hn
  let κ := (kap n).toReal
  have hκ1 : 1 ≤ κ := by simpa using ENNReal.toReal_mono hκ (one_le_kap n)
  have hκ0 : kap n ≠ 0 := (lt_of_lt_of_le one_pos (one_le_kap n)).ne'
  let ε : ℝ := (2 * (2 ^ n * (2 * κ)))⁻¹
  have hε : 0 < ε := by unfold ε; positivity
  have hsmall : ENNReal.ofReal ε * (ENNReal.ofReal (2 ^ n) * (2 * kap n)) ≤ 2⁻¹ := by
    have e : kap n = ENNReal.ofReal κ := (ENNReal.ofReal_toReal hκ).symm
    rw [e,show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by simp, ← ENNReal.ofReal_mul (by norm_num),
      ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul hε.le,
      ← ENNReal.ofReal_inv_of_pos (by norm_num)]
    apply ENNReal.ofReal_le_ofReal
    unfold ε
    rw [mul_inv, mul_assoc, inv_mul_cancel₀ (by positivity),mul_one]
  let b := a * (2 * κ)^2
  have hb' : 0 ≤ b := by unfold b; positivity
  obtain ⟨C,hC,h⟩ := excess_moment hn hm hb hp hr hε hb'
  refine ⟨C,hC,fun i r => ?_⟩
  let w := fun j => (kap n)⁻¹ * kw n (r-j)
  have hw : ∑' j, w j = 1 := by
    unfold w
    rw [ENNReal.tsum_mul_left, tsum_kw, ENNReal.inv_mul_cancel hκ0 hκ]
  let g := fun j S => ENNReal.ofReal (Real.exp (b * (Zf n ε 0 S j).toReal ^ 2))
  have mg (j) : Measurable (g j) :=
    (((measurable_Zf n ε 0 j).ennreal_toReal.pow_const 2).const_mul b).exp.ennreal_ofReal
  refine le_trans (b := ∫⁻ S, ∑' j, w j * g j S ∂Q i) (lintegral_mono_ae ?_) ?_
  · filter_upwards [ht i r] with S hT
    let A := ∑' j, w j * Zf n ε 0 S j
    have e : kap n * A = ∑' j, kw n (r-j) * Zf n ε 0 S j := by
      unfold A w
      rw [← ENNReal.tsum_mul_left]
      refine tsum_congr fun j => ?_
      rw [← mul_assoc, ← mul_assoc, ENNReal.mul_inv_cancel hκ0 hκ, one_mul]
    have hAt : A ≠ ⊤ := by
      have h1 : kap n * A ≤ Tf n S r := by
        rw [e]
        exact ENNReal.tsum_le_tsum fun j => mul_le_mul_right (Zf_le_cnt n ε 0 S j) _
      intro hh
      rw [hh, ENNReal.mul_top hκ0] at h1
      exact hT (top_le_iff.mp h1)
    have h1 := Tf_le_Zf hn (K := 0) hsmall hT
    rw [← e, ENNReal.ofReal_zero,zero_mul,add_zero] at h1
    have h2 := ENNReal.toReal_mono
      (ENNReal.mul_ne_top ENNReal.ofNat_ne_top (ENNReal.mul_ne_top hκ hAt)) h1
    rw [ENNReal.toReal_mul,ENNReal.toReal_mul, ENNReal.toReal_ofNat] at h2
    have h3 := jensen_expPow hw (fun j => ne_top_of_le_ne_top (cnt_ne_top S j)
      (Zf_le_cnt n ε 0 S j)) hAt hb' (p := 2) (by norm_num)
    simp only [Real.rpow_two] at h3
    refine le_trans (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_)) h3
    have h4 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ENNReal.toReal_nonneg h2 2) ha
    rw [← mul_assoc 2, mul_pow, ← mul_assoc] at h4
    exact h4
  · rw [lintegral_tsum fun j => ((mg j).const_mul _).aemeasurable]
    calc ∑' j, ∫⁻ S, w j * g j S ∂Q i ≤ ∑' j, w j * ENNReal.ofReal C := by
          refine ENNReal.tsum_le_tsum fun j => ?_
          rw [lintegral_const_mul _ (mg j)]
          exact mul_le_mul_right (h i j) _
      _ = _ := by rw [ENNReal.tsum_mul_right,hw,one_mul]

end Orient.PerLim
