import Orient.Mixing

noncomputable section
open Filter Topology MeasureTheory LJ LJ.Local LJ.Exp
namespace Orient

lemma tiles_size (s : ℕ) : ((tiles s).card : ℝ) = (s : ℝ)^2 := by
  simp [tiles,pow_two]

private lemma close_count (s k : ℕ) (i : ℕ × ℕ) :
    ((tiles s).filter fun j => ‖grid j - grid i‖ < k).card ≤ (2*k+1) * s := by
  have hs : (tiles s).filter (fun j => ‖grid j - grid i‖ < k) ⊆
      Finset.Icc (i.1-k) (i.1+k) ×ˢ Finset.range s := by
    intro j hj
    obtain ⟨hj,h⟩ := Finset.mem_filter.mp hj
    have ha := (abs_coord_le (grid j - grid i) 0).trans_lt h
    simp [grid] at ha
    have h₁ : i.1 < j.1 + k := by exact_mod_cast (by linarith [(abs_lt.mp ha).1] :
      (i.1 : ℝ) < (j.1 : ℝ) + k)
    have h₂ : j.1 < i.1 + k := by exact_mod_cast (by linarith [(abs_lt.mp ha).2] :
      (j.1 : ℝ) < (i.1 : ℝ) + k)
    exact Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr (by omega), (Finset.mem_product.mp hj).2⟩
  refine (Finset.card_le_card hs).trans ?_
  rw [Finset.card_product, Nat.card_Icc, Finset.card_range]
  exact Nat.mul_le_mul_right _ (by omega)

lemma grid_average {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (u : Plane → E) (a : Plane → ℂ) (ha : Tendsto a far (𝓝 0))
    (hi : ∀ y z, inner ℂ (u y) (u z) = a (z-y)) :
    Tendsto (fun s : ℕ => ((s : ℝ)^2)⁻¹ * ‖∑ i ∈ tiles s, u (grid i)‖) atTop (𝓝 0) := by
  let M := ‖a 0‖
  have hM : 0 ≤ M := norm_nonneg _
  have diag (y) : ‖u y‖^2 = M := by
    unfold M
    rw [← sub_self y, ← hi, inner_self_eq_norm_sq_to_K, norm_pow, RCLike.norm_ofReal,
      abs_of_nonneg (norm_nonneg _)]
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  let d := ε^2 / 2
  have hd : 0 < d := by unfold d; positivity
  obtain ⟨r,hr⟩ := eventually_atTop.mp (eventually_comap.mp
    (ha.eventually (Metric.ball_mem_nhds _ hd)))
  obtain ⟨k,hk⟩ := exists_nat_gt r
  have near (s : ℕ) (i : ℕ × ℕ) :
      ∑ j ∈ tiles s, ‖inner ℂ (u (grid i)) (u (grid j))‖ ≤
        ((2*k+1 : ℕ) : ℝ) * s * M + s^2*d := by
    let b := fun j => ‖grid j - grid i‖ < k
    rw [← Finset.sum_filter_add_sum_filter_not (tiles s) b]
    apply add_le_add
    · have bound (j) : ‖inner ℂ (u (grid i)) (u (grid j))‖ ≤ M :=
        (norm_inner_le_norm _ _).trans (by
          nlinarith [diag (grid i), diag (grid j), sq_nonneg (‖u (grid i)‖ - ‖u (grid j)‖)])
      refine (Finset.sum_le_sum (fun j _ => bound j)).trans ?_
      rw [Finset.sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast close_count s k i) hM
    · have bound (j) (hj : j ∈ (tiles s).filter (fun j => ¬ b j)) :
          ‖inner ℂ (u (grid i)) (u (grid j))‖ ≤ d := by
        rw [hi]
        have h := hr _ (hk.le.trans (le_of_not_gt (Finset.mem_filter.mp hj).2))
          (grid j-grid i) rfl
        exact le_of_lt (by simpa [Metric.mem_ball, dist_zero_right] using h)
      refine (Finset.sum_le_sum bound).trans ?_
      rw [Finset.sum_const, nsmul_eq_mul, ← tiles_size]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast Finset.card_filter_le _ _) hd.le
  filter_upwards [tendsto_natCast_atTop_atTop.eventually
    (eventually_gt_atTop (((2*k+1 : ℕ) : ℝ) * M / d))] with s hs
  have hpos : 0 < (s : ℝ) := lt_of_le_of_lt (by positivity) hs
  have hsmall := (div_lt_iff₀ hd).mp hs
  let S := ∑ i ∈ tiles s, u (grid i)
  have bound : ‖S‖^2 ≤ (s : ℝ)^2 * (((2*k+1 : ℕ) : ℝ) * s * M + s^2*d) := by
    have he : ‖S‖^2 = ‖inner ℂ S S‖ := by
      rw [inner_self_eq_norm_sq_to_K, norm_pow, RCLike.norm_ofReal, abs_of_nonneg (norm_nonneg _)]
    rw [he]
    unfold S
    rw [sum_inner]
    refine (norm_sum_le _ _).trans (le_trans (Finset.sum_le_sum
      (g := fun _ => ((2*k+1 : ℕ) : ℝ) * s * M + s^2*d) fun i _ => ?_) ?_)
    · rw [inner_sum]
      exact (norm_sum_le _ _).trans (near s i)
    · rw [Finset.sum_const, nsmul_eq_mul, tiles_size]
  rw [dist_zero_right, Real.norm_of_nonneg (by positivity), inv_mul_eq_div,
    div_lt_iff₀ (by positivity)]
  refine lt_of_pow_lt_pow_left₀ 2 (by positivity) (bound.trans_lt ?_)
  calc
    _ < (s : ℝ)^2 * (s^2*d + s^2*d) := by
      apply mul_lt_mul_of_pos_left _ (by positivity)
      apply add_lt_add_left
      nlinarith [mul_lt_mul_of_pos_right hsmall hpos]
    _ = _ := by unfold d; ring

variable {P : Measure Config} {m n β μ : ℝ}
lemma avg_close (hn : 2 < n) (hm : n < m) (hb : 0 < β) (hP : Exp.IsGibbs m n β μ P)
    {f : Config → ℂ} (hf : MemLp f 2 P) (me : Measurable f) (hl : LocalObs f)
    {ε : ℝ} (he : 0 < ε) :
    ∃ s : ℕ, 0 < s ∧ (∫ S, ‖avg s f S‖ ∂P) ≤ (∫ S, ‖P[f | tail] S‖ ∂P) + ε := by
  have := hP.prob
  have hs := gibbsStationary _ _ _ _ hn hm hb _ hP
  let w := proj tail_le (hf.toLp f)
  let u := fun y => vec hs hf y - w
  have orth (y) : inner ℂ (vec hs hf y) w = inner ℂ w w := by
    rw [← proj_inner tail_le _ _ (proj_meas tail_le _), proj_tr hn hm hb hP]
  have cv := mixing hn hm hb hP hs hf me hl
  have t := grid_average u (fun y => inner ℂ (hf.toLp f) (vec hs hf y) - inner ℂ w w)
    (by simpa [w] using cv.sub_const (inner ℂ w w)) (by
      intro y z
      unfold u
      rw [inner_sub_left, inner_sub_right, inner_sub_right, inner_vec, orth,
        ← inner_conj_symm w (vec hs hf z), orth, inner_conj_symm]
      ring)
  obtain ⟨s,hs₀,hs'⟩ := ((eventually_gt_atTop 0).and
    (t.eventually (Metric.ball_mem_nhds _ he))).exists
  let v := ((s : ℝ)^2)⁻¹ • ∑ i ∈ tiles s, u (grid i)
  have hv : ‖v‖ < ε := by
    rw [dist_zero_right, Real.norm_of_nonneg (by positivity)] at hs'
    unfold v
    rw [norm_smul,Real.norm_of_nonneg (by positivity)]
    exact hs'
  have heq : (fun S => avg s f S) =ᵐ[P] fun S => w S + v S := by
    have hv' (i) : u (grid i) =ᵐ[P] fun S => tr f (grid i) S - w S := by
      filter_upwards [Lp.coeFn_sub (vec hs hf (grid i)) w, (tr_lp hs hf (grid i)).coeFn_toLp]
        with S h₁ h₂
      rw [show u (grid i) = vec hs hf (grid i) - w from rfl, h₁, Pi.sub_apply,vec,h₂]
    filter_upwards [Lp.coeFn_smul ((s : ℝ)^2)⁻¹ (∑ i ∈ tiles s, u (grid i)),
      Lp.coeFn_fun_finsetSum (tiles s) (fun i => u (grid i)), ae_all_iff.mpr hv']
      with S h₁ h₂ h₃
    simp only [v,h₁,Pi.smul_apply,h₂,h₃,Finset.sum_sub_distrib,Finset.sum_const,
      ← Nat.cast_smul_eq_nsmul ℝ,tiles_size,smul_sub,smul_smul,
      inv_mul_cancel₀ (show (s : ℝ)^2 ≠ 0 by positivity),one_smul,avg,add_sub_cancel]
  have hw : w =ᵐ[P] P[f | tail] := hf.condExpL2_ae_eq_condExp (𝕜 := ℂ) tail_le
  have iw := ((Lp.memLp w).integrable one_le_two).norm
  have iv := ((Lp.memLp v).integrable one_le_two).norm
  refine ⟨s,hs₀,?_⟩
  have heq' : (fun S => ‖avg s f S‖) =ᵐ[P] fun S => ‖w S + v S‖ :=
    heq.mono fun _ e => congrArg norm e
  have hw' : (fun S => ‖P[f|tail] S‖) =ᵐ[P] fun S => ‖w S‖ :=
    hw.symm.mono fun _ e => congrArg norm e
  rw [integral_congr_ae heq', integral_congr_ae hw']
  refine (integral_mono_of_nonneg (Eventually.of_forall fun _ => norm_nonneg _)
    (iw.add iv) (Eventually.of_forall fun S => norm_add_le (w S) (v S))).trans ?_
  simp only [Pi.add_apply]
  rw [integral_add iw iv]
  refine add_le_add le_rfl (le_trans ?_ hv.le)
  rw [integral_norm_eq_lintegral_enorm (Lp.memLp v).aestronglyMeasurable,
    ← eLpNorm_one_eq_lintegral_enorm (Lp.memLp v).aestronglyMeasurable, Lp.norm_def]
  exact ENNReal.toReal_mono (Lp.eLpNorm_ne_top v)
    (eLpNorm_le_eLpNorm_of_exponent_le one_le_two)

end Orient
