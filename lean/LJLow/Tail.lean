import LJLow.Root

/-!
# Square integrals of decaying sums over a configuration

For a set `Y` of points with few close pairs, `∫_U (∑_{p ∈ Y} (1 + |x - p|)^{-4})² dx` is bounded by a
constant times `|U|` plus the number of close pairs.  No measurability of `Y` or finiteness is needed.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace LJ.Low

open LJ

/-- Cauchy–Schwarz for weighted sums, with a nonoptimal constant. -/
lemma cs_tsum {ι : Type*} (N d : ι → ℝ≥0∞) :
    (∑' v, N v * d v) ^ 2 ≤ 2 * ((∑' v, d v) * ∑' v, N v ^ 2 * d v) := by
  have h1 : (∑' v, N v * d v) ^ 2 = ∑' v, ∑' w, (N v * d v) * (N w * d w) := by
    rw [pow_two, ← ENNReal.tsum_mul_right]
    exact tsum_congr fun v => ENNReal.tsum_mul_left.symm
  have h2 : ∀ a b : ℝ≥0∞, a * b ≤ a ^ 2 + b ^ 2 := fun a b => by
    rcases le_total a b with h | h
    · exact (mul_le_mul_left h b).trans (by rw [← pow_two]; exact le_add_self)
    · exact (mul_le_mul_right h a).trans (by rw [← pow_two]; exact le_self_add)
  have h3 : ∀ v w, (N v * d v) * (N w * d w) ≤ d w * (N v ^ 2 * d v) + d v * (N w ^ 2 * d w) := by
    intro v w
    calc (N v * d v) * (N w * d w) = N v * N w * (d v * d w) := by ring
      _ ≤ (N v ^ 2 + N w ^ 2) * (d v * d w) := mul_le_mul_left (h2 _ _) _
      _ = _ := by ring
  rw [h1]
  refine (ENNReal.tsum_le_tsum fun v => ENNReal.tsum_le_tsum fun w => h3 v w).trans (le_of_eq ?_)
  have h4 : ∀ v, ∑' w, (d w * (N v ^ 2 * d v) + d v * (N w ^ 2 * d w)) =
      (∑' w, d w) * (N v ^ 2 * d v) + d v * ∑' w, N w ^ 2 * d w := fun v => by
    rw [ENNReal.tsum_add, ENNReal.tsum_mul_right, ENNReal.tsum_mul_left]
  rw [tsum_congr h4, ENNReal.tsum_add, ENNReal.tsum_mul_left, ENNReal.tsum_mul_right, two_mul]

/-- Counting in a fibre. -/
lemma count_sq {ι : Type*} [DecidableEq ι] (c : ι → Prop) [DecidablePred c] :
    (∑' p, if c p then (1 : ℝ≥0∞) else 0) ^ 2 ≤
      1 + 2 * ∑' p, ∑' q, if p ≠ q ∧ c p ∧ c q then (1 : ℝ≥0∞) else 0 := by
  set N := ∑' p, if c p then (1 : ℝ≥0∞) else 0 with hN
  set P := ∑' p, ∑' q, if p ≠ q ∧ c p ∧ c q then (1 : ℝ≥0∞) else 0 with hP
  have h1 : N ≤ 1 + P := by
    by_cases h : ∃ p, c p
    · obtain ⟨p, hp⟩ := h
      have h2 : N ≤ ∑' q, ((if q = p then (1 : ℝ≥0∞) else 0) +
          if p ≠ q ∧ c p ∧ c q then (1 : ℝ≥0∞) else 0) := by
        refine ENNReal.tsum_le_tsum fun q => ?_
        by_cases hq : c q
        · by_cases e : q = p
          · simp [e, hp]
          · simp [hq, hp, Ne.symm e]
        · simp [hq]
      refine h2.trans ?_
      rw [ENNReal.tsum_add, tsum_ite_eq]
      refine add_le_add le_rfl ?_
      exact ENNReal.le_tsum (f := fun p => ∑' q, if p ≠ q ∧ c p ∧ c q then (1 : ℝ≥0∞) else 0) p
    · push Not at h
      have : N = 0 := by rw [hN]; exact ENNReal.tsum_eq_zero.mpr fun p => by simp [h p]
      rw [this]; exact zero_le
  have h2 : N ^ 2 ≤ N + P := by
    have e : N ^ 2 = ∑' p, ∑' q, (if c p then (1 : ℝ≥0∞) else 0) * if c q then 1 else 0 := by
      rw [pow_two, hN, ← ENNReal.tsum_mul_right]
      exact tsum_congr fun p => ENNReal.tsum_mul_left.symm
    have e2 : ∀ p, ∑' q, (if c p then (1 : ℝ≥0∞) else 0) * (if c q then 1 else 0) ≤
        (if c p then (1 : ℝ≥0∞) else 0) + ∑' q, if p ≠ q ∧ c p ∧ c q then (1 : ℝ≥0∞) else 0 := by
      intro p
      have : (if c p then (1 : ℝ≥0∞) else 0) = ∑' q, if q = p then (if c p then 1 else 0) else 0 := by
        rw [tsum_ite_eq]
      rw [this, ← ENNReal.tsum_add]
      refine ENNReal.tsum_le_tsum fun q => ?_
      by_cases hp : c p <;> by_cases hq : c q <;> by_cases e : q = p <;>
        simp_all [eq_comm]
    rw [e]
    refine (ENNReal.tsum_le_tsum e2).trans ?_
    rw [ENNReal.tsum_add]
  calc N ^ 2 ≤ N + P := h2
    _ ≤ 1 + P + P := add_le_add h1 le_rfl
    _ = _ := by rw [two_mul, add_assoc]

/-- The total mass of the decay function. -/
lemma lintegral_dcy_lt : ∫⁻ x : Plane, ENNReal.ofReal (dcy 4 x) < ⊤ := by
  have h := (integrable_dcy3 0).lintegral_lt_top
  refine lt_of_le_of_lt (lintegral_mono fun x => ENNReal.ofReal_le_ofReal ?_) h
  rw [sub_zero]
  exact dcy_mono (by norm_num) x

theorem dcy_sq_int {ℓ : ℝ} (hℓ : 0 < ℓ) : ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ (Y : Set Plane) (P : ℝ≥0∞),
    (∀ T : Finset (Plane × Plane), (∀ q ∈ T, q.1 ∈ Y ∧ q.2 ∈ Y ∧ q.1 ≠ q.2 ∧
      ‖q.1 - q.2‖ ≤ 9 / 10 * ℓ) → (T.card : ℝ≥0∞) ≤ P) → ∀ U : Set Plane,
    ∫⁻ x in U, (∑' p : Y, ENNReal.ofReal (dcy 4 (x - p.1))) ^ 2 ≤ C * (volume U + P) := by
  classical
  set l := ℓ / 2 with hl
  have hl0 : 0 < l := by positivity
  choose π hπ using exists_near hl0
  obtain ⟨K, hK, hKb⟩ := exists_dcy_bound hl0 (r := 4) (by norm_num)
  set A : ℝ≥0∞ := ENNReal.ofReal ((1 + 2 / 3 * l) ^ (4 : ℝ)) with hA
  set I := ∫⁻ x : Plane, ENNReal.ofReal (dcy 4 x) with hI
  have hItop : I ≠ ⊤ := lintegral_dcy_lt.ne
  set d : ℤ × ℤ → Plane → ℝ≥0∞ := fun v x => ENNReal.ofReal (dcy 4 (x - triPoint l v)) with hd
  have hdm : ∀ v, Measurable (d v) := fun v =>
    ((continuous_dcy 4).comp (continuous_id.sub continuous_const)).measurable.ennreal_ofReal
  have hdI : ∀ v, ∫⁻ x, d v x = I := fun v =>
    lintegral_sub_right_eq_self (fun x : Plane => ENNReal.ofReal (dcy 4 x)) (triPoint l v)
  have hdK : ∀ x, ∑' v, d v x ≤ ENNReal.ofReal K := fun x => by
    rw [hd]
    dsimp only
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun v => (dcy_pos _ _).le)
      (summable_dcy hl0 (by norm_num) x)]
    exact ENNReal.ofReal_le_ofReal (hKb x)
  set K' := ENNReal.ofReal K with hK'
  refine ⟨A ^ 2 * (2 * (K' * (K' + 2 * I))), ?_, fun Y P hP U => ?_⟩
  · refine ENNReal.mul_ne_top (ENNReal.pow_ne_top ENNReal.ofReal_ne_top) (ENNReal.mul_ne_top
      (by norm_num) (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.add_ne_top.mpr
        ⟨ENNReal.ofReal_ne_top, ENNReal.mul_ne_top (by norm_num) hItop⟩)))
  set N : ℤ × ℤ → ℝ≥0∞ := fun v => ∑' p : Y, if π p.1 = v then (1 : ℝ≥0∞) else 0 with hN
  set R : ℤ × ℤ → ℝ≥0∞ := fun v => ∑' p : Y, ∑' q : Y,
    if p ≠ q ∧ π p.1 = v ∧ π q.1 = v then (1 : ℝ≥0∞) else 0 with hR
  have hNR : ∀ v, N v ^ 2 ≤ 1 + 2 * R v := fun v => count_sq fun p : Y => π p.1 = v
  -- the total number of close pairs
  have hRP : ∑' v, R v ≤ P := by
    have e1 : ∑' v, R v = ∑' p : Y, ∑' q : Y, if p ≠ q ∧ π p.1 = π q.1 then (1 : ℝ≥0∞) else 0 := by
      rw [hR, ENNReal.tsum_comm]
      refine tsum_congr fun p => ?_
      rw [ENNReal.tsum_comm]
      refine tsum_congr fun q => ?_
      rw [tsum_eq_single (π p.1) fun v hv => ite_eq_right fun h => hv h.2.1.symm]
      refine if_congr ⟨fun h => ⟨h.1, h.2.2.symm⟩, fun h => ⟨h.1, rfl, h.2.symm⟩⟩ rfl rfl
    rw [e1, ← ENNReal.tsum_prod (f := fun (p q : Y) =>
      if p ≠ q ∧ π p.1 = π q.1 then (1 : ℝ≥0∞) else 0), ENNReal.tsum_eq_iSup_sum]
    refine iSup_le fun T => ?_
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, mul_one]
    set T' := T.filter fun q : Y × Y => q.1 ≠ q.2 ∧ π q.1.1 = π q.2.1 with hT'
    have hinj : Function.Injective fun q : Y × Y => ((q.1.1, q.2.1) : Plane × Plane) :=
      fun q q' h => Prod.ext (Subtype.ext (congrArg Prod.fst h)) (Subtype.ext (congrArg Prod.snd h))
    rw [← Finset.card_image_of_injective T' hinj]
    refine hP _ fun q hq => ?_
    obtain ⟨q', hq', rfl⟩ := Finset.mem_image.mp hq
    obtain ⟨h1, h2⟩ := (Finset.mem_filter.mp hq').2
    refine ⟨q'.1.2, q'.2.2, fun h => h1 (Subtype.ext h), ?_⟩
    have h3 := hπ q'.1.1
    have h4 := hπ q'.2.1
    rw [← h2, norm_sub_rev] at h4
    have h5 := norm_sub_le_norm_sub_add_norm_sub q'.1.1 (triPoint l (π q'.1.1)) q'.2.1
    dsimp only
    rw [hl] at *
    linarith
  -- pointwise bound
  have hpt : ∀ x, (∑' p : Y, ENNReal.ofReal (dcy 4 (x - p.1))) ^ 2 ≤
      A ^ 2 * (2 * (K' * (K' + 2 * ∑' v, R v * d v x))) := by
    intro x
    have h1 : ∑' p : Y, ENNReal.ofReal (dcy 4 (x - p.1)) ≤ A * ∑' v, N v * d v x := by
      have e1 : ∑' v, N v * d v x = ∑' p : Y, d (π p.1) x := by
        have : ∀ v, N v * d v x = ∑' p : Y, (if π p.1 = v then (1 : ℝ≥0∞) else 0) * d v x :=
          fun v => ENNReal.tsum_mul_right.symm
        rw [tsum_congr this, ENNReal.tsum_comm]
        refine tsum_congr fun p => ?_
        rw [tsum_eq_single (π p.1) fun v hv => by rw [ite_eq_right (Ne.symm hv), zero_mul]]
        rw [ite_eq_left rfl, one_mul]
      rw [e1, ← ENNReal.tsum_mul_left]
      refine ENNReal.tsum_le_tsum fun p => ?_
      rw [hA, hd]
      dsimp only
      rw [← ENNReal.ofReal_mul (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      have h2 := dcy_shift (r := 4) (by norm_num) (triPoint l (π p.1) - p.1) (-(x - triPoint l (π p.1)))
      rw [dcy_neg, show triPoint l (π p.1) - p.1 - -(x - triPoint l (π p.1)) = x - p.1 by abel] at h2
      refine h2.trans (mul_le_mul_of_nonneg_right ?_ (dcy_pos _ _).le)
      refine Real.rpow_le_rpow (by positivity) ?_ (by norm_num)
      have := hπ p.1
      rw [norm_sub_rev] at this
      linarith
    have h2 : ∑' v, N v ^ 2 * d v x ≤ K' + 2 * ∑' v, R v * d v x := by
      calc ∑' v, N v ^ 2 * d v x ≤ ∑' v, (d v x + 2 * (R v * d v x)) :=
            ENNReal.tsum_le_tsum fun v => (mul_le_mul_left (hNR v) _).trans (le_of_eq (by ring))
        _ = ∑' v, d v x + 2 * ∑' v, R v * d v x := by rw [ENNReal.tsum_add, ENNReal.tsum_mul_left]
        _ ≤ _ := add_le_add (hdK x) le_rfl
    calc _ ≤ (A * ∑' v, N v * d v x) ^ 2 := pow_le_pow_left' h1 2
      _ = A ^ 2 * (∑' v, N v * d v x) ^ 2 := mul_pow _ _ _
      _ ≤ A ^ 2 * (2 * ((∑' v, d v x) * ∑' v, N v ^ 2 * d v x)) :=
          mul_le_mul_right (cs_tsum N fun v => d v x) _
      _ ≤ _ := mul_le_mul_right (mul_le_mul_right (mul_le_mul' (hdK x) h2) _) _
  have hm : Measurable fun x => ∑' v, R v * d v x := Measurable.tsum fun v =>
    (hdm v).const_mul _
  calc _ ≤ ∫⁻ x in U, A ^ 2 * (2 * (K' * (K' + 2 * ∑' v, R v * d v x))) := lintegral_mono fun x => hpt x
    _ = A ^ 2 * (2 * (K' * (K' * volume U + 2 * ∫⁻ x in U, ∑' v, R v * d v x))) := by
        rw [lintegral_const_mul' _ _ (ENNReal.pow_ne_top ENNReal.ofReal_ne_top),
          lintegral_const_mul' _ _ (by norm_num), lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
          lintegral_add_left measurable_const, lintegral_const_mul' _ _ (by norm_num), lintegral_const,
          Measure.restrict_apply_univ]
    _ ≤ A ^ 2 * (2 * (K' * (K' * volume U + 2 * (P * I)))) := by
        refine mul_le_mul_right (mul_le_mul_right (mul_le_mul_right (add_le_add le_rfl
          (mul_le_mul_right ?_ _)) _) _) _
        refine (setLIntegral_le_lintegral U _).trans ?_
        rw [lintegral_tsum fun v => ((hdm v).const_mul _).aemeasurable]
        calc ∑' v, ∫⁻ x, R v * d v x = ∑' v, R v * I := tsum_congr fun v => by
              rw [lintegral_const_mul _ (hdm v), hdI]
          _ = (∑' v, R v) * I := ENNReal.tsum_mul_right
          _ ≤ _ := mul_le_mul_left hRP _
    _ ≤ A ^ 2 * (2 * (K' * ((K' + 2 * I) * (volume U + P)))) := by
        refine mul_le_mul_right (mul_le_mul_right (mul_le_mul_right ?_ _) _) _
        calc K' * volume U + 2 * (P * I) ≤ (K' + 2 * I) * volume U + (K' + 2 * I) * P := by
              refine add_le_add (mul_le_mul_left le_self_add _) ?_
              rw [show 2 * (P * I) = 2 * I * P by ring]
              exact mul_le_mul_left le_add_self _
          _ = _ := (mul_add _ _ _).symm
    _ = _ := by ring

end LJ.Low
