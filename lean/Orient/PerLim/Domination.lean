import Orient.PerLim.Counts

/-! A local domination estimate allowing up to `N` extra points per cell
in the exterior field. This includes all images of the inserted points. -/
noncomputable section
open MeasureTheory Set Filter Topology LJ LJ.Local LJ.Exp
open scoped ENNReal
namespace Orient.PerLim
variable {m n β μ : ℝ} {Q : ℕ → Measure Config}

lemma energy_lower (hn : 2 < n) (hm : n < m) (j : ℕ) {A : ℝ} (hA : 0 ≤ A) :
    ∃ C : ℝ, 0 < C ∧ ∀ {N : ℕ} {x : Fin N → Plane}, Function.Injective x →
      (∀ i, x i ∈ Exp.box j) → A * (N : ℝ)^2 - C * N ≤ Gen.energy m n x := by
  obtain ⟨c,D,hc,hD,he⟩ := super_global hn hm
  obtain ⟨B,hB,hq⟩ := sq_le_pow hc (C₁ := A * (boxR j).card)
    (p := 1 + m/2) (by positivity) (by linarith)
  refine ⟨B+D,by positivity,fun {N x} hi hx => ?_⟩
  have hR : ∀ i, idx (x i) ∈ boxR j := fun i => mem_box.mp (hx i)
  have h1 := sq_sum_le_card_mul_sum_sq (s := boxR j) (f := fun r => (num x r : ℝ))
  rw [sum_num hR] at h1
  have h2 := Finset.sum_le_sum fun r (_ : r ∈ boxR j) => hq (num x r)
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum, sum_num hR] at h2
  linarith [he N x hi (boxR j) hR, mul_le_mul_of_nonneg_left h1 hA]

lemma ham_lower (hn : 2 < n) (hm : n < m) (μ : ℝ) (j : ℕ) :
    ∃ B C : ℝ, 0 < B ∧ 0 < C ∧
    ∀ {N : ℕ} {x : Fin N → Plane}, Function.Injective x → (∀ i, x i ∈ Exp.box j) →
    ∀ {ξ : Config} {t : ℝ≥0∞}, t ≠ ⊤ → Tf n ξ 0 ≤ t + kap n * N →
      -(C + B * t.toReal ^ 2) ≤ ham m n μ ξ x := by
  obtain ⟨D,hD,hV,_⟩ := V_bounds hn hm
  let B := D * (5 ^ n * (1 + 2 * (j : ℝ)) ^ n)
  have hB : 0 < B := by unfold B; positivity
  obtain ⟨C,hC,he⟩ := energy_lower hn hm j
    (A := B * (kap n).toReal + 2) (by positivity)
  refine ⟨B^2,(C+μ)^2+1,by positivity,by positivity,fun {N x} hi hx {ξ t} ht hξ => ?_⟩
  have kt := kap_ne_top hn
  have ht' := ENNReal.add_ne_top.mpr ⟨ht,ENNReal.mul_ne_top kt (ENNReal.natCast_ne_top N)⟩
  have h (i) : -(B * (t.toReal + (kap n).toReal * N)) ≤ wx m n ξ (x i) := by
    have hle := (nb_box_le (by linarith : 0 ≤ n) ξ (hx i)).trans (mul_le_mul_right hξ _)
    have hnt := ENNReal.mul_ne_top
      (ENNReal.ofReal_ne_top (r := 5 ^ n * (1 + 2 * (j : ℝ)) ^ n)) ht'
    refine le_trans ?_ (Exp.inter_ge hn hm hV (ne_top_of_le_ne_top hnt hle))
    have h1 := ENNReal.toReal_mono hnt hle
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity),
      ENNReal.toReal_add ht (ENNReal.mul_ne_top kt (ENNReal.natCast_ne_top N)),
      ENNReal.toReal_mul, ENNReal.toReal_natCast] at h1
    unfold B
    rw [mul_assoc]
    exact neg_le_neg (mul_le_mul_of_nonneg_left h1 hD.le)
  have h1 := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => h i
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at h1
  unfold ham
  nlinarith [he hi hx,sq_nonneg ((N : ℝ) - (C+μ)),sq_nonneg ((N : ℝ) - B*t.toReal),
    sq_nonneg (B*t.toReal),sq_nonneg (C+μ),sq_nonneg (N : ℝ)]

theorem domination_of_refill (hn : 2 < n) (hm : n < m) (hb : 0 < β)
    (ht : Tails n Q) (hr : ∀ j i, j ≤ i → Refill m n β μ (box j) 0 (Q i))
    (j : ℕ) : ∃ C : ℝ, 0 < C ∧ ∀ i, j ≤ i → ∀ A : Set Config, MeasurableSet A →
      Q i (ib j ⁻¹' A) ≤ ENNReal.ofReal C * mQ (box j) A := by
  obtain ⟨B,C,hB,hC,h⟩ := ham_lower hn hm μ j
  obtain ⟨D,hD,hE⟩ := ht.exp (β * B) (by positivity)
  refine ⟨Real.exp (β * C) * D, by positivity, fun i hji A hA => ?_⟩
  let G := fun S => ENNReal.ofReal (Real.exp (β * C)) *
    ENNReal.ofReal (Real.exp (β * B * (Tf n S 0).toReal^2))
  have mg : Measurable G := (((((measurable_Tf n 0).ennreal_toReal.pow_const 2).const_mul
    (β * B)).exp.ennreal_ofReal).const_mul _)
  have mf : Measurable ((ib j ⁻¹' A).indicator (1 : Config → ℝ≥0∞)) :=
    measurable_one.indicator (measurable_ib j hA)
  rw [← lintegral_indicator_one (measurable_ib j hA)]
  refine le_trans (hr j i hji _ (fun S => G S * mQ (box j) A) mf (mg.mul_const _) ?_) ?_
  case refine_2 =>
    rw [lintegral_mul_const _ mg]
    unfold G
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,ENNReal.ofReal_mul (Real.exp_pos _).le]
    exact mul_le_mul_left (mul_le_mul_right (hE i 0) _) _
  intro S put w F
  refine le_trans ?_ (F.lower (mg.mul_const (mQ (box j) A)))
  change _ ≤ G S * mQ (box j) A
  rw [← lintegral_indicator_one hA, ← lintegral_const_mul _ (measurable_one.indicator hA)]
  refine lintegral_mQ_mono (measurableSet_box j) (F.mw.mul (mf.comp F.mp))
    ((measurable_one.indicator hA).const_mul _) fun N x hi hx => ?_
  have he : ib j (put (cf x)) = cf x := (F.insert hi hx).2.1
  have ha : put (cf x) ∈ ib j ⁻¹' A ↔ cf x ∈ A := by rw [mem_preimage,he]
  have h1 := h hi hx (ξ := S) (F.tf 0) le_self_add
  have h2 := h hi hx (F.tf 0) ((Tf_mono n (S := (put (cf x)).out (box j)) sdiff_subset 0).trans
    (F.tf_le hi hx 0))
  refine mul_le_mul' ?_ (le_of_eq ?_)
  · unfold G
    rw [(F.insert hi hx).2.2.2.2,← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
    refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_)
    linarith [mul_le_mul_of_nonneg_left h1 hb.le, mul_le_mul_of_nonneg_left h2 hb.le]
  · by_cases h : cf x ∈ A
    · rw [indicator_of_mem (ha.mpr h),indicator_of_mem h]; rfl
    · rw [indicator_of_notMem (mt ha.mp h),indicator_of_notMem h]

end Orient.PerLim
