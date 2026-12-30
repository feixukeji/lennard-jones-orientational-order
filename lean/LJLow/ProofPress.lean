import LJLow.Press

/-!
# Theorem 1.4: the pressure

Proof of `PressureWindow` and `PressureSlopes` in `LJLow/StatementPressure.lean`.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal Real

namespace LJ.Low

open LJ LowStatement Local

/-! ### Squares as containers -/

lemma widths_squareBox (L : ℝ) : Widths (squareBox L) (fun _ => 0) fun _ => L := fun z hz i => by
  have := hz i
  rw [zero_add]; exact this

lemma square_rim {L : ℝ} (hL : 0 < L) : ∃ J : Finset Plane, (J.card : ℝ) ≤ 6 * (L + L + 1) ∧ Rim (squareBox L) J := by
  have hv : volume (squareBox L) ≠ 0 := by rw [volume_squareBox hL.le]; exact (ENNReal.ofReal_pos.mpr (by positivity)).ne'
  exact convex_rim (isCompact_squareBox L) (convex_squareBox L)
    (interior_nonempty_of_volume (isCompact_squareBox L) (convex_squareBox L) hv) (widths_squareBox L) fun _ => hL.le

lemma perimeter_squareBox {L : ℝ} (hL : 0 < L) : μH[1] (frontier (squareBox L)) ≤ ENNReal.ofReal (4 * L) := by
  have h1 : frontier (squareBox L) ⊆ ⋃ i : Fin 2, (segment ℝ (pt i 0 0) (pt i 0 L) ∪ segment ℝ (pt i L 0) (pt i L L)) := by
    intro z hz
    have hzD : z ∈ squareBox L := by
      have := frontier_subset_closure hz
      rwa [(isCompact_squareBox L).isClosed.closure_eq] at this
    have h2 : ∃ i, z i = 0 ∨ z i = L := by
      by_contra hcon
      push Not at hcon
      refine hz.2 ?_
      have h3 : IsOpen {w : Plane | ∀ i, w i ∈ Ioo (0 : ℝ) L} := by
        have : {w : Plane | ∀ i, w i ∈ Ioo (0 : ℝ) L} = ⋂ i, {w : Plane | w i ∈ Ioo (0 : ℝ) L} := by ext w; simp
        rw [this]
        exact isOpen_iInter_of_finite fun i => isOpen_Ioo.preimage (PiLp.continuous_apply 2 _ i)
      have h4 : {w : Plane | ∀ i, w i ∈ Ioo (0 : ℝ) L} ⊆ squareBox L := fun w hw i => Ioo_subset_Icc_self (hw i)
      refine interior_maximal h4 h3 fun i => ?_
      exact ⟨lt_of_le_of_ne (hzD i).1 (hcon i).1.symm, lt_of_le_of_ne (hzD i).2 (hcon i).2⟩
    obtain ⟨i, hi⟩ := h2
    have h4 := hzD (1 - i)
    have key : ∀ c, z i = c → z ∈ segment ℝ (pt i c 0) (pt i c L) := fun c hc => by
      refine ⟨1 - z (1 - i) / L, z (1 - i) / L, ?_, div_nonneg h4.1 hL.le, by ring, ?_⟩
      · rw [sub_nonneg]; exact (div_le_one hL).mpr h4.2
      · ext j
        fin_cases i <;> fin_cases j <;> simp [pt] at hc ⊢ <;> [linarith; field_simp; field_simp; linarith]
    refine mem_iUnion.mpr ⟨i, hi.imp (key 0) (key L)⟩
  have h2 : ∀ (i : Fin 2) (c : ℝ), μH[1] (segment ℝ (pt i c 0) (pt i c L)) = ENNReal.ofReal L := fun i c => by
    rw [hausdorffMeasure_segment, edist_dist, dist_eq_norm]
    congr 1
    have h3 : ‖pt i c 0 - pt i c L‖ ^ 2 = L ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      fin_cases i <;> simp [pt]
    exact (pow_left_inj₀ (norm_nonneg _) hL.le two_ne_zero).mp h3
  refine (measure_mono h1).trans ((measure_iUnion_le _).trans ?_)
  rw [tsum_fintype, Fin.sum_univ_two]
  have h3 : ∀ i : Fin 2, μH[1] (segment ℝ (pt i 0 0) (pt i 0 L) ∪ segment ℝ (pt i L 0) (pt i L L)) ≤ ENNReal.ofReal (2 * L) := fun i => by
    refine (measure_union_le _ _).trans (le_of_eq ?_)
    rw [h2, h2, ← ENNReal.ofReal_add hL.le hL.le]; congr 1; ring
  refine (add_le_add (h3 0) (h3 1)).trans (le_of_eq ?_)
  rw [← ENNReal.ofReal_add (by positivity) (by positivity)]; congr 1; ring

lemma hardBox_square {ρ : ℝ} (hρ : 0 < ρ) {N : ℕ} (hN : 1 ≤ N) : HardBox ρ (4 / √ρ) N (squareBox √(N / ρ)) := by
  have hN1 : (0 : ℝ) < N := by exact_mod_cast hN
  have hL : 0 < √(N / ρ) := Real.sqrt_pos.mpr (by positivity)
  refine ⟨isCompact_squareBox _, convex_squareBox _, ?_, ?_⟩
  · rw [volume_squareBox hL.le, Real.sq_sqrt (by positivity)]
  · refine (perimeter_squareBox hL).trans (le_of_eq ?_)
    rw [Real.sqrt_div hN1.le]; congr 1; ring

/-! ### The bounds -/

section
variable {m n : ℝ} (hn : 2 < n) (hm : n < m)
include hn hm

lemma cfg_free : ∃ (P : SPair m n (Gen.spacing m n)) (c₀ : ℝ), 0 < c₀ ∧
    ∀ X : Finset Plane, IsCfg P c₀ X (EF m n X - X.card * Gen.e m n) := by
  have hℓ := Gen.spacing_pos hn hm
  obtain ⟨P, hP0, -⟩ := exists_good hn hm hℓ le_rfl
  obtain ⟨c₀, hc₀, h⟩ := isCfg_free hn hm P (hP0 rfl)
  refine ⟨P, c₀, hc₀, fun X => ?_⟩
  have h1 := h X.card (fun i => (X.equivFin.symm i).1) (Subtype.val_injective.comp X.equivFin.symm.injective)
  have h2 : range (fun i => (X.equivFin.symm i).1) = (X : Set Plane) := by
    ext z
    constructor
    · rintro ⟨i, rfl⟩; exact (X.equivFin.symm i).2
    · exact fun hz => ⟨X.equivFin ⟨z, hz⟩, by simp⟩
  have h3 : Gen.excess m n (fun i => (X.equivFin.symm i).1) = EF m n X - X.card * Gen.e m n := by
    unfold Gen.excess
    rw [← HF_energy hn hm, EF_HF, ← HF_comp m n X.equivFin.symm (Subtype.val : X → Plane)]; rfl
  rwa [h2, h3] at h1

/-- The weights in terms of `λ = β (μ - μ*)`. -/
lemma gW_eq {b μ : ℝ} (hb : 0 < b) (X : Finset Plane) :
    ENNReal.ofReal ((b ^ 60 * Real.exp (thL m n (Gen.spacing m n) + b ^ 60 * (μ - muStar m n (b ^ 60)))) ^ X.card) *
      ENNReal.ofReal (Real.exp (-(b ^ 60 * (EF m n X - X.card * Gen.e m n)))) = gW m n (b ^ 60) μ X := by
  have hℓ := Gen.spacing_pos hn hm
  obtain ⟨W, hW⟩ : ∃ W, W = b ^ 60 := ⟨_, rfl⟩
  have hW0 : 0 < W := by rw [hW]; exact pow_pos hb 60
  have e : harmConst m n (Gen.spacing m n) = thL m n (Gen.spacing m n) := by rw [harmConst_eq hn hm hℓ]; unfold thL; ring
  unfold gW muStar
  rw [← hW, e]
  have h1 : (W * Real.exp (thL m n (Gen.spacing m n) + W * (μ - (Gen.e m n + 1 / W * Real.log W + 1 / W * thL m n (Gen.spacing m n))))) ^
      X.card = Real.exp (X.card * (W * (μ - Gen.e m n))) := by
    have h2 : thL m n (Gen.spacing m n) + W * (μ - (Gen.e m n + 1 / W * Real.log W + 1 / W * thL m n (Gen.spacing m n))) =
        W * (μ - Gen.e m n) - Real.log W := by field_simp; ring
    rw [h2, Real.exp_sub, Real.exp_log hW0, mul_div_cancel₀ _ hW0.ne', ← Real.exp_nat_mul]
  rw [h1, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
  congr 2; ring

lemma pressure_le {K₀ η : ℝ} (hη : 0 < η) : ∃ b₁ : ℝ, 1 ≤ b₁ ∧ ∀ b, b₁ ≤ b → ∀ μ : ℝ,
    |b ^ 60 * (μ - muStar m n (b ^ 60))| ≤ K₀ →
      pressure m n (b ^ 60) μ ≤ (rhoGround m n * max (b ^ 60 * (μ - muStar m n (b ^ 60))) 0 + η) / b ^ 60 := by
  have hℓ := Gen.spacing_pos hn hm
  obtain ⟨P, c₀, hc₀, hP⟩ := cfg_free hn hm
  obtain ⟨b₁, hb₁, h⟩ := SPair.upper_cfg P hn hm hℓ (η := η) (K₀ := K₀) hc₀ hη
  refine ⟨b₁, by linarith, fun b hb μ hμ => ?_⟩
  have hb0 : 0 < b := by linarith
  have hlb : 0 ≤ Real.log b := Real.log_nonneg (by linarith)
  have hβ : 0 < b ^ 60 := pow_pos hb0 60
  obtain ⟨Lb, hLb⟩ : ∃ L : ℝ, L = 62 * (⌈2 * b ^ 2 / Gen.spacing m n⌉₊ : ℝ) ^ 2 * Real.log b := ⟨_, rfl⟩
  have hLb0 : 0 ≤ Lb := by rw [hLb]; positivity
  obtain ⟨Q, hQ⟩ : ∃ Q : ℕ, Q = (⌈2 * (3 / 2 * b ^ 2 + 1) / b ^ 2⌉₊ + 2) ^ 2 := ⟨_, rfl⟩
  set A := rhoGround m n * max (b ^ 60 * (μ - muStar m n (b ^ 60))) 0 + η with hA
  have h1 : ∀ L : ℝ, 0 < L → lX m n (b ^ 60) μ L ≤ L ^ 2 * A + Lb * (6 * (L + L + 1) * Q) := fun L hL => by
    have h2 := h b hb _ hμ (squareBox L) (isCompact_squareBox L).isBounded (isCompact_squareBox L).isClosed.measurableSet
      (fun X => EF m n X - X.card * Gen.e m n) fun X hX => ⟨X, inter_eq_left.mpr hX, hP X⟩
    simp only [gW_eq hn hm hb0] at h2
    rw [volume_squareBox hL.le, ENNReal.toReal_ofReal (by positivity)] at h2
    obtain ⟨J, hJ, hR⟩ := square_rim hL
    have h7 : (bsq (squareBox L) (b ^ 2) : ℝ) ≤ 6 * (L + L + 1) * Q := by
      have g1 : (bsq (squareBox L) (b ^ 2) : ℝ) ≤ J.card * Q := by rw [hQ]; exact_mod_cast bsq_rim (pow_pos hb0 2) _ J hR
      exact g1.trans (mul_le_mul_of_nonneg_right hJ (Nat.cast_nonneg _))
    have h8 : lX m n (b ^ 60) μ L ≤ L ^ 2 * A + Lb * bsq (squareBox L) (b ^ 2) := by
      refine (Real.log_le_iff_le_exp (by linarith [one_le_sqX hn hm hβ μ L])).mpr ?_
      rw [hLb]
      exact ENNReal.toReal_le_of_le_ofReal (Real.exp_pos _).le h2
    exact h8.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left h7 hLb0))
  have g1 : Tendsto (fun L : ℝ => 1 / L) atTop (𝓝 0) := by simpa using tendsto_inv_atTop_zero (𝕜 := ℝ)
  have h3 : Tendsto (fun L : ℝ => (A + Lb * Q * 6 * (2 * (1 / L) + (1 / L) ^ 2)) / b ^ 60) atTop (𝓝 (A / b ^ 60)) := by
    have := ((((g1.const_mul 2).add (g1.pow 2)).const_mul (Lb * Q * 6)).const_add A).div_const (b ^ 60)
    simpa using this
  refine le_of_tendsto_of_tendsto (pressure_tendsto hn hm hβ μ) h3 ?_
  filter_upwards [eventually_gt_atTop 0] with L hL
  rw [lX_eq hn hm hβ μ hL, mul_comm, ← div_div]
  refine div_le_div_of_nonneg_right ?_ hβ.le
  rw [div_le_iff₀ (by positivity)]
  refine (h1 L hL).trans (le_of_eq ?_)
  field_simp
  ring

lemma le_pressure {η : ℝ} (hη : 0 < η) : ∃ b₁ : ℝ, 1 ≤ b₁ ∧ ∀ b, b₁ ≤ b → ∀ μ : ℝ,
    rhoGround m n * (b ^ 60 * (μ - muStar m n (b ^ 60)) - η) / b ^ 60 ≤ pressure m n (b ^ 60) μ := by
  have hℓ := Gen.spacing_pos hn hm
  obtain ⟨P, -⟩ := exists_good hn hm hℓ le_rfl
  have hρ : 0 < rhoGround m n := by unfold rhoGround; positivity
  have hρℓ : √3 / 2 * Gen.spacing m n ^ 2 ≤ 1 / rhoGround m n := by unfold rhoGround; exact le_of_eq (by field_simp)
  obtain ⟨b₁, hb₁, h⟩ := le_hard_LZ hn hm hℓ P hρ (show 0 < 4 / √(rhoGround m n) by positivity) hρℓ hη
  refine ⟨b₁, hb₁, fun b hb μ => ?_⟩
  have hb0 : 0 < b := by linarith
  have hβ : 0 < b ^ 60 := pow_pos hb0 60
  have hside : Tendsto (fun N : ℕ => √((N : ℝ) / rhoGround m n)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop.atTop_div_const hρ)
  refine ge_of_tendsto ((pressure_tendsto hn hm hβ μ).comp hside) ?_
  filter_upwards [h b hb, eventually_ge_atTop 1] with N h1 hN
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  have hL : 0 < √((N : ℝ) / rhoGround m n) := Real.sqrt_pos.mpr (by positivity)
  have h2 := h1 _ (hardBox_square hρ hN)
  set D := squareBox √((N : ℝ) / rhoGround m n) with hD
  have hE := fun N => sq_ens hn hm hL N 0
  have hZ := (hE N).partition_pos hβ.le
  have h3 : Real.exp (b ^ 60 * μ * N) * partition (b ^ 60) D (N := N) (Gen.energy m n) ≤ grandPartition m n (b ^ 60) μ D :=
    (grand_eq hn hm hβ μ hE).1.le_tsum N fun j _ => mul_nonneg (Real.exp_pos _).le ((hE j).partition_pos hβ.le).le
  have h4 := Real.log_le_log (mul_pos (Real.exp_pos _) hZ) h3
  rw [Real.log_mul (Real.exp_pos _).ne' hZ.ne', Real.log_exp] at h4
  unfold LZ at h2
  have h5 : Gen.latEnergy m n (Gen.spacing m n) = Gen.e m n := rfl
  rw [h5] at h2
  have e : harmConst m n (Gen.spacing m n) = thL m n (Gen.spacing m n) := by rw [harmConst_eq hn hm hℓ]; unfold thL; ring
  have hlog : Real.log (b ^ 60) = 60 * Real.log b := by rw [Real.log_pow]; norm_num
  simp only [Function.comp_apply]
  rw [Real.sq_sqrt (by positivity)]
  have h6 : N * (b ^ 60 * (μ - muStar m n (b ^ 60)) - η) ≤ Real.log (grandPartition m n (b ^ 60) μ D) := by
    refine le_trans (le_of_eq_of_le ?_ (show b ^ 60 * μ * N - b ^ 60 * (N * Gen.e m n) - N * (60 * Real.log b) -
      N * thL m n (Gen.spacing m n) - η * N ≤ _ from by linarith)) h4
    unfold muStar
    rw [e, hlog]
    field_simp
    ring
  rw [div_le_div_iff₀ hβ (by positivity)]
  have h7 := mul_le_mul_of_nonneg_left h6 (show 0 ≤ b ^ 60 by positivity)
  calc rhoGround m n * (b ^ 60 * (μ - muStar m n (b ^ 60)) - η) * (b ^ 60 * (N / rhoGround m n)) =
      b ^ 60 * (N * (b ^ 60 * (μ - muStar m n (b ^ 60)) - η)) := by field_simp
    _ ≤ _ := h7
    _ = _ := mul_comm _ _

lemma pressure_nonneg {β : ℝ} (hβ : 0 < β) (μ : ℝ) : 0 ≤ pressure m n β μ := by
  refine ge_of_tendsto (pressure_tendsto hn hm hβ μ) ?_
  filter_upwards [eventually_gt_atTop 0] with L hL
  rw [lX_eq hn hm hβ μ hL]
  exact div_nonneg (lX_nonneg hn hm hβ μ L) (by positivity)

end

/-- **Theorem 1.4**, first part. -/
theorem pressureWindow : PressureWindow := fun m n K₀ η hn hm hK₀ hη => by
  have hρ : 0 < rhoGround m n := by have := Gen.spacing_pos hn hm; unfold rhoGround; positivity
  obtain ⟨b₁, hb₁, h1⟩ := pressure_le hn hm (K₀ := K₀) hη
  obtain ⟨b₂, hb₂, h2⟩ := le_pressure hn hm (η := η / rhoGround m n) (by positivity)
  have hmax : 1 ≤ max b₁ b₂ := hb₁.trans (le_max_left _ _)
  refine ⟨max b₁ b₂ ^ 60, by positivity, fun β hβ μ hμ => ?_⟩
  obtain ⟨b, hb, rfl, -⟩ := exists_b60 hmax hβ
  have hb0 : 0 < b := by linarith
  have hβ0 : 0 < b ^ 60 := pow_pos hb0 60
  obtain ⟨W, hW⟩ : ∃ W, W = b ^ 60 := ⟨_, rfl⟩
  have h3 := h1 b ((le_max_left _ _).trans hb) μ
  have h4 := h2 b ((le_max_right _ _).trans hb) μ
  have h5 := pressure_nonneg hn hm hβ0 μ
  rw [← hW] at hβ0 h3 h4 h5 hμ ⊢
  set d := μ - muStar m n W with hd
  have h6 : |W * d| ≤ K₀ := by
    rw [abs_mul, abs_of_pos hβ0]
    have := mul_le_mul_of_nonneg_left hμ hβ0.le
    calc W * |d| ≤ W * (K₀ * (1 / W)) := this
      _ = K₀ := by field_simp
  have h7 := h3 h6
  have h8 : max (W * d) 0 = W * max d 0 := by rw [mul_max_of_nonneg _ _ hβ0.le, mul_zero]
  rw [h8] at h7
  have h9 : (rhoGround m n * (W * max d 0) + η) / W = rhoGround m n * max d 0 + η * (1 / W) := by field_simp
  rw [h9] at h7
  have h10 : rhoGround m n * (W * d - η / rhoGround m n) / W = rhoGround m n * d - η * (1 / W) := by field_simp
  rw [h10] at h4
  have h11 : 0 < η * (1 / W) := by positivity
  rw [abs_le]
  constructor
  · rcases max_choice d 0 with h | h <;> rw [h]
    · linarith
    · linarith
  · linarith

/-- **Theorem 1.4**, second part. -/
theorem pressureSlopes : PressureSlopes := fun m n K₀ η ε hn hm hK₀ hη hε => by
  have hρ : 0 < rhoGround m n := by have := Gen.spacing_pos hn hm; unfold rhoGround; positivity
  obtain ⟨β₀, hβ₀, h⟩ := pressureWindow m n (K₀ + η) (ε * η / 4) hn hm (by positivity) (by positivity)
  refine ⟨β₀, hβ₀, fun β hβ => ?_⟩
  have hβ0 : 0 < β := by linarith
  have h1 := h β hβ
  have hc := pressure_convex hn hm hβ0
  obtain ⟨σ, hσ⟩ : ∃ σ, σ = 1 / β := ⟨_, rfl⟩
  have hσ0 : 0 < σ := by rw [hσ]; positivity
  rw [← hσ] at h1 ⊢
  set p := pressure m n β with hp
  set c := muStar m n β with hcd
  set ρ := rhoGround m n with hρd
  have hi : ∀ μ : ℝ, μ ∈ interior (univ : Set ℝ) := fun μ => by rw [interior_univ]; trivial
  -- the values of `p` near `c`
  have up : ∀ d : ℝ, |d| ≤ (K₀ + η) * σ → p (c + d) ≤ ρ * max d 0 + ε * η / 4 * σ := fun d hd => by
    have := (abs_le.mp (h1 (c + d) (by rwa [add_sub_cancel_left]))).2
    rw [add_sub_cancel_left] at this; linarith
  have lo : ∀ d : ℝ, |d| ≤ (K₀ + η) * σ → ρ * max d 0 - ε * η / 4 * σ ≤ p (c + d) := fun d hd => by
    have := (abs_le.mp (h1 (c + d) (by rwa [add_sub_cancel_left]))).1
    rw [add_sub_cancel_left] at this; linarith
  have hησ : 0 < η * σ := by positivity
  have hKσ : 0 < K₀ * σ := by positivity
  have hs : η * σ / 2 * ε = 2 * (ε * η / 4 * σ) := by ring
  have hleft : ∀ μ : ℝ, c + η * σ ≤ μ → ρ - ε ≤ derivWithin p (Iio μ) μ := fun μ hμ => by
    refine le_trans ?_ (hc.monotoneOn_leftDeriv (hi (c + η * σ)) (hi μ) hμ)
    refine le_trans ?_ (hc.slope_le_leftDeriv_of_mem_interior (x := c + η * σ / 2) (mem_univ _) (hi _) (by linarith))
    rw [slope_def_field, show c + η * σ - (c + η * σ / 2) = η * σ / 2 by ring, le_div_iff₀ (by positivity)]
    have a1 := up (η * σ / 2) (by rw [abs_of_pos (by positivity)]; linarith)
    have a2 := lo (η * σ) (by rw [abs_of_pos hησ]; linarith)
    rw [max_eq_left (by positivity)] at a1 a2
    linarith
  have hlr : ∀ μ : ℝ, derivWithin p (Iio μ) μ ≤ derivWithin p (Ioi μ) μ := fun μ => hc.leftDeriv_le_rightDeriv_of_mem_interior (hi μ)
  refine ⟨fun μ => ⟨hc.differentiableWithinAt_Ioi_of_mem_interior (hi μ), hc.differentiableWithinAt_Iio_of_mem_interior (hi μ)⟩,
    fun μ hμ => ?_, hleft, fun μ hμ hμ' => ?_⟩
  · refine (hc.monotoneOn_rightDeriv (hi μ) (hi (c - η * σ)) hμ).trans ?_
    refine (hc.rightDeriv_le_slope_of_mem_interior (y := c - η * σ / 2) (hi _) (mem_univ _) (by linarith)).trans ?_
    rw [slope_def_field, show c - η * σ / 2 - (c - η * σ) = η * σ / 2 by ring, div_le_iff₀ (by positivity)]
    have a1 := up (-(η * σ / 2)) (by rw [abs_neg, abs_of_pos (by positivity)]; linarith)
    have a2 := lo (-(η * σ)) (by rw [abs_neg, abs_of_pos hησ]; linarith)
    rw [max_eq_right (by linarith), mul_zero, ← sub_eq_add_neg] at a1 a2
    linarith
  · have hr : derivWithin p (Ioi μ) μ ≤ ρ + ε := by
      refine (hc.rightDeriv_le_slope_of_mem_interior (y := μ + η * σ / 2) (hi _) (mem_univ _) (by linarith)).trans ?_
      rw [slope_def_field, add_sub_cancel_left, div_le_iff₀ (by positivity)]
      have a1 := up (μ + η * σ / 2 - c) (by rw [abs_of_pos (by linarith)]; linarith)
      have a2 := lo (μ - c) (by rw [abs_of_pos (by linarith)]; linarith)
      rw [max_eq_left (by linarith), add_sub_cancel] at a1 a2
      linarith
    have h2 := hleft μ hμ
    have h3 := hlr μ
    exact ⟨abs_le.mpr ⟨by linarith, by linarith⟩, abs_le.mpr ⟨by linarith, by linarith⟩⟩

end LJ.Low