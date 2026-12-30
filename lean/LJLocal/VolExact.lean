import LJLocal.VolNum
import LJLocal.VolSector

/-!
# Lemma 9.2 with the constants of the paper

`VolSetup.volume_le`: for `u ≥ 2·10¹⁰`,
`∫_{Λ^N} e^{-uδ} ≤ (M · 2ν⁶ · 1.545/(2u))^N`, `ν = 49 + n_F`, with the additional factor
`1.5 u^{3/2}` if a component without exit is possible (periodic case).
-/

open MeasureTheory Set
open scoped Real ENNReal

namespace LJ.Local

open LJ

variable {N : ℕ}

namespace VolSetup

variable (s : VolSetup N)

/-- One sector. -/
theorem piece_le {u : ℝ} (hu : 2e10 ≤ u) (c : Fin N → ℤ × ℤ) (H : Finset (Fin N))
    (ν : Fin N → Fin 6 → s.La) :
    ∫⁻ x in s.sec c H ν, ENNReal.ofReal (Real.exp (-u * s.δ x)) ≤
      ENNReal.ofReal (VV2 u ^ N * (1.5 * u ^ (3 / 2 : ℝ)) ^ s.ex) := by
  classical
  rcases (s.sec c H ν).eq_empty_or_nonempty with hempty | ⟨x0, hx0⟩
  · rw [hempty, Measure.restrict_empty, lintegral_zero_measure]; exact zero_le
  have hu0 : 0 < u := by norm_num at hu; linarith
  have hk : 0 < kap1 := by unfold kap1; norm_num
  have hK : 0 < K1c := by unfold K1c; norm_num
  set γ : ℝ := u * kap1 / 2 with hγd
  have hγ : 0 < γ := by positivity
  set B := Finset.univ \ H with hB
  obtain ⟨L, hL, hall, hc0, hc1⟩ := exists_order (wheels hx0) s.ex
    (fun S hS hne => s.exits x0 hx0.1 hx0.2.1 H ν hx0.2.2.2.2 S hS hne)
  have hbdy := card_bdy_le hx0
  rw [← hB] at hc0 hbdy
  -- pointwise bound
  have hpt : ∀ x ∈ s.sec c H ν, ENNReal.ofReal (Real.exp (-u * s.δ x)) ≤
      ENNReal.ofReal (Real.exp (-(u / (2 * K1c) * B.card))) *
        (L.map fun e => s.gW c γ e x).prod := by
    intro x hx
    rw [s.prod_gW L (s.gW_eq hL hx), ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
    refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_)
    have h1 : kap1 * (L.map fun e => gQ e x).sum ≤ s.δ x :=
      s.v1 x hx.1 hx.2.1 L (hL.mono (fun p q h => ⟨h.1, h.2 x hx⟩) fun _ _ _ => trivial)
    have h2 : (B.card : ℝ) ≤ K1c * s.δ x := by
      refine le_trans (Nat.cast_le.mpr (Finset.card_le_card fun i hi => ?_))
        (s.v2 x hx.1 hx.2.1)
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun h =>
        (Finset.mem_sdiff.mp hi).2 ((hx.2.2.2.1 i).mpr h)⟩
    have h3 : u / (2 * K1c) * B.card ≤ u / 2 * s.δ x := by
      have := mul_le_mul_of_nonneg_left h2 (show 0 ≤ u / (2 * K1c) by positivity)
      refine this.trans (le_of_eq ?_)
      field_simp
    have h4 : γ * (L.map fun e => gQ e x).sum ≤ u / 2 * s.δ x := by
      have := mul_le_mul_of_nonneg_left h1 (show 0 ≤ u / 2 by positivity)
      refine le_trans (le_of_eq ?_) this
      rw [hγd]; ring
    linarith
  -- integration
  have hPm : Measurable fun x => (L.map fun e => s.gW c γ e x).prod :=
    measurable_prodL _ (s.measurable_gW c γ) L
  have hfm : Measurable fun x : Fin N → Plane => ENNReal.ofReal (Real.exp (-u * s.δ x)) :=
    (Real.measurable_exp.comp (s.δ_meas.const_mul (-u))).ennreal_ofReal
  have h1 : ∫⁻ x in s.sec c H ν, ENNReal.ofReal (Real.exp (-u * s.δ x)) ≤
      ∫⁻ x, ENNReal.ofReal (Real.exp (-(u / (2 * K1c) * B.card))) *
        (L.map fun e => s.gW c γ e x).prod := by
    have hmeas := hPm.const_mul (ENNReal.ofReal (Real.exp (-(u / (2 * K1c) * B.card))))
    refine le_trans (lintegral_mono_ae ?_) (setLIntegral_le_lintegral (s.sec c H ν) _)
    exact (ae_restrict_iff (measurableSet_le hfm hmeas)).mpr (ae_of_all _ hpt)
  have h2 := hL.lintegral_le hall (s.gW c γ) (s.measurable_gW c γ) (s.gW_dep c γ) _
    (fun e he x => s.lintegral_gW c hγ e (hL.not_self e he) x)
  rw [prod_cW _ _ _ L fun e he => (hL.good e he).length_le] at h2
  rw [lintegral_const_mul _ hPm] at h1
  refine h1.trans ((mul_le_mul_right h2 _).trans ?_)
  have hpi := Real.pi_pos
  have ha := aLJ_pos
  have k0 : 0 ≤ (aLJ ^ 2 / 4) ^ nk 0 L := by positivity
  have k1 : 0 ≤ (π * aLJ ^ 2 * √(π / γ)) ^ nk 1 L := by positivity
  rw [← ENNReal.ofReal_pow (show 0 ≤ aLJ ^ 2 / 4 by positivity),
    ← ENNReal.ofReal_pow (show 0 ≤ π * aLJ ^ 2 * √(π / γ) by positivity),
    ← ENNReal.ofReal_pow (show 0 ≤ 2 * π * aLJ ^ 2 / (3.394 * γ) by positivity),
    ← ENNReal.ofReal_mul k0, ← ENNReal.ofReal_mul (mul_nonneg k0 k1),
    ← ENNReal.ofReal_mul (Real.exp_pos _).le]
  refine ENNReal.ofReal_le_ofReal ?_
  -- the estimate for real numbers
  have hV := VV2_pos hu0
  set R0 := 0.318 * u with hR0
  set R1 := 4.62 * √u with hR1
  have r0 : 1 ≤ R0 := one_le_R0 hu
  have r1 : 1 ≤ R1 := one_le_R1 hu
  have b0 : (aLJ ^ 2 / 4) ^ nk 0 L ≤ (VV2 u * R0) ^ nk 0 L :=
    pow_le_pow_left₀ (by positivity) (cell_le hu0) _
  have b1 : (π * aLJ ^ 2 * √(π / γ)) ^ nk 1 L ≤ (VV2 u * R1) ^ nk 1 L :=
    pow_le_pow_left₀ (show 0 ≤ π * aLJ ^ 2 * √(π / γ) by positivity) (VV1_le hu0) _
  have hlen := hL.length_eq hall
  have b2 : (aLJ ^ 2 / 4) ^ nk 0 L * (π * aLJ ^ 2 * √(π / γ)) ^ nk 1 L *
      (2 * π * aLJ ^ 2 / (3.394 * γ)) ^ nk 2 L ≤ VV2 u ^ N * (R0 ^ nk 0 L * R1 ^ nk 1 L) := by
    calc _ ≤ (VV2 u * R0) ^ nk 0 L * (VV2 u * R1) ^ nk 1 L * VV2 u ^ nk 2 L :=
          mul_le_mul_of_nonneg_right (mul_le_mul b0 b1 (by positivity) (by positivity))
            (by positivity)
      _ = VV2 u ^ (nk 0 L + nk 1 L + nk 2 L) * (R0 ^ nk 0 L * R1 ^ nk 1 L) := by
          rw [mul_pow, mul_pow, pow_add, pow_add]; ring
      _ = _ := by rw [hlen]
  have b3 : R0 ^ nk 0 L ≤ (R0 ^ 7) ^ B.card * R0 ^ s.ex := by
    rw [← pow_mul, ← pow_add]
    exact pow_le_pow_right₀ r0 (by omega)
  have b4 : R1 ^ nk 1 L ≤ (R1 ^ 6) ^ B.card * R1 ^ s.ex := by
    rw [← pow_mul, ← pow_add]
    exact pow_le_pow_right₀ r1 (by omega)
  have b5 := mul_le_mul b3 b4 (by positivity) (by positivity)
  have b6 : Real.exp (-(u / (2 * K1c) * B.card)) = Real.exp (-(u / (2 * K1c))) ^ B.card := by
    rw [← Real.exp_nat_mul]; congr 1; ring
  have b7 : (R0 ^ 7 * R1 ^ 6 * Real.exp (-(u / (2 * K1c)))) ^ B.card ≤ 1 :=
    pow_le_one₀ (by positivity) (bad_le hu)
  have b8 : (R0 * R1) ^ s.ex ≤ (1.5 * u ^ (3 / 2 : ℝ)) ^ s.ex :=
    pow_le_pow_left₀ (by positivity) (R0_mul_R1 hu0) _
  rw [b6]
  calc _ ≤ Real.exp (-(u / (2 * K1c))) ^ B.card * (VV2 u ^ N *
        ((R0 ^ 7) ^ B.card * R0 ^ s.ex * ((R1 ^ 6) ^ B.card * R1 ^ s.ex))) :=
        mul_le_mul_of_nonneg_left (b2.trans (mul_le_mul_of_nonneg_left b5 (by positivity)))
          (by positivity)
    _ = VV2 u ^ N * (R0 * R1) ^ s.ex *
        (R0 ^ 7 * R1 ^ 6 * Real.exp (-(u / (2 * K1c)))) ^ B.card := by
        simp only [mul_pow]; ring
    _ ≤ VV2 u ^ N * (R0 * R1) ^ s.ex * 1 := mul_le_mul_of_nonneg_left b7 (by positivity)
    _ ≤ _ := by
        rw [mul_one]; exact mul_le_mul_of_nonneg_left b8 (by positivity)

/-- Lemma 9.2 at spacing `a`. -/
theorem volume_le {u : ℝ} (hu : 2e10 ≤ u) :
    ∫⁻ x in Set.univ.pi (fun _ : Fin N => s.Λ), ENNReal.ofReal (Real.exp (-u * s.δ x)) ≤
      ENNReal.ofReal ((s.M.card * (2 * (49 + s.nF : ℝ) ^ 6 * (1.545 / (2 * u)))) ^ N *
        (1.5 * u ^ (3 / 2 : ℝ)) ^ s.ex) := by
  classical
  have hu0 : 0 < u := by norm_num at hu; linarith
  set base : Finset ((Fin N → s.M) × Finset (Fin N)) :=
    Finset.univ.filter fun cH => ∃ x, s.Real1 (fun i => (cH.1 i).1) cH.2 x with hbase
  set fib : (Fin N → s.M) × Finset (Fin N) → Finset (Fin N → Fin 6 → s.La) := fun cH =>
    Fintype.piFinset fun i => Fintype.piFinset fun _ : Fin 6 =>
      if i ∈ cH.2 then s.cands (fun i => (cH.1 i).1) i else {bL s.Γ s.F i} with hfib
  set T := base.sigma fib with hT
  set S : (Σ _ : (Fin N → s.M) × Finset (Fin N), Fin N → Fin 6 → s.La) → Set (Fin N → Plane) :=
    fun d => s.sec (fun i => (d.1.1 i).1) d.1.2 d.2 with hS
  set w : ℝ := 49 + s.nF with hw
  have hw3 : 3 ≤ w := by
    have : (0 : ℝ) ≤ s.nF := Nat.cast_nonneg _
    linarith
  -- number of sectors
  have hTcard : (T.card : ℝ) ≤ ((s.M.card : ℝ) * (2 * w ^ 6)) ^ N := by
    have hfibc : ∀ cH ∈ base, ((fib cH).card : ℝ) ≤ (w ^ 6) ^ N := by
      intro cH hcH
      obtain ⟨c, H⟩ := cH
      obtain ⟨x, hx⟩ := (Finset.mem_filter.mp hcH).2
      have hcard : (fib (c, H)).card =
          ∏ i ∈ H, (s.cands (fun i => (c i).1) i).card ^ 6 := by
        simp only [hfib, Fintype.card_piFinset, Finset.prod_const, Finset.card_univ,
          Fintype.card_fin]
        rw [← Finset.prod_subset (Finset.subset_univ H)]
        · exact Finset.prod_congr rfl fun i hi => by rw [if_pos hi]
        · intro i _ hi
          rw [if_neg hi, Finset.card_singleton, one_pow]
      have hsum := s.sum_cands_le hx
      have h1 := prod_le_pow H (fun i => (s.cands (fun i => (c i).1) i).card) hw3 (N := N)
        ((Finset.card_le_univ H).trans (by rw [Fintype.card_fin])) (by
          rw [hw]; exact_mod_cast hsum)
      rw [hcard]
      push_cast
      rw [Finset.prod_pow, ← pow_mul, mul_comm 6 N, pow_mul]
      exact pow_le_pow_left₀ (Finset.prod_nonneg fun _ _ => Nat.cast_nonneg _) h1 6
    have hbasec : (base.card : ℝ) ≤ (s.M.card : ℝ) ^ N * 2 ^ N := by
      have h1 : base.card ≤ Fintype.card ((Fin N → s.M) × Finset (Fin N)) := Finset.card_le_univ _
      rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_finset, Fintype.card_coe,
        Fintype.card_fin] at h1
      exact_mod_cast h1
    have h2 : (T.card : ℝ) = ∑ cH ∈ base, ((fib cH).card : ℝ) := by
      rw [hT, Finset.card_sigma]
      push_cast
      rfl
    rw [h2]
    refine (Finset.sum_le_sum hfibc).trans ?_
    rw [Finset.sum_const, nsmul_eq_mul]
    refine (mul_le_mul_of_nonneg_right hbasec (by positivity)).trans (le_of_eq ?_)
    rw [← mul_pow, ← mul_pow, mul_assoc]
  -- the sectors cover
  have hcover : Set.univ.pi (fun _ : Fin N => s.Λ) ⊆ (⋃ d : T, S d.1) ∪ {x | ¬ s.ok x} := by
    intro x hx
    by_cases hok : s.ok x
    swap
    · exact Or.inr hok
    refine Or.inl (Set.mem_iUnion.mpr ?_)
    have hxΛ : ∀ i, x i ∈ s.Λ := fun i => hx i (Set.mem_univ _)
    set c : Fin N → s.M := fun i => ⟨s.cell (x i), s.cell_mem _ (hxΛ i)⟩ with hc
    set H := Finset.univ.filter fun i => Hexagonal (1 / 50) (pts s.Γ s.F x) (bL s.Γ s.F i) with hH
    have hHm : ∀ i, i ∈ H ↔ Hexagonal (1 / 50) (pts s.Γ s.F x) (bL s.Γ s.F i) :=
      fun i => by simp [hH]
    have hlab : ∀ i, ∃ ν : Fin 6 → s.La,
        (i ∈ H → HexAt (1 / 50) (pts s.Γ s.F x) (bL s.Γ s.F i) ν) ∧
        (i ∉ H → ν = fun _ => bL s.Γ s.F i) := by
      intro i
      by_cases hi : i ∈ H
      · obtain ⟨ν, h⟩ := (hHm i).mp hi
        exact ⟨ν, fun _ => h, fun h' => absurd hi h'⟩
      · exact ⟨fun _ => bL s.Γ s.F i, fun h => absurd h hi, fun _ => rfl⟩
    choose ν hν1 hν2 using hlab
    have hreal : s.Real1 (fun i => (c i).1) H x :=
      ⟨hxΛ, fun _ => rfl, fun i hi => (hHm i).mp hi⟩
    have hmem : (⟨(c, H), ν⟩ : Σ _ : (Fin N → s.M) × Finset (Fin N), Fin N → Fin 6 → s.La) ∈ T := by
      rw [hT, Finset.mem_sigma]
      refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, x, hreal⟩, ?_⟩
      rw [hfib]
      refine Fintype.mem_piFinset.mpr fun i => Fintype.mem_piFinset.mpr fun k => ?_
      dsimp only
      split
      · rename_i hi
        exact s.mem_cands hreal hi (hν1 i hi) k
      · rename_i hi
        rw [hν2 i hi]; exact Finset.mem_singleton_self _
    exact ⟨⟨_, hmem⟩, hok, hxΛ, fun _ => rfl, hHm, hν1⟩
  -- conclusion
  have h1 : ∫⁻ x in Set.univ.pi (fun _ : Fin N => s.Λ), ENNReal.ofReal (Real.exp (-u * s.δ x)) ≤
      ∑ d ∈ T, ∫⁻ x in S d, ENNReal.ofReal (Real.exp (-u * s.δ x)) := by
    refine (lintegral_mono_set hcover).trans ((lintegral_union_le _ _ _).trans ?_)
    rw [setLIntegral_measure_zero _ _ s.ok_ae, add_zero]
    refine (lintegral_iUnion_le _ _).trans (le_of_eq ?_)
    rw [tsum_fintype]
    exact Finset.sum_coe_sort T
      (fun d => ∫⁻ x in S d, ENNReal.ofReal (Real.exp (-u * s.δ x)))
  refine h1.trans ((Finset.sum_le_sum fun d _ => s.piece_le hu _ _ _).trans ?_)
  rw [Finset.sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul
    (Nat.cast_nonneg _)]
  refine ENNReal.ofReal_le_ofReal ?_
  have hV := VV2_pos hu0
  have hE : 0 ≤ (1.5 * u ^ (3 / 2 : ℝ)) ^ s.ex := by positivity
  rw [← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ hE
  refine (mul_le_mul hTcard (pow_le_pow_left₀ hV.le (VV2_le hu0) N) (by positivity)
    (by positivity)).trans (le_of_eq ?_)
  rw [← mul_pow]
  congr 1
  ring

end VolSetup

end LJ.Local
