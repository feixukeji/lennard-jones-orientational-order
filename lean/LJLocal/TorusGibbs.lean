import LJLocal.TorusVolume
import LJLocal.Temperature

/-!
# Positive temperature with periodic boundary conditions
-/

open MeasureTheory Filter Topology
open scoped Real ENNReal

namespace LJ.Local

open LJ

/-- Measurability of the qualification event for a continuous family of countable
configurations. -/
lemma measurableSet_good_of (R ε : ℝ) {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    [BorelSpace X] {ι : Type} [Countable ι] (Y : X → ι → Plane)
    (hY : ∀ j, Continuous fun x => Y x j) (i : ι) :
    MeasurableSet {x : X | Good R ε (Y x) i} := by
  classical
  have ha := aLJ_pos
  set P : Set (ℤ × ℤ) := {p | ‖ev p‖ ≤ R + aLJ} with hP
  have hPfin : P.Finite := by
    refine Set.Finite.subset ((Set.finite_Icc (-⌈2 * (R + aLJ) / aLJ⌉) ⌈2 * (R + aLJ) / aLJ⌉).prod
      (Set.finite_Icc (-⌈2 * (R + aLJ) / aLJ⌉) ⌈2 * (R + aLJ) / aLJ⌉)) (fun p hp => ?_)
    have hp' : ‖ev p‖ ≤ R + aLJ := hp
    have h1 : aLJ ^ 2 * (((p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2) / 2) ≤ (R + aLJ) ^ 2 := by
      have h2 := pow_le_pow_left₀ (norm_nonneg _) hp' 2
      rw [norm_ev_sq] at h2
      exact (mul_le_mul_of_nonneg_left (hexNat_ge_half p) (sq_nonneg _)).trans h2
    have hR : 0 ≤ R + aLJ := (norm_nonneg _).trans hp'
    have key : ∀ z : ℤ, aLJ ^ 2 * ((z : ℝ) ^ 2 / 2) ≤ (R + aLJ) ^ 2 →
        z ∈ Set.Icc (-⌈2 * (R + aLJ) / aLJ⌉) ⌈2 * (R + aLJ) / aLJ⌉ := by
      intro z hz
      have h3 : |(z : ℝ)| ≤ 2 * (R + aLJ) / aLJ := by
        rw [le_div_iff₀ ha]
        refine (pow_le_pow_iff_left₀ (by positivity) (by positivity) two_ne_zero).mp ?_
        rw [mul_pow, sq_abs]
        nlinarith [sq_nonneg (R + aLJ)]
      have h4 := h3.trans (Int.le_ceil _)
      have h5 : |z| ≤ ⌈2 * (R + aLJ) / aLJ⌉ := by exact_mod_cast h4
      exact abs_le.mp h5
    have h6 := mul_nonneg (sq_nonneg aLJ) (sq_nonneg (p.1 : ℝ))
    have h7 := mul_nonneg (sq_nonneg aLJ) (sq_nonneg (p.2 : ℝ))
    exact ⟨key _ (by linarith), key _ (by linarith)⟩
  have : Fintype P := hPfin.fintype
  set O : Set (Plane →L[ℝ] Plane) := {T | ∀ z, ‖T z‖ = ‖z‖} with hO
  have hOc : IsCompact O := by
    refine Metric.isCompact_of_isClosed_isBounded ?_ ?_
    · have : O = ⋂ z : Plane, {T : Plane →L[ℝ] Plane | ‖T z‖ = ‖z‖} := by
        ext T; simp [hO]
      rw [this]
      exact isClosed_iInter fun z => isClosed_eq
        ((ContinuousLinearMap.apply ℝ Plane z).continuous.norm) continuous_const
    · refine (Metric.isBounded_closedBall (x := (0 : Plane →L[ℝ] Plane)) (r := 1)).subset
        (fun T hT => ?_)
      rw [mem_closedBall_zero_iff]
      refine T.opNorm_le_bound zero_le_one (fun z => ?_)
      rw [hT z, one_mul]
  have : CompactSpace O := isCompact_iff_compactSpace.mp hOc
  set Cl : (P → ι) → Set X := fun pm =>
    {x | ∃ T : O, ∀ p : P, ‖Y x (pm p) - Y x i - (T : Plane →L[ℝ] Plane) (ev p.1)‖ ≤
      min ε (aLJ / 4)} with hCl
  set Op : (P → ι) → Set X := fun pm =>
    {x | ∀ j, ‖Y x j - Y x i‖ ≤ R → ∃ p : P, pm p = j} with hOp
  have hClc : ∀ pm, IsClosed (Cl pm) := by
    intro pm
    set Z : Set (X × O) := {q | ∀ p : P,
      ‖Y q.1 (pm p) - Y q.1 i - (q.2 : Plane →L[ℝ] Plane) (ev p.1)‖ ≤ min ε (aLJ / 4)} with hZ
    have hZc : IsClosed Z := by
      have : Z = ⋂ p : P, {q : X × O |
          ‖Y q.1 (pm p) - Y q.1 i - (q.2 : Plane →L[ℝ] Plane) (ev p.1)‖ ≤ min ε (aLJ / 4)} := by
        ext q; simp [hZ]
      rw [this]
      have hc : ∀ j : ι, Continuous fun q : X × O => Y q.1 j :=
        fun j => (hY j).comp continuous_fst
      have hv : Continuous fun q : X × O => (q.2 : Plane →L[ℝ] Plane) :=
        continuous_subtype_val.comp continuous_snd
      exact isClosed_iInter fun p => isClosed_le
        (((hc _).sub (hc i)).sub (hv.clm_apply continuous_const)).norm continuous_const
    have e : Cl pm = Prod.fst '' Z := by
      ext x
      constructor
      · rintro ⟨T, hT⟩; exact ⟨(x, T), hT, rfl⟩
      · rintro ⟨⟨y, T⟩, hT, rfl⟩; exact ⟨T, hT⟩
    rw [e]
    exact isClosedMap_fst_of_compactSpace Z hZc
  have hOpm : ∀ pm, MeasurableSet (Op pm) := by
    intro pm
    have : Op pm = ⋂ j : ι, {x : X | ‖Y x j - Y x i‖ ≤ R → ∃ p : P, pm p = j} := by
      ext x; simp [hOp]
    rw [this]
    refine MeasurableSet.iInter fun j => ?_
    by_cases h : ∃ p : P, pm p = j
    · simp [h]
    · simp only [h, imp_false, not_le]
      exact (isOpen_lt continuous_const (((hY j).sub (hY i)).norm)).measurableSet
  have e : {x : X | Good R ε (Y x) i} = ⋃ pm : P → ι, Cl pm ∩ Op pm := by
    ext x
    simp only [Set.mem_setOf_eq, Set.mem_iUnion, Set.mem_inter_iff]
    constructor
    · rintro ⟨Q, pm, h1, h2⟩
      refine ⟨fun p => pm p.1, ?_, fun j hj => ?_⟩
      · have hT : (Q.toContinuousLinearEquiv : Plane →L[ℝ] Plane) ∈ O := fun z => Q.norm_map z
        exact ⟨⟨_, hT⟩, fun p => h1 p.1 p.2⟩
      · obtain ⟨p, hp, e⟩ := h2 j hj
        exact ⟨⟨p, hp⟩, e⟩
    · rintro ⟨pm, ⟨⟨T, hT⟩, h1⟩, h2⟩
      set L : Plane →ₗᵢ[ℝ] Plane := ⟨T.toLinearMap, hT⟩ with hL
      set Q : Plane ≃ₗᵢ[ℝ] Plane := L.toLinearIsometryEquiv rfl with hQ
      set pmx : ℤ × ℤ → ι := fun p => if h : p ∈ P then pm ⟨p, h⟩ else i with hpmx
      have hpm : ∀ p : P, pmx p.1 = pm p := fun p => by simp only [hpmx]; rw [dif_pos p.2]
      refine ⟨Q, pmx, fun p hp => ?_, fun j hj => ?_⟩
      · have := h1 ⟨p, hp⟩
        rw [hpm ⟨p, hp⟩]
        exact this
      · obtain ⟨p, e⟩ := h2 j hj
        exact ⟨p.1, p.2, (hpm p).trans e⟩
  rw [e]
  exact MeasurableSet.iUnion fun pm => (hClc pm).measurableSet.inter (hOpm pm)

/-- Relabelling the particles does not change qualification. -/
lemma good_reindex {ι κ : Type*} (e : ι ≃ κ) (R ε : ℝ) (x : κ → Plane) (i : ι) :
    Good R ε (x ∘ e) i ↔ Good R ε x (e i) := by
  constructor
  · rintro ⟨Q, pm, h1, h2⟩
    refine ⟨Q, e ∘ pm, h1, fun j hj => ?_⟩
    obtain ⟨p, hp, c⟩ := h2 (e.symm j) (by simpa using hj)
    exact ⟨p, hp, by simp [c]⟩
  · rintro ⟨Q, pm, h1, h2⟩
    refine ⟨Q, e.symm ∘ pm, fun p hp => by simpa using h1 p hp, fun j hj => ?_⟩
    obtain ⟨p, hp, c⟩ := h2 (e j) hj
    exact ⟨p, hp, by simp [c]⟩

section Lower

variable {N : ℕ} {b1 b2 : ℤ × ℤ}

/-- Second-order control around a separated periodic configuration. -/
lemma per_second_diff : ∃ K : ℝ, 0 < K ∧ ∀ (N : ℕ) (b1 b2 : ℤ × ℤ),
    b1.1 * b2.2 - b1.2 * b2.1 ≠ 0 → ∀ (c u : Fin N → Plane) (r : ℝ),
    (∀ p q, p ≠ q → aLJ / 2 ≤ ‖lifted b1 b2 c p - lifted b1 b2 c q‖) → 0 ≤ r → r ≤ aLJ / 16 →
    (∀ i, ‖u i‖ ≤ r) →
    perExcess b1 b2 (c + u) + perExcess b1 b2 (c - u) ≤
      2 * perExcess b1 b2 c + K * N * r ^ 2 := by
  have ha := aLJ_pos
  obtain ⟨C, hC, hsd⟩ := second_diff (show 0 < aLJ / 2 by positivity)
  obtain ⟨Kp, hKp, hsum3, _, _⟩ := packing_all (show 0 < aLJ / 2 by positivity)
  refine ⟨2 * C * Kp + 1, by positivity, fun N b1 b2 hdet c u r hsep hr hra hu => ?_⟩
  have key : ∀ i : Fin N,
      (∑' q : Fin N × (ℤ × ℤ), V ‖(c + u) i - lifted b1 b2 (c + u) q‖) +
        (∑' q : Fin N × (ℤ × ℤ), V ‖(c - u) i - lifted b1 b2 (c - u) q‖) -
        2 * ∑' q : Fin N × (ℤ × ℤ), V ‖c i - lifted b1 b2 c q‖ ≤ 4 * C * Kp * r ^ 2 := by
    intro i
    have s1 := summable_per hdet (c + u) ((c + u) i)
    have s2 := summable_per hdet (c - u) ((c - u) i)
    have s3 := (summable_per hdet c (c i)).mul_left 2
    rw [← tsum_mul_left, ← s1.tsum_add s2, ← (s1.add s2).tsum_sub s3]
    refine ((s1.add s2).sub s3).tsum_le_of_sum_le fun T => ?_
    have hterm : ∀ q ∈ T,
        V ‖(c + u) i - lifted b1 b2 (c + u) q‖ + V ‖(c - u) i - lifted b1 b2 (c - u) q‖ -
          2 * V ‖c i - lifted b1 b2 c q‖ ≤
        4 * C * r ^ 2 * ((1 + ‖lifted b1 b2 c q - c i‖ ^ 2) ^ 3)⁻¹ := by
      intro q _
      set d := c i - lifted b1 b2 c q with hd
      set h := u i - u q.1 with hh
      have e1 : (c + u) i - lifted b1 b2 (c + u) q = d + h := by
        simp only [hd, hh, lifted_eq, Pi.add_apply]; abel
      have e2 : (c - u) i - lifted b1 b2 (c - u) q = d - h := by
        simp only [hd, hh, lifted_eq, Pi.sub_apply]; abel
      rw [e1, e2]
      by_cases hq : q = (i, 0)
      · have d0 : d = 0 := by rw [hd, hq, lifted_zero, sub_self]
        have h0 : h = 0 := by rw [hh, hq, sub_self]
        rw [d0, h0]
        have : V ‖(0 : Plane) + 0‖ + V ‖(0 : Plane) - 0‖ - 2 * V ‖(0 : Plane)‖ = 0 := by
          simp [V]
        rw [this]; positivity
      have hdn : aLJ / 2 ≤ ‖d‖ := by
        have := hsep (i, 0) q (Ne.symm hq)
        rwa [lifted_zero] at this
      have hhr : ‖h‖ ≤ 2 * r := (norm_sub_le _ _).trans (by linarith [hu i, hu q.1])
      have h1 := hsd d h hdn (by linarith)
      have e3 : ‖lifted b1 b2 c q - c i‖ = ‖d‖ := by rw [hd, norm_sub_rev]
      rw [e3]
      refine h1.trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
      have h2 := pow_le_pow_left₀ (norm_nonneg h) hhr 2
      have := mul_le_mul_of_nonneg_left h2 hC.le
      linarith [show C * (2 * r) ^ 2 = 4 * C * r ^ 2 by ring]
    refine (Finset.sum_le_sum hterm).trans ?_
    rw [← Finset.mul_sum]
    have h3 : ∑ q ∈ T, ((1 + ‖lifted b1 b2 c q - c i‖ ^ 2) ^ 3)⁻¹ ≤ Kp := by
      have h4 := hsum3 (T.map (Fintype.equivFin (Fin N) |>.prodCongr (Equiv.refl _)).toEmbedding)
        (fun q => lifted b1 b2 c ((Fintype.equivFin (Fin N)).symm q.1, q.2)) (fun p _ q _ hpq => by
          refine hsep _ _ fun e => hpq ?_
          have := (Prod.mk.inj e)
          exact Prod.ext ((Fintype.equivFin (Fin N)).symm.injective this.1) this.2) (c i)
      rw [Finset.sum_map] at h4
      refine le_trans (le_of_eq (Finset.sum_congr rfl fun q _ => ?_)) h4
      simp
    have := mul_le_mul_of_nonneg_left h3 (show 0 ≤ 4 * C * r ^ 2 by positivity)
    linarith [show 4 * C * r ^ 2 * Kp = 4 * C * Kp * r ^ 2 by ring]
  have htot := Finset.sum_le_sum (s := Finset.univ) fun i _ => key i
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum] at htot
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at htot
  have h0 : 0 ≤ (N : ℝ) * r ^ 2 := by positivity
  unfold perExcess perEnergy
  linarith

/-- The perfect lattice has zero excess. -/
lemma perExcess_reps {reps : Fin N → ℤ × ℤ}
    (hbij : Function.Bijective fun q : Fin N × (ℤ × ℤ) => reps q.1 + perShift b1 b2 q.2) :
    perExcess b1 b2 (fun i => ev (reps i)) = 0 := by
  have h : ∀ i : Fin N, ∑' q : Fin N × (ℤ × ℤ),
      V ‖ev (reps i) - lifted b1 b2 (fun j => ev (reps j)) q‖ = 2 * eTri := by
    intro i
    have e1 : ∀ q : Fin N × (ℤ × ℤ),
        V ‖ev (reps i) - lifted b1 b2 (fun j => ev (reps j)) q‖ =
        W (OAI.SharpPlanar.hexNat (reps i - (reps q.1 + perShift b1 b2 q.2))) := by
      intro q
      have : ev (reps i) - lifted b1 b2 (fun j => ev (reps j)) q =
          ev (reps i - (reps q.1 + perShift b1 b2 q.2)) := by
        rw [ev_sub, ev_add, lifted_eq, lv]
      rw [this, V_norm_triPoint]
    rw [tsum_congr e1, ← tsum_W_all]
    exact ((Equiv.ofBijective _ hbij).trans (Equiv.subLeft (reps i))).tsum_eq
      (fun d => W (OAI.SharpPlanar.hexNat d))
  unfold perExcess perEnergy
  simp only [h, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

/-- Lower bound for the partition function on the torus. -/
lemma per_partition_lower : ∃ K : ℝ, 0 < K ∧ ∀ (N : ℕ) (b1 b2 : ℤ × ℤ),
    b1.1 * b2.2 - b1.2 * b2.1 ≠ 0 → ∀ reps : Fin N → ℤ × ℤ,
    (Function.Bijective fun q : Fin N × (ℤ × ℤ) => reps q.1 + perShift b1 b2 q.2) →
    ∀ (β r : ℝ), 0 ≤ β → 0 < r → r ≤ aLJ / 16 →
    ENNReal.ofReal ((N.factorial : ℝ) * (π * r ^ 2) ^ N *
        Real.exp (-β * (K * N * r ^ 2 / 2))) ≤
      ∫⁻ x in Set.univ.pi (fun _ : Fin N => repDom reps),
        ENNReal.ofReal (Real.exp (-β * perExcess b1 b2 x)) := by
  classical
  have ha := aLJ_pos
  obtain ⟨K, hK, hsd⟩ := per_second_diff
  refine ⟨K, hK, fun N b1 b2 hdet reps hbij β r hβ hr hra => ?_⟩
  set c : Fin N → Plane := fun i => ev (reps i) with hc
  set f : (Fin N → Plane) → ℝ≥0∞ :=
    fun x => ENNReal.ofReal (Real.exp (-β * perExcess b1 b2 x)) with hf
  have hfm : Measurable f :=
    (Real.measurable_exp.comp ((measurable_perExcess hdet).const_mul (-β))).ennreal_ofReal
  have hlift : ∀ p : Fin N × (ℤ × ℤ),
      lifted b1 b2 c p = ev (reps p.1 + perShift b1 b2 p.2) := by
    intro p; rw [ev_add, lifted_eq, lv]
  have hsep : ∀ p q, p ≠ q → aLJ ≤ ‖lifted b1 b2 c p - lifted b1 b2 c q‖ := by
    intro p q hpq
    rw [hlift, hlift, ← ev_sub]
    exact aLJ_le_norm_ev (sub_ne_zero.mpr fun e => hpq (hbij.1 e))
  have hcsep : ∀ i j, i ≠ j → aLJ ≤ ‖c i - c j‖ := by
    intro i j h
    have := hsep (i, 0) (j, 0) (fun e => h (Prod.mk.inj e).1)
    rwa [lifted_zero, lifted_zero] at this
  set B : Set (Fin N → Plane) := Set.univ.pi fun _ => Metric.closedBall 0 r with hB
  have hBm : MeasurableSet B := MeasurableSet.univ_pi fun _ => measurableSet_closedBall
  have hBvol : volume B = ENNReal.ofReal ((π * r ^ 2) ^ N) := by
    rw [hB, volume_pi_pi]
    simp only [EuclideanSpace.volume_closedBall_fin_two, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin]
    rw [ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_mul Real.pi_pos.le,
      ENNReal.ofReal_pow hr.le, mul_comm]
  set P : Equiv.Perm (Fin N) → Set (Fin N → Plane) := fun σ =>
    Set.univ.pi fun i => Metric.closedBall (c (σ i)) r with hP
  have hPm : ∀ σ, MeasurableSet (P σ) := fun σ =>
    MeasurableSet.univ_pi fun _ => measurableSet_closedBall
  set m : ℝ := (π * r ^ 2) ^ N * Real.exp (-β * (K * N * r ^ 2 / 2)) with hm
  have hone : ∀ σ, ENNReal.ofReal m ≤ ∫⁻ x in P σ, f x := by
    intro σ
    set cs : Fin N → Plane := fun i => c (σ i) with hcs
    have hcsx : perExcess b1 b2 cs = 0 := by
      have h1 : perExcess b1 b2 cs = perExcess b1 b2 c := by
        unfold perExcess
        rw [hcs, perEnergy_perm c σ]
      rw [h1]
      exact perExcess_reps hbij
    have hcssep : ∀ p q, p ≠ q → aLJ / 2 ≤ ‖lifted b1 b2 cs p - lifted b1 b2 cs q‖ := by
      intro p q hpq
      have e : ∀ p : Fin N × (ℤ × ℤ), lifted b1 b2 cs p = lifted b1 b2 c (σ p.1, p.2) :=
        fun _ => rfl
      rw [e, e]
      have := hsep (σ p.1, p.2) (σ q.1, q.2) fun h => hpq
        (Prod.ext (σ.injective (Prod.mk.inj h).1) (Prod.mk.inj h).2)
      linarith
    have hshift : ∫⁻ x in P σ, f x = ∫⁻ u in B, f (cs + u) := by
      rw [← lintegral_indicator (hPm σ), ← lintegral_indicator hBm,
        ← lintegral_add_left_eq_self ((P σ).indicator f) cs]
      refine lintegral_congr fun u => ?_
      have hmem : cs + u ∈ P σ ↔ u ∈ B := by
        simp only [hP, hB, Set.mem_univ_pi, Metric.mem_closedBall, hcs, Pi.add_apply,
          dist_eq_norm, add_sub_cancel_left, sub_zero]
      by_cases h : u ∈ B
      · rw [Set.indicator_of_mem h, Set.indicator_of_mem (hmem.mpr h)]
      · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem (mt hmem.mp h)]
    have hneg : ∫⁻ u in B, f (cs + u) = ∫⁻ u in B, f (cs - u) := by
      have hmp : MeasurePreserving (fun u : Fin N → Plane => -u) volume volume :=
        volume_preserving_pi fun _ => Measure.measurePreserving_neg (volume : Measure Plane)
      rw [← lintegral_indicator hBm, ← lintegral_indicator hBm,
        ← hmp.lintegral_comp ((show Measurable fun u => f (cs + u) from
          hfm.comp (measurable_const_add cs)).indicator hBm)]
      refine lintegral_congr fun u => ?_
      have hmem : -u ∈ B ↔ u ∈ B := by
        simp only [hB, Set.mem_univ_pi, Metric.mem_closedBall, dist_zero_right, Pi.neg_apply,
          norm_neg]
      by_cases h : u ∈ B
      · rw [Set.indicator_of_mem h, Set.indicator_of_mem (hmem.mpr h), sub_eq_add_neg]
      · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem (mt hmem.mp h)]
    set e0 : ℝ≥0∞ := ENNReal.ofReal (Real.exp (-β * (K * N * r ^ 2 / 2))) with he0
    have hpt : ∀ u ∈ B, 2 * e0 ≤ f (cs + u) + f (cs - u) := by
      intro u hu
      have hun : ∀ i, ‖u i‖ ≤ r := fun i => by
        have := hu i (Set.mem_univ _)
        rwa [Metric.mem_closedBall, dist_zero_right] at this
      have h1 := hsd N b1 b2 hdet cs u r hcssep hr.le hra hun
      rw [hcsx] at h1
      simp only [hf, he0]
      rw [two_mul, ← ENNReal.ofReal_add (Real.exp_pos _).le (Real.exp_pos _).le,
        ← ENNReal.ofReal_add (Real.exp_pos _).le (Real.exp_pos _).le]
      refine ENNReal.ofReal_le_ofReal ?_
      obtain ⟨p, hp⟩ : ∃ p, p = perExcess b1 b2 (cs + u) := ⟨_, rfl⟩
      obtain ⟨q, hq⟩ : ∃ q, q = perExcess b1 b2 (cs - u) := ⟨_, rfl⟩
      rw [← hp, ← hq] at h1 ⊢
      set t := K * N * r ^ 2 / 2 with ht
      have h2 : p + q ≤ 2 * t := by rw [ht]; linarith
      have h3 : 2 * Real.exp (-β * ((p + q) / 2)) ≤ Real.exp (-β * p) + Real.exp (-β * q) := by
        have e1 : Real.exp (-β * ((p + q) / 2)) =
            Real.exp (-β * p / 2) * Real.exp (-β * q / 2) := by
          rw [← Real.exp_add]; congr 1; ring
        have e2 : ∀ z, Real.exp (-β * z) = Real.exp (-β * z / 2) ^ 2 := by
          intro z; rw [pow_two, ← Real.exp_add]; congr 1; ring
        rw [e1, e2 p, e2 q, ← mul_assoc]
        exact two_mul_le_add_sq _ _
      have h4 : Real.exp (-β * t) ≤ Real.exp (-β * ((p + q) / 2)) := by
        refine Real.exp_le_exp.mpr ?_
        have := mul_le_mul_of_nonneg_left (show (p + q) / 2 ≤ t by linarith) hβ
        linarith
      linarith
    have h2 : 2 * e0 * volume B ≤ 2 * ∫⁻ u in B, f (cs + u) := by
      have h3 : ∫⁻ _ in B, 2 * e0 ≤ ∫⁻ u in B, (f (cs + u) + f (cs - u)) :=
        lintegral_mono_ae ((ae_restrict_iff' hBm).mpr (ae_of_all _ hpt))
      rw [setLIntegral_const, lintegral_add_left (show Measurable fun u => f (cs + u) from
        hfm.comp (measurable_const_add cs)), ← hneg, ← two_mul] at h3
      exact h3
    rw [mul_assoc] at h2
    have h4 := (ENNReal.mul_le_mul_iff_right two_ne_zero ENNReal.ofNat_ne_top).mp h2
    rw [hshift]
    refine le_trans (le_of_eq ?_) h4
    rw [hm, he0, hBvol, mul_comm ((π * r ^ 2) ^ N), ENNReal.ofReal_mul (Real.exp_pos _).le]
  have hdisj : Pairwise (Function.onFun (AEDisjoint volume) P) := by
    intro σ τ hστ
    refine Disjoint.aedisjoint (Set.disjoint_left.mpr fun x h1 h2 => hστ ?_)
    refine Equiv.ext fun i => ?_
    by_contra hne
    have a1 := h1 i (Set.mem_univ _)
    have a2 := h2 i (Set.mem_univ _)
    rw [Metric.mem_closedBall, dist_eq_norm] at a1 a2
    have a3 := norm_sub_le_norm_sub_add_norm_sub (c (σ i)) (x i) (c (τ i))
    rw [norm_sub_rev (c (σ i)) (x i)] at a3
    have a4 := hcsep _ _ hne
    linarith
  have hsub : (⋃ σ, P σ) ⊆ Set.univ.pi fun _ : Fin N => repDom reps := by
    intro x hx i _
    obtain ⟨σ, hσ⟩ := Set.mem_iUnion.mp hx
    have h1 := hσ i (Set.mem_univ _)
    rw [Metric.mem_closedBall, dist_eq_norm] at h1
    refine ⟨σ i, ?_⟩
    set w := x i - ev (reps (σ i)) with hw
    have h2 : ‖w‖ ≤ aLJ / 16 := h1.trans hra
    have h3 := pow_le_pow_left₀ (norm_nonneg _) h2 2
    rw [norm_sq_co] at h3
    have h4 : co1 w ^ 2 + co1 w * co2 w + co2 w ^ 2 ≤ 1 / 256 := by
      refine le_of_mul_le_mul_left (h3.trans (le_of_eq ?_)) (by positivity : 0 < aLJ ^ 2)
      ring
    have key : ∀ s : ℝ, s ^ 2 ≤ 1 / 100 → s ∈ Set.Ico (-(1 / 2) : ℝ) (1 / 2) := by
      intro s hs
      constructor <;> nlinarith
    refine ⟨key _ ?_, key _ ?_⟩
    · nlinarith [sq_nonneg (co1 w / 2 + co2 w)]
    · nlinarith [sq_nonneg (co2 w / 2 + co1 w)]
  have h1 : ∑ σ : Equiv.Perm (Fin N), ∫⁻ x in P σ, f x ≤
      ∫⁻ x in Set.univ.pi (fun _ : Fin N => repDom reps), f x := by
    refine le_trans (le_of_eq ?_) (lintegral_mono_set hsub)
    rw [lintegral_iUnion₀ (fun σ => (hPm σ).nullMeasurableSet) hdisj, tsum_fintype]
  refine le_trans (le_of_eq ?_) ((Finset.sum_le_sum fun σ _ => hone σ).trans h1)
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul,
    hm, mul_assoc, ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]

end Lower

/-- Periodic boundary conditions, under `AuxData` and the quadratic contact premise. -/
theorem periodicGibbs_of_aux (D : AuxData) (hq : QuadContact D) : PeriodicGibbs := by
  classical
  intro R ε hR hε
  have ha := aLJ_pos
  have ha2 : 0 < aLJ ^ 2 := by positivity
  obtain ⟨A, α, t0, hA, hα, ht0, hup⟩ := volume_bound_per D hq
  obtain ⟨K, hK, hlow⟩ := per_partition_lower
  obtain ⟨C1, hC1, hS1⟩ := localOrderPeriodic_of_aux D R ε hR hε
  set A2 : ℝ := max 0 (Real.log (2 * A * Real.exp 1 / π)) + K / 2 with hA2
  have hA20 : 0 ≤ A2 := by
    have := le_max_left (0 : ℝ) (Real.log (2 * A * Real.exp 1 / π))
    positivity
  set K0 : ℝ := A2 + 2 * |Real.log (α / 2)| + 3 with hK0
  have hK00 : 0 < K0 := by
    have := abs_nonneg (Real.log (α / 2))
    linarith
  refine ⟨max (2 * t0) (max (256 / aLJ ^ 2 + 1) (2 / α)), 2 * K0 + 2 * C1 * K0 + 1,
    lt_of_lt_of_le (by positivity) (le_max_left _ _), by positivity,
    fun β hβ N hN b1 b2 hdetN => ?_⟩
  have h256 : 256 / aLJ ^ 2 + 1 ≤ β := (le_max_left _ _).trans ((le_max_right _ _).trans hβ)
  have hβ1 : 1 ≤ β := by
    have : (0 : ℝ) ≤ 256 / aLJ ^ 2 := by positivity
    linarith
  have hβ0 : 0 < β := by linarith
  have hβα : 2 / α ≤ β := (le_max_right _ _).trans ((le_max_right _ _).trans hβ)
  have hβt : t0 ≤ β / 2 := by
    linarith [(le_max_left (2 * t0) (max (256 / aLJ ^ 2 + 1) (2 / α))).trans hβ]
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hdet : b1.1 * b2.2 - b1.2 * b2.1 ≠ 0 := by
    intro h; rw [h] at hdetN; simp at hdetN; omega
  obtain ⟨reps, hbij⟩ := exists_reps hN hdetN
  obtain ⟨hFm, hFu⟩ := perCell_unique (b1 := b1) (b2 := b2) hdet
  set r : ℝ := Real.sqrt β⁻¹ with hr
  have hr0 : 0 < r := Real.sqrt_pos.mpr (inv_pos.mpr hβ0)
  have hr2 : r ^ 2 = β⁻¹ := Real.sq_sqrt (inv_nonneg.mpr hβ0.le)
  have hra : r ≤ aLJ / 16 := by
    refine (pow_le_pow_iff_left₀ hr0.le (by positivity) two_ne_zero).mp ?_
    rw [hr2, inv_le_iff_one_le_mul₀ hβ0, div_pow]
    have h1 : 256 / aLJ ^ 2 ≤ β := by linarith
    rw [div_le_iff₀ ha2] at h1
    have e : aLJ ^ 2 / 16 ^ 2 * β = β * aLJ ^ 2 / 256 := by ring
    rw [e, le_div_iff₀ (by norm_num : (0:ℝ) < 256)]
    linarith
  set Ω : Set (Fin N → Plane) := Set.univ.pi fun _ => perCell b1 b2 with hΩ
  set Z : ℝ → ℝ≥0∞ := fun t => ∫⁻ x in Ω, ENNReal.ofReal (Real.exp (-t * perExcess b1 b2 x))
    with hZ
  have hfm : ∀ t : ℝ, Measurable fun x : Fin N → Plane =>
      ENNReal.ofReal (Real.exp (-t * perExcess b1 b2 x)) := fun t =>
    (Real.measurable_exp.comp ((measurable_perExcess hdet).const_mul (-t))).ennreal_ofReal
  have hZdom : ∀ t, Z t = ∫⁻ x in Set.univ.pi (fun _ : Fin N => repDom reps),
      ENNReal.ofReal (Real.exp (-t * perExcess b1 b2 x)) := by
    intro t
    refine lintegral_domain _ _ hFm (measurableSet_repDom reps) hFu (repDom_unique hbij)
      _ (hfm t) (fun x g => ?_)
    unfold perExcess
    rw [perEnergy_shift]
  set zl : ℝ := (N.factorial : ℝ) * (π * r ^ 2) ^ N * Real.exp (-β * (K * N * r ^ 2 / 2))
    with hzl
  have hzl0 : 0 < zl := by
    have := Nat.factorial_pos N
    positivity
  have hZlow : ENNReal.ofReal zl ≤ Z β := by
    rw [hZdom]; exact hlow N b1 b2 hdet reps hbij β r hβ0.le hr0 hra
  set zu : ℝ := (A * N / (β / 2)) ^ N * (α * (β / 2)) ^ 2 with hzu
  have hZup : Z (β / 2) ≤ ENNReal.ofReal zu := by
    rw [hZdom]; exact hup (β / 2) hβt N b1 b2 hdet reps
  set L : ℝ := Real.log (α * (β / 2)) with hL
  have hαβ1 : 1 ≤ α * (β / 2) := by
    have := mul_le_mul_of_nonneg_left hβα hα.le
    rw [mul_div_cancel₀ _ hα.ne'] at this
    linarith
  have hL0 : 0 ≤ L := Real.log_nonneg hαβ1
  set Mx : ℝ := N * A2 + 2 * L + 1 with hMx
  have hMx1 : 1 ≤ Mx := by
    have : 0 ≤ (N : ℝ) * A2 := mul_nonneg hN'.le hA20
    linarith
  have hratio : zu ≤ Real.exp Mx * zl := by
    have hNf : (N : ℝ) ^ N * Real.exp (-(N : ℝ)) ≤ N.factorial := by
      have h := Real.pow_div_factorial_le_exp (N : ℝ) hN'.le N
      rw [div_le_iff₀ (by exact_mod_cast Nat.factorial_pos N)] at h
      rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _), mul_comm (N.factorial : ℝ)]
      exact h
    have e1 : π * r ^ 2 = π / β := by rw [hr2, div_eq_mul_inv]
    have e2 : -β * (K * N * r ^ 2 / 2) = -(N * (K / 2)) := by
      rw [hr2]; field_simp
    have hlog : 2 * A * Real.exp 1 / π ≤ Real.exp (A2 - K / 2) := by
      have h1 : 0 < 2 * A * Real.exp 1 / π := by positivity
      have h2 : Real.log (2 * A * Real.exp 1 / π) ≤ A2 - K / 2 := by
        rw [hA2]; linarith [le_max_right (0 : ℝ) (Real.log (2 * A * Real.exp 1 / π))]
      have := Real.exp_le_exp.mpr h2
      rwa [Real.exp_log h1] at this
    have h3 := pow_le_pow_left₀ (by positivity) hlog N
    rw [← Real.exp_nat_mul] at h3
    have h4 : (A * N / (β / 2)) ^ N = (2 * A * Real.exp 1 / π) ^ N *
        ((N : ℝ) ^ N * Real.exp (-(N : ℝ)) * (π / β) ^ N) := by
      have e3 : Real.exp (-(N : ℝ)) = (Real.exp 1)⁻¹ ^ N := by
        rw [← Real.exp_neg, ← Real.exp_nat_mul]; congr 1; ring
      rw [e3, ← mul_pow, ← mul_pow, ← mul_pow]
      congr 1
      have := Real.exp_pos (1 : ℝ)
      have := Real.pi_pos
      field_simp
    have h5 : (A * N / (β / 2)) ^ N ≤ Real.exp (N * (A2 - K / 2)) *
        ((N.factorial : ℝ) * (π / β) ^ N) := by
      rw [h4]
      exact mul_le_mul h3 (mul_le_mul_of_nonneg_right hNf (by positivity)) (by positivity)
        (Real.exp_pos _).le
    have e6 : (α * (β / 2)) ^ 2 = Real.exp (2 * L) := by
      rw [hL, two_mul, Real.exp_add, Real.exp_log (by linarith), pow_two]
    have e4 : Real.exp Mx * zl = Real.exp (N * (A2 - K / 2) + 2 * L + 1) *
        ((N.factorial : ℝ) * (π / β) ^ N) := by
      have e5 : Real.exp Mx * Real.exp (-(N * (K / 2))) =
          Real.exp (N * (A2 - K / 2) + 2 * L + 1) := by
        rw [← Real.exp_add, hMx]; congr 1; ring
      rw [hzl, e1, e2, ← e5]; ring
    rw [hzu, e4, e6]
    refine (mul_le_mul_of_nonneg_right h5 (Real.exp_pos _).le).trans ?_
    have e7 : Real.exp (N * (A2 - K / 2)) * ((N.factorial : ℝ) * (π / β) ^ N) *
        Real.exp (2 * L) = Real.exp (N * (A2 - K / 2) + 2 * L) *
        ((N.factorial : ℝ) * (π / β) ^ N) := by
      rw [Real.exp_add]; ring
    rw [e7]
    exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by linarith)) (by positivity)
  have hZpos : Z β ≠ 0 := by
    intro h
    rw [h] at hZlow
    exact absurd (le_antisymm hZlow zero_le) (ENNReal.ofReal_pos.mpr hzl0).ne'
  have hinj : ∀ᵐ x ∂(volume.restrict Ω), Function.Injective (lifted b1 b2 x) :=
    ae_restrict_of_ae (ae_iff.mpr (volume_not_incongruent hdet))
  have hexn : ∀ x : Fin N → Plane, Function.Injective (lifted b1 b2 x) →
      0 ≤ perExcess b1 b2 x := by
    intro x hx
    have := pair_le_perExcess D hdet x hx ∅
    simp only [Finset.sum_empty, Finset.sum_const_zero] at this
    linarith
  have hZfin : Z β ≠ ⊤ := by
    refine ne_top_of_le_ne_top (b := Z (β / 2)) (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hZup) ?_
    refine lintegral_mono_ae ?_
    filter_upwards [hinj] with x hx
    refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_)
    have := mul_le_mul_of_nonneg_right (show β / 2 ≤ β by linarith) (hexn x hx)
    linarith
  have hrel : Z (β / 2) ≤ ENNReal.ofReal (Real.exp Mx) * Z β := by
    refine hZup.trans ((ENNReal.ofReal_le_ofReal hratio).trans ?_)
    rw [ENNReal.ofReal_mul (Real.exp_pos _).le]
    exact mul_le_mul_right hZlow _
  set f : (Fin N → Plane) → ℝ≥0∞ :=
    fun x => ENNReal.ofReal (Real.exp (-β * perExcess b1 b2 x)) with hf
  set e0 : ℝ≥0∞ := ENNReal.ofReal (Real.exp (-β * (N * eTri))) with he0
  have he0p : e0 ≠ 0 := (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne'
  have he0t : e0 ≠ ⊤ := ENNReal.ofReal_ne_top
  have hwm : Measurable fun x : Fin N → Plane =>
      ENNReal.ofReal (Real.exp (-β * perEnergy b1 b2 x)) :=
    (Real.measurable_exp.comp ((measurable_perEnergy hdet).const_mul (-β))).ennreal_ofReal
  have hw : ∀ x : Fin N → Plane, ENNReal.ofReal (Real.exp (-β * perEnergy b1 b2 x)) =
      e0 * f x := by
    intro x
    simp only [he0, hf]
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
    congr 2
    unfold perExcess; ring
  have hgw : ∀ g : (Fin N → Plane) → ℝ≥0∞, Measurable g →
      ∫⁻ x, g x ∂(perWeight β b1 b2 N) = e0 * ∫⁻ x in Ω, f x * g x := by
    intro g hg
    unfold perWeight
    have hm : Measurable fun x => f x * g x := (show Measurable f from hfm β).mul hg
    rw [lintegral_withDensity_eq_lintegral_mul _ hwm hg, ← lintegral_const_mul e0 hm]
    refine lintegral_congr fun x => ?_
    rw [Pi.mul_apply, hw, mul_assoc]
  have htot : perWeight β b1 b2 N Set.univ = e0 * Z β := by
    have := hgw 1 measurable_one
    simp only [lintegral_one, Pi.one_apply, mul_one] at this
    exact this
  have hint : ∀ g : (Fin N → Plane) → ℝ≥0∞, Measurable g →
      ∫⁻ x, g x ∂(perGibbs β b1 b2 N) = (Z β)⁻¹ * ∫⁻ x in Ω, f x * g x := by
    intro g hg
    unfold perGibbs
    rw [lintegral_smul_measure, smul_eq_mul, htot, hgw g hg,
      ENNReal.mul_inv (Or.inl he0p) (Or.inl he0t), mul_mul_mul_comm,
      ENNReal.inv_mul_cancel he0p he0t, one_mul]
  have hprob : IsProbabilityMeasure (perGibbs β b1 b2 N) := by
    refine ⟨?_⟩
    unfold perGibbs
    rw [Measure.smul_apply, smul_eq_mul, htot]
    exact ENNReal.inv_mul_cancel (mul_ne_zero he0p hZpos) (ENNReal.mul_ne_top he0t hZfin)
  have hexm : Measurable fun x : Fin N → Plane => ENNReal.ofReal (perExcess b1 b2 x) :=
    (measurable_perExcess hdet).ennreal_ofReal
  have hE : ∫⁻ x in Ω, ENNReal.ofReal (perExcess b1 b2 x) * f x ≤
      ENNReal.ofReal (2 * Mx / β) * Z β := by
    have h1 : ∀ᵐ x ∂(volume.restrict Ω), ENNReal.ofReal (perExcess b1 b2 x) * f x ≤
        ENNReal.ofReal (2 / β * Real.exp (-Mx)) *
            ENNReal.ofReal (Real.exp (-(β / 2) * perExcess b1 b2 x)) +
          ENNReal.ofReal (2 / β * (Mx - 1)) * f x := by
      filter_upwards [hinj] with x hx
      have hex := hexn x hx
      have m1 : 0 ≤ Mx - 1 := by linarith
      simp only [hf]
      rw [← ENNReal.ofReal_mul hex, ← ENNReal.ofReal_mul (by positivity),
        ← ENNReal.ofReal_mul (mul_nonneg (by positivity) m1),
        ← ENNReal.ofReal_add (by positivity)
          (mul_nonneg (mul_nonneg (by positivity) m1) (Real.exp_pos _).le)]
      refine ENNReal.ofReal_le_ofReal ?_
      obtain ⟨y, hy⟩ : ∃ y, y = perExcess b1 b2 x := ⟨_, rfl⟩
      rw [← hy]
      have h3 := le_exp_bound (β / 2 * y) Mx
      have h4 := mul_le_mul_of_nonneg_left h3 (show 0 ≤ 2 / β by positivity)
      have e1 : 2 / β * (β / 2 * y) = y := by field_simp
      rw [e1] at h4
      have h5 := mul_le_mul_of_nonneg_right h4 (Real.exp_pos (-β * y)).le
      have e2 : Real.exp (β / 2 * y - Mx) * Real.exp (-β * y) =
          Real.exp (-Mx) * Real.exp (-(β / 2) * y) := by
        rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
      have e3 : 2 / β * (Real.exp (β / 2 * y - Mx) + (Mx - 1)) * Real.exp (-β * y) =
          2 / β * Real.exp (-Mx) * Real.exp (-(β / 2) * y) +
            2 / β * (Mx - 1) * Real.exp (-β * y) := by
        linear_combination (2 / β) * e2
      linarith
    refine (lintegral_mono_ae h1).trans ?_
    rw [lintegral_add_left ((hfm (β / 2)).const_mul _), lintegral_const_mul _ (hfm (β / 2)),
      lintegral_const_mul _ (show Measurable f from hfm β)]
    have h3 : ENNReal.ofReal (2 / β * Real.exp (-Mx)) * Z (β / 2) ≤
        ENNReal.ofReal (2 / β) * Z β := by
      refine (mul_le_mul_right hrel _).trans (le_of_eq ?_)
      rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
      congr 2
      rw [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
    refine (add_le_add h3 le_rfl).trans (le_of_eq ?_)
    change ENNReal.ofReal (2 / β) * Z β + ENNReal.ofReal (2 / β * (Mx - 1)) * Z β = _
    rw [← add_mul, ← ENNReal.ofReal_add (by positivity)
      (mul_nonneg (by positivity) (by linarith))]
    congr 2
    field_simp
    ring
  -- bounds on the constants
  have hlogβ : 0 ≤ Real.log β := Real.log_nonneg hβ1
  have hLb : L ≤ |Real.log (α / 2)| + Real.log β := by
    have e : α * (β / 2) = α / 2 * β := by ring
    rw [hL, e, Real.log_mul (by positivity) hβ0.ne']
    linarith [le_abs_self (Real.log (α / 2))]
  have hMxb : Mx ≤ K0 * (N + Real.log β) := by
    have h1 := abs_nonneg (Real.log (α / 2))
    have h2 : (2 * |Real.log (α / 2)| + 1) * 1 ≤ (2 * |Real.log (α / 2)| + 1) * N :=
      mul_le_mul_of_nonneg_left hN1 (by linarith)
    have h3 : 2 * Real.log β ≤ K0 * Real.log β :=
      mul_le_mul_of_nonneg_right (by rw [hK0]; linarith) hlogβ
    have h4 : (N : ℝ) * A2 + (2 * |Real.log (α / 2)| + 1) * N ≤ K0 * N := by
      rw [hK0]; nlinarith
    rw [hMx]; linarith
  refine ⟨hprob, ?_, fun i => ?_⟩
  · rw [hint _ hexm]
    have e : ∫⁻ x in Ω, f x * ENNReal.ofReal (perExcess b1 b2 x) =
        ∫⁻ x in Ω, ENNReal.ofReal (perExcess b1 b2 x) * f x :=
      lintegral_congr fun x => mul_comm _ _
    rw [e]
    refine (mul_le_mul_right hE _).trans ?_
    rw [mul_comm (ENNReal.ofReal _) (Z β), ← mul_assoc, ENNReal.inv_mul_cancel hZpos hZfin,
      one_mul]
    refine ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right ?_ hβ0.le)
    have h1 : 0 ≤ (N : ℝ) + Real.log β := by positivity
    refine (mul_le_mul_of_nonneg_left hMxb two_pos.le).trans ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right
      (le_add_of_le_of_nonneg (le_add_of_nonneg_right (by positivity)) zero_le_one) h1
  -- one particle
  set S : Fin N → Set (Fin N → Plane) := fun i =>
    {x | ¬ Good R ε (lifted b1 b2 x) (i, 0)} with hS
  have hSm : ∀ i, MeasurableSet (S i) := fun i =>
    (measurableSet_good_of R ε (fun x => lifted b1 b2 x)
      (fun q => (continuous_apply q.1).add continuous_const) (i, 0)).compl
  have hμ : ∀ i, perGibbs β b1 b2 N (S i) = (Z β)⁻¹ * ∫⁻ x in Ω, (S i).indicator f x := by
    intro i
    rw [← lintegral_indicator_one (hSm i), hint _ (measurable_one.indicator (hSm i))]
    congr 1
    refine lintegral_congr fun x => ?_
    by_cases h : x ∈ S i
    · rw [Set.indicator_of_mem h, Set.indicator_of_mem h, Pi.one_apply, mul_one]
    · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem h, mul_zero]
  have hsym : ∀ j, ∫⁻ x in Ω, (S j).indicator f x = ∫⁻ x in Ω, (S i).indicator f x := by
    intro j
    set σ : Equiv.Perm (Fin N) := Equiv.swap i j with hσ
    have hmp : MeasurePreserving (fun x : Fin N → Plane => fun k => x (σ k)) volume volume := by
      have h := volume_measurePreserving_piCongrLeft (fun _ : Fin N => Plane) σ.symm
      convert h using 1
      funext x k
      rw [MeasurableEquiv.coe_piCongrLeft]
      have := Equiv.piCongrLeft_apply_apply (fun _ : Fin N => Plane) σ.symm x (σ k)
      rw [Equiv.symm_apply_apply] at this
      exact this.symm
    have hΩm : MeasurableSet Ω := MeasurableSet.univ_pi fun _ => hFm
    have hfσ : ∀ x, f (fun k => x (σ k)) = f x := by
      intro x
      simp only [hf]
      unfold perExcess
      rw [perEnergy_perm x σ]
    have hΩσ : ∀ x : Fin N → Plane, (fun k => x (σ k)) ∈ Ω ↔ x ∈ Ω := by
      intro x
      simp only [hΩ, Set.mem_univ_pi]
      constructor
      · intro h k
        have := h (σ.symm k)
        rwa [σ.apply_symm_apply] at this
      · exact fun h k => h (σ k)
    have hSσ : ∀ x : Fin N → Plane, (fun k => x (σ k)) ∈ S i ↔ x ∈ S j := by
      intro x
      simp only [hS, Set.mem_setOf_eq]
      refine not_congr ?_
      set eσ : Fin N × (ℤ × ℤ) ≃ Fin N × (ℤ × ℤ) := σ.prodCongr (Equiv.refl _) with heσ
      have e : lifted b1 b2 (fun k => x (σ k)) = lifted b1 b2 x ∘ eσ := rfl
      rw [e, good_reindex]
      have : eσ (i, 0) = (j, 0) := by
        simp [heσ, hσ]
      rw [this]
    have hgm : Measurable (Ω.indicator ((S i).indicator f)) :=
      ((show Measurable f from hfm β).indicator (hSm i)).indicator hΩm
    rw [← lintegral_indicator hΩm, ← lintegral_indicator hΩm, ← hmp.lintegral_comp hgm]
    refine lintegral_congr fun x => ?_
    simp only [Set.indicator_apply, hΩσ, hSσ, hfσ]
  have hbad : ∑ j, ∫⁻ x in Ω, (S j).indicator f x ≤
      ENNReal.ofReal (C1 * (2 * Mx / β)) * Z β := by
    rw [← lintegral_finsetSum _ (fun j _ => (show Measurable f from hfm β).indicator (hSm j))]
    have h1 : ∀ᵐ x ∂(volume.restrict Ω), ∑ j, (S j).indicator f x ≤
        ENNReal.ofReal C1 * (ENNReal.ofReal (perExcess b1 b2 x) * f x) := by
      filter_upwards [hinj] with x hx
      have e : ∑ j, (S j).indicator f x =
          (Nat.card {j : Fin N // ¬ Good R ε (lifted b1 b2 x) (j, 0)} : ℝ≥0∞) * f x := by
        have e1 : ∀ j, (S j).indicator f x =
            if ¬ Good R ε (lifted b1 b2 x) (j, 0) then f x else 0 := fun j => by
          by_cases h : Good R ε (lifted b1 b2 x) (j, 0)
          · rw [Set.indicator_of_notMem (show x ∉ S j by simpa [hS] using h),
              if_neg (not_not.mpr h)]
          · rw [Set.indicator_of_mem (show x ∈ S j by simpa [hS] using h), if_pos h]
        simp only [e1]
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, Nat.card_eq_fintype_card,
          Fintype.card_subtype]
      rw [e, ← mul_assoc, ← ENNReal.ofReal_mul hC1.le, ← ENNReal.ofReal_natCast]
      exact mul_le_mul_left (ENNReal.ofReal_le_ofReal (hS1 N b1 b2 hdet x hx)) _
    refine (lintegral_mono_ae h1).trans ?_
    have hm : Measurable fun x => ENNReal.ofReal (perExcess b1 b2 x) * f x :=
      hexm.mul (hfm β)
    rw [lintegral_const_mul _ hm, ENNReal.ofReal_mul hC1.le, mul_assoc]
    exact mul_le_mul_right hE _
  have hone : ∫⁻ x in Ω, (S i).indicator f x ≤
      ENNReal.ofReal (C1 * (2 * Mx / β) / N) * Z β := by
    rw [Finset.sum_congr rfl (fun j _ => hsym j), Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul] at hbad
    have hN0 : (N : ℝ≥0∞) ≠ 0 := by exact_mod_cast (show N ≠ 0 by omega)
    have hNt : (N : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top N
    refine (ENNReal.mul_le_mul_iff_right hN0 hNt).mp (hbad.trans (le_of_eq ?_))
    rw [← mul_assoc, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _),
      mul_div_cancel₀ _ hN'.ne']
  change perGibbs β b1 b2 N (S i) ≤ _
  rw [hμ]
  refine (mul_le_mul_right hone _).trans ?_
  rw [mul_comm (ENNReal.ofReal _) (Z β), ← mul_assoc, ENNReal.inv_mul_cancel hZpos hZfin, one_mul]
  refine ENNReal.ofReal_le_ofReal ?_
  have hlN : 0 ≤ Real.log β / N := div_nonneg hlogβ hN'.le
  have h1 : Mx / N ≤ K0 * (1 + Real.log β / N) := by
    rw [div_le_iff₀ hN']
    have e : K0 * (1 + Real.log β / N) * N = K0 * (N + Real.log β) := by field_simp
    rw [e]; exact hMxb
  have e2 : C1 * (2 * Mx / β) / N = 2 * C1 * (Mx / N) / β := by ring
  rw [e2]
  refine div_le_div_of_nonneg_right ?_ hβ0.le
  refine (mul_le_mul_of_nonneg_left h1 (by positivity)).trans ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)

end LJ.Local
