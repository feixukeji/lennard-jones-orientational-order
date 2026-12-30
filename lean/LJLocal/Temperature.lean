import LJLocal.Volume
import LJLocal.Surface

/-!
# Positive temperature with hard walls
-/

open MeasureTheory Filter Topology
open scoped Real ENNReal

namespace LJ.Local

open LJ

/-! ### Second differences of the energy -/

lemma inv_pow_six_le {y : ℝ} (h1 : -(1 / 2) ≤ y) (h2 : y ≤ 1) :
    ((1 + y) ^ 6)⁻¹ ≤ 1 - 6 * y + 240 * y ^ 2 := by
  have h0 : 0 < 1 + y := by linarith
  set t := y * (2 * y - 1) with ht
  have h3 : (1 + y)⁻¹ ≤ 1 + t := by
    rw [inv_eq_one_div, div_le_iff₀ h0, ht]
    nlinarith [mul_nonneg (sq_nonneg y) (show 0 ≤ 2 * y + 1 by linarith)]
  have h4 := pow_le_pow_left₀ (by positivity) h3 6
  rw [inv_pow] at h4
  have t1 : t ≤ 1 := by
    rw [ht]; nlinarith [mul_nonneg (show 0 ≤ y + 1 / 2 by linarith) (show 0 ≤ 1 - y by linarith)]
  have t2 : -(1 / 8) ≤ t := by rw [ht]; nlinarith [sq_nonneg (y - 1 / 4)]
  have t3 : t ^ 2 ≤ 4 * y ^ 2 := by
    have : (2 * y - 1) ^ 2 ≤ 4 := by
      nlinarith [mul_nonneg (show 0 ≤ y + 1 / 2 by linarith) (show 0 ≤ 3 / 2 - y by linarith)]
    have := mul_le_mul_of_nonneg_left this (sq_nonneg y)
    rw [ht, mul_pow]; linarith
  have t4 : 15 + 20 * t + 15 * t ^ 2 + 6 * t ^ 3 + t ^ 4 ≤ 57 := by
    have a1 : t ^ 2 ≤ 1 := by nlinarith
    have a2 : t ^ 3 ≤ 1 := by
      have : t ^ 3 = t * t ^ 2 := by ring
      rw [this]; exact mul_le_one₀ t1 (sq_nonneg _) a1
    have a3 : t ^ 4 ≤ 1 := by
      have : t ^ 4 = (t ^ 2) ^ 2 := by ring
      rw [this]; exact pow_le_one₀ (sq_nonneg _) a1
    linarith
  have h5 : (1 + t) ^ 6 = 1 + 6 * t + t ^ 2 * (15 + 20 * t + 15 * t ^ 2 + 6 * t ^ 3 + t ^ 4) := by
    ring
  have h6 := mul_le_mul_of_nonneg_left t4 (sq_nonneg t)
  have h7 : 6 * t = 12 * y ^ 2 - 6 * y := by rw [ht]; ring
  linarith

lemma inv_pow_three_ge {y : ℝ} (h1 : -(1 / 2) ≤ y) : 1 - 3 * y ≤ ((1 + y) ^ 3)⁻¹ := by
  have h0 : 0 < 1 + y := by linarith
  rw [inv_eq_one_div, le_div_iff₀ (by positivity)]
  have : (1 - 3 * y) * (1 + y) ^ 3 = 1 - y ^ 2 * (6 + 8 * y + 3 * y ^ 2) := by ring
  rw [this]
  have : 0 ≤ y ^ 2 * (6 + 8 * y + 3 * y ^ 2) :=
    mul_nonneg (sq_nonneg _) (by nlinarith [sq_nonneg (3 * y + 4)])
  linarith

lemma second_diff {ℓ : ℝ} (ha : 0 < ℓ) : ∃ C : ℝ, 0 < C ∧ ∀ d h : Plane, ℓ ≤ ‖d‖ → ‖h‖ ≤ ℓ / 4 →
    V ‖d + h‖ + V ‖d - h‖ - 2 * V ‖d‖ ≤ C * ‖h‖ ^ 2 * ((1 + ‖d‖ ^ 2) ^ 3)⁻¹ := by
  have ha2 : 0 < ℓ ^ 2 := by positivity
  set A : ℝ := (12 + 2430 * (ℓ ^ 6)⁻¹) * (ℓ ^ 2)⁻¹ * (1 + (ℓ ^ 2)⁻¹) ^ 3 with hA
  have hA0 : 0 < A := by positivity
  refine ⟨A, hA0, fun d h hd hh => ?_⟩
  set q := ‖d‖ ^ 2 with hq
  have hqa : ℓ ^ 2 ≤ q := pow_le_pow_left₀ ha.le hd 2
  have hq0 : 0 < q := lt_of_lt_of_le ha2 hqa
  have hVg : ∀ z : Plane, V ‖z‖ = ((‖z‖ ^ 2) ^ 6)⁻¹ - 2 * ((‖z‖ ^ 2) ^ 3)⁻¹ := by
    intro z; unfold V; rw [← pow_mul, ← pow_mul]
  have hhd : ‖h‖ ≤ ‖d‖ / 4 := by linarith
  have hin := abs_real_inner_le_norm d h
  have hdn : 0 ≤ ‖d‖ := norm_nonneg d
  have hhn : 0 ≤ ‖h‖ := norm_nonneg h
  have hh2 : ‖h‖ ^ 2 ≤ q / 16 := by
    have := pow_le_pow_left₀ hhn hhd 2
    rw [hq]; linarith [show (‖d‖ / 4) ^ 2 = ‖d‖ ^ 2 / 16 by ring]
  have h2i : |2 * inner ℝ d h| ≤ q / 2 := by
    rw [abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 2)]
    have := mul_le_mul_of_nonneg_left hhd hdn
    have e : ‖d‖ * (‖d‖ / 4) = q / 4 := by rw [hq]; ring
    linarith
  set yp : ℝ := (2 * inner ℝ d h + ‖h‖ ^ 2) / q with hyp
  set ym : ℝ := (-(2 * inner ℝ d h) + ‖h‖ ^ 2) / q with hym
  have ep : ‖d + h‖ ^ 2 = q * (1 + yp) := by
    rw [norm_add_sq_real, hyp]; field_simp; rw [hq]; ring
  have em : ‖d - h‖ ^ 2 = q * (1 + ym) := by
    rw [norm_sub_sq_real, hym]; field_simp; rw [hq]; ring
  have h2i' := abs_le.mp h2i
  have rng : ∀ y : ℝ, -(q / 2) ≤ y * q → y * q ≤ q → -(1 / 2) ≤ y ∧ y ≤ 1 := by
    intro y l u
    constructor
    · exact le_of_mul_le_mul_right (by linarith) hq0
    · exact le_of_mul_le_mul_right (by linarith) hq0
  have yqp : yp * q = 2 * inner ℝ d h + ‖h‖ ^ 2 := by rw [hyp]; field_simp
  have yqm : ym * q = -(2 * inner ℝ d h) + ‖h‖ ^ 2 := by rw [hym]; field_simp
  have rp := rng yp (by rw [yqp]; linarith [h2i'.1, sq_nonneg ‖h‖])
    (by rw [yqp]; linarith [h2i'.2])
  have rm := rng ym (by rw [yqm]; linarith [h2i'.2, sq_nonneg ‖h‖])
    (by rw [yqm]; linarith [h2i'.1])
  set u : ℝ := (q ^ 3)⁻¹ with hu
  have hu0 : 0 < u := by positivity
  have gq : ∀ y : ℝ, -(1 / 2) ≤ y → y ≤ 1 →
      ((q * (1 + y)) ^ 6)⁻¹ - 2 * ((q * (1 + y)) ^ 3)⁻¹ - ((q ^ 6)⁻¹ - 2 * (q ^ 3)⁻¹) ≤
        (6 * u - 6 * u ^ 2) * y + 240 * u ^ 2 * y ^ 2 := by
    intro y l r
    have e6 : (q ^ 6)⁻¹ = u ^ 2 := by rw [hu]; ring
    rw [mul_pow, mul_pow, mul_inv, mul_inv, e6, ← hu]
    have h1 := mul_le_mul_of_nonneg_left (inv_pow_six_le l r) (sq_nonneg u)
    have h2 := mul_le_mul_of_nonneg_left (inv_pow_three_ge l) (show 0 ≤ 2 * u by positivity)
    linarith
  have g1 := gq yp rp.1 rp.2
  have g2 := gq ym rm.1 rm.2
  have hsum : yp + ym = 2 * ‖h‖ ^ 2 / q := by rw [hyp, hym]; field_simp; ring
  have hsq : ∀ y : ℝ, |y * q| ≤ 9 / 4 * (‖d‖ * ‖h‖) → y ^ 2 ≤ 81 / 16 * (‖h‖ ^ 2 / q) := by
    intro y hy
    have h1 := pow_le_pow_left₀ (abs_nonneg _) hy 2
    rw [sq_abs, mul_pow, mul_pow, mul_pow, ← hq] at h1
    rw [← mul_div_assoc, le_div_iff₀ hq0]
    have h2 : y ^ 2 * q * q ≤ 81 / 16 * ‖h‖ ^ 2 * q := by
      linarith [show y ^ 2 * q * q = y ^ 2 * q ^ 2 by ring,
        show (9 / 4 : ℝ) ^ 2 * (q * ‖h‖ ^ 2) = 81 / 16 * ‖h‖ ^ 2 * q by ring]
    exact le_of_mul_le_mul_right h2 hq0
  have hb : |2 * inner ℝ d h| + ‖h‖ ^ 2 ≤ 9 / 4 * (‖d‖ * ‖h‖) := by
    rw [abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 2)]
    have := mul_le_mul_of_nonneg_right hhd hhn
    linarith [show ‖h‖ * ‖h‖ = ‖h‖ ^ 2 by ring,
      show ‖d‖ / 4 * ‖h‖ = ‖d‖ * ‖h‖ / 4 by ring]
  have sp := hsq yp (by
    rw [yqp]
    refine (abs_add_le _ _).trans ?_
    rwa [abs_of_nonneg (sq_nonneg ‖h‖)])
  have sm := hsq ym (by
    rw [yqm]
    refine (abs_add_le _ _).trans ?_
    rwa [abs_neg, abs_of_nonneg (sq_nonneg ‖h‖)])
  have main : V ‖d + h‖ + V ‖d - h‖ - 2 * V ‖d‖ ≤
      (12 + 2430 * u) * (‖h‖ ^ 2 * (u * q⁻¹)) := by
    rw [hVg (d + h), hVg (d - h), hVg d, ep, em, ← hq]
    have h1 : (6 * u - 6 * u ^ 2) * (yp + ym) ≤ 6 * u * (2 * ‖h‖ ^ 2 / q) := by
      rw [hsum]
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      nlinarith [sq_nonneg u]
    have h2 : 240 * u ^ 2 * (yp ^ 2 + ym ^ 2) ≤
        240 * u ^ 2 * (81 / 8 * (‖h‖ ^ 2 / q)) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have e1 : 6 * u * (2 * ‖h‖ ^ 2 / q) = 12 * (‖h‖ ^ 2 * (u * q⁻¹)) := by
      rw [div_eq_mul_inv]; ring
    have e2 : 240 * u ^ 2 * (81 / 8 * (‖h‖ ^ 2 / q)) =
        2430 * u * (‖h‖ ^ 2 * (u * q⁻¹)) := by rw [div_eq_mul_inv]; ring
    linarith
  have hua : u ≤ (ℓ ^ 6)⁻¹ := by
    rw [hu]
    have := pow_le_pow_left₀ ha2.le hqa 3
    rw [← pow_mul] at this
    exact inv_anti₀ (by positivity) this
  have hqi : q⁻¹ ≤ (ℓ ^ 2)⁻¹ := inv_anti₀ ha2 hqa
  have hu1 : u ≤ (1 + (ℓ ^ 2)⁻¹) ^ 3 * ((1 + q) ^ 3)⁻¹ := by
    rw [hu, ← div_eq_mul_inv, inv_eq_one_div, div_le_div_iff₀ (by positivity) (by positivity),
      one_mul, ← mul_pow]
    refine pow_le_pow_left₀ (by positivity) ?_ 3
    have h1 : 1 ≤ (ℓ ^ 2)⁻¹ * q := by
      rw [inv_mul_eq_div, one_le_div ha2]; exact hqa
    linarith
  refine main.trans ?_
  have s1 : u * q⁻¹ ≤ (1 + (ℓ ^ 2)⁻¹) ^ 3 * ((1 + q) ^ 3)⁻¹ * (ℓ ^ 2)⁻¹ :=
    mul_le_mul hu1 hqi (by positivity) (by positivity)
  have s2 : 12 + 2430 * u ≤ 12 + 2430 * (ℓ ^ 6)⁻¹ := by linarith
  have s3 := mul_le_mul s2 (mul_le_mul_of_nonneg_left s1 (sq_nonneg ‖h‖)) (by positivity)
    (by positivity)
  refine s3.trans (le_of_eq ?_)
  rw [hA]; ring

lemma excess_comp_perm {N : ℕ} (x : Fin N → Plane) (φ : Plane ≃ᵢ Plane) :
    excess (fun i => φ (x i)) = excess x := by
  unfold excess energy
  simp only [φ.dist_eq]

/-- Second-order control of the excess around a separated configuration. -/
lemma excess_second_diff : ∃ K : ℝ, 0 < K ∧ ∀ (N : ℕ) (c u : Fin N → Plane) (r : ℝ),
    (∀ i j, i ≠ j → aLJ / 2 ≤ ‖c i - c j‖) → 0 ≤ r → r ≤ aLJ / 16 → (∀ i, ‖u i‖ ≤ r) →
    excess (c + u) + excess (c - u) ≤ 2 * excess c + K * N * r ^ 2 := by
  have ha := aLJ_pos
  obtain ⟨C, hC, hsd⟩ := second_diff (show 0 < aLJ / 2 by positivity)
  obtain ⟨Kp, hKp, hsum3, _, _⟩ := packing_all (show 0 < aLJ / 2 by positivity)
  refine ⟨2 * C * Kp + 1, by positivity, fun N c u r hsep hr hra hu => ?_⟩
  have key : ∀ i, ∑ j ∈ Finset.univ.erase i,
      (V ‖(c + u) i - (c + u) j‖ + V ‖(c - u) i - (c - u) j‖ - 2 * V ‖c i - c j‖) ≤
        4 * C * Kp * r ^ 2 := by
    intro i
    have h1 : ∀ j ∈ Finset.univ.erase i,
        V ‖(c + u) i - (c + u) j‖ + V ‖(c - u) i - (c - u) j‖ - 2 * V ‖c i - c j‖ ≤
          4 * C * r ^ 2 * ((1 + ‖c j - c i‖ ^ 2) ^ 3)⁻¹ := by
      intro j hj
      have hij := (Finset.ne_of_mem_erase hj).symm
      set d := c i - c j with hd
      set h := u i - u j with hh
      have e1 : (c + u) i - (c + u) j = d + h := by
        simp only [hd, hh, Pi.add_apply]; abel
      have e2 : (c - u) i - (c - u) j = d - h := by
        simp only [hd, hh, Pi.sub_apply]; abel
      have hhr : ‖h‖ ≤ 2 * r :=
        (norm_sub_le _ _).trans (by linarith [hu i, hu j])
      have := hsd d h (hsep i j hij) (by linarith)
      rw [e1, e2, norm_sub_rev (c j)]
      refine this.trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
      have h2 := pow_le_pow_left₀ (norm_nonneg h) hhr 2
      have := mul_le_mul_of_nonneg_left h2 hC.le
      linarith [show C * (2 * r) ^ 2 = 4 * C * r ^ 2 by ring]
    refine (Finset.sum_le_sum h1).trans ?_
    rw [← Finset.mul_sum]
    have h3 : ∑ j ∈ Finset.univ.erase i, ((1 + ‖c j - c i‖ ^ 2) ^ 3)⁻¹ ≤ Kp :=
      hsum3 _ c (fun k _ l _ hkl => hsep k l hkl) (c i)
    have := mul_le_mul_of_nonneg_left h3 (show 0 ≤ 4 * C * r ^ 2 by positivity)
    linarith [show 4 * C * r ^ 2 * Kp = 4 * C * Kp * r ^ 2 by ring]
  have htot := Finset.sum_le_sum (s := Finset.univ) fun i _ => key i
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
    sum_offdiag] at htot
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at htot
  have h0 : 0 ≤ (N : ℝ) * r ^ 2 := by positivity
  unfold excess
  linarith

/-! ### Measurability of the qualification event -/

lemma measurableSet_good (R ε : ℝ) {N : ℕ} (i : Fin N) :
    MeasurableSet {x : Fin N → Plane | Good R ε x i} := by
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
  haveI : Fintype P := hPfin.fintype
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
  haveI : CompactSpace O := isCompact_iff_compactSpace.mp hOc
  set Cl : (P → Fin N) → Set (Fin N → Plane) := fun pm =>
    {x | ∃ T : O, ∀ p : P, ‖x (pm p) - x i - (T : Plane →L[ℝ] Plane) (ev p.1)‖ ≤ min ε (aLJ / 4)}
    with hCl
  set Op : (P → Fin N) → Set (Fin N → Plane) := fun pm =>
    {x | ∀ j, ‖x j - x i‖ ≤ R → ∃ p : P, pm p = j} with hOp
  have hClc : ∀ pm, IsClosed (Cl pm) := by
    intro pm
    set Z : Set ((Fin N → Plane) × O) := {q | ∀ p : P,
      ‖q.1 (pm p) - q.1 i - (q.2 : Plane →L[ℝ] Plane) (ev p.1)‖ ≤ min ε (aLJ / 4)} with hZ
    have hZc : IsClosed Z := by
      have : Z = ⋂ p : P, {q : (Fin N → Plane) × O |
          ‖q.1 (pm p) - q.1 i - (q.2 : Plane →L[ℝ] Plane) (ev p.1)‖ ≤ min ε (aLJ / 4)} := by
        ext q; simp [hZ]
      rw [this]
      have hc : ∀ j : Fin N, Continuous fun q : (Fin N → Plane) × O => q.1 j :=
        fun j => (continuous_apply j).comp continuous_fst
      have hv : Continuous fun q : (Fin N → Plane) × O => (q.2 : Plane →L[ℝ] Plane) :=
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
  have hOpo : ∀ pm, IsOpen (Op pm) := by
    intro pm
    have : Op pm = ⋂ j : Fin N, {x : Fin N → Plane | ‖x j - x i‖ ≤ R → ∃ p : P, pm p = j} := by
      ext x; simp [hOp]
    rw [this]
    refine isOpen_iInter_of_finite fun j => ?_
    by_cases h : ∃ p : P, pm p = j
    · simp [h]
    · simp only [h, imp_false, not_le]
      exact isOpen_lt continuous_const (((continuous_apply j).sub (continuous_apply i)).norm)
  have e : {x : Fin N → Plane | Good R ε x i} = ⋃ pm : P → Fin N, Cl pm ∩ Op pm := by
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
      set pmx : ℤ × ℤ → Fin N := fun p => if h : p ∈ P then pm ⟨p, h⟩ else i with hpmx
      have hpm : ∀ p : P, pmx p.1 = pm p := fun p => by simp only [hpmx]; rw [dif_pos p.2]
      refine ⟨Q, pmx, fun p hp => ?_, fun j hj => ?_⟩
      · have := h1 ⟨p, hp⟩
        rw [hpm ⟨p, hp⟩]
        exact this
      · obtain ⟨p, e⟩ := h2 j hj
        exact ⟨p.1, p.2, (hpm p).trans e⟩
  rw [e]
  exact MeasurableSet.iUnion fun pm => (hClc pm).measurableSet.inter (hOpo pm).measurableSet

/-! ### Hard walls -/

/-- Lower bound for the partition function. -/
lemma partition_lower : ∃ K : ℝ, 0 < K ∧ ∀ (N : ℕ) (Λ : Set Plane) (c : Fin N → Plane)
    (β r : ℝ), 0 ≤ β → 0 ≤ r → r ≤ aLJ / 16 → (∀ i j, i ≠ j → aLJ / 2 ≤ ‖c i - c j‖) →
    (∀ i, Metric.closedBall (c i) r ⊆ Λ) →
    ENNReal.ofReal ((N.factorial : ℝ) * (π * r ^ 2) ^ N *
        Real.exp (-β * (excess c + K * N * r ^ 2 / 2))) ≤
      ∫⁻ x in Set.univ.pi (fun _ : Fin N => Λ), ENNReal.ofReal (Real.exp (-β * excess x)) := by
  classical
  have ha := aLJ_pos
  obtain ⟨K, hK, hsd⟩ := excess_second_diff
  refine ⟨K, hK, fun N Λ c β r hβ hr hra hsep hball => ?_⟩
  set f : (Fin N → Plane) → ℝ≥0∞ := fun x => ENNReal.ofReal (Real.exp (-β * excess x)) with hf
  have hfm : Measurable f :=
    (Real.measurable_exp.comp ((measurable_excess N).const_mul (-β))).ennreal_ofReal
  set B : Set (Fin N → Plane) := Set.univ.pi fun _ => Metric.closedBall 0 r with hB
  have hBm : MeasurableSet B := MeasurableSet.univ_pi fun _ => measurableSet_closedBall
  have hBvol : volume B = ENNReal.ofReal ((π * r ^ 2) ^ N) := by
    rw [hB, volume_pi_pi]
    simp only [EuclideanSpace.volume_closedBall_fin_two, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin]
    rw [ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_mul Real.pi_pos.le,
      ENNReal.ofReal_pow hr, mul_comm]
  set P : Equiv.Perm (Fin N) → Set (Fin N → Plane) := fun σ =>
    Set.univ.pi fun i => Metric.closedBall (c (σ i)) r with hP
  have hPm : ∀ σ, MeasurableSet (P σ) := fun σ =>
    MeasurableSet.univ_pi fun _ => measurableSet_closedBall
  set m : ℝ := (π * r ^ 2) ^ N * Real.exp (-β * (excess c + K * N * r ^ 2 / 2)) with hm
  -- one permutation
  have hone : ∀ σ, ENNReal.ofReal m ≤ ∫⁻ x in P σ, f x := by
    intro σ
    set cs : Fin N → Plane := fun i => c (σ i) with hcs
    have hcsx : excess cs = excess c := by
      unfold excess
      congr 1
      have h1 := sum_offdiag cs
      have h2 := sum_offdiag c
      have h3 : ∑ i, ∑ j ∈ Finset.univ.erase i, V ‖cs i - cs j‖ =
          ∑ i, ∑ j ∈ Finset.univ.erase i, V ‖c i - c j‖ := by
        rw [← Equiv.sum_comp σ (fun i => ∑ j ∈ Finset.univ.erase i, V ‖c i - c j‖)]
        refine Finset.sum_congr rfl fun i _ => ?_
        refine Finset.sum_equiv σ (fun j => ?_) (fun j _ => rfl)
        simp [σ.injective.ne_iff]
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
    set e0 : ℝ≥0∞ := ENNReal.ofReal (Real.exp (-β * (excess c + K * N * r ^ 2 / 2))) with he0
    have hpt : ∀ u ∈ B, 2 * e0 ≤ f (cs + u) + f (cs - u) := by
      intro u hu
      have hun : ∀ i, ‖u i‖ ≤ r := fun i => by
        have := hu i (Set.mem_univ _)
        rwa [Metric.mem_closedBall, dist_zero_right] at this
      have h1 := hsd N cs u r (fun i j h => hsep _ _ (σ.injective.ne h)) hr hra hun
      rw [hcsx] at h1
      simp only [hf, he0]
      rw [two_mul, ← ENNReal.ofReal_add (Real.exp_pos _).le (Real.exp_pos _).le,
        ← ENNReal.ofReal_add (Real.exp_pos _).le (Real.exp_pos _).le]
      refine ENNReal.ofReal_le_ofReal ?_
      set p := excess (cs + u)
      set q := excess (cs - u)
      set t := excess c + K * N * r ^ 2 / 2 with ht
      have h2 : p + q ≤ 2 * t := by rw [ht]; linarith
      -- convexity of the exponential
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
      have h3 : ∫⁻ _ in B, 2 * e0 ≤ ∫⁻ u in B, (f (cs + u) + f (cs - u)) := by
        refine lintegral_mono_ae ((ae_restrict_iff' hBm).mpr (ae_of_all _ hpt))
      rw [setLIntegral_const, lintegral_add_left (show Measurable fun u => f (cs + u) from
        hfm.comp (measurable_const_add cs)), ← hneg, ← two_mul] at h3
      exact h3
    rw [mul_assoc] at h2
    have h4 := (ENNReal.mul_le_mul_iff_right two_ne_zero ENNReal.ofNat_ne_top).mp h2
    rw [hshift]
    refine le_trans (le_of_eq ?_) h4
    rw [hm, he0, hBvol, mul_comm ((π * r ^ 2) ^ N), ENNReal.ofReal_mul (Real.exp_pos _).le]
  -- disjointness
  have hdisj : Pairwise (Function.onFun (AEDisjoint volume) P) := by
    intro σ τ hστ
    rcases eq_or_lt_of_le hr with h0 | h0
    · refine measure_mono_null Set.inter_subset_left ?_
      have hN : 0 < N := by
        refine Nat.pos_of_ne_zero fun h => hστ ?_
        subst h; exact Subsingleton.elim _ _
      change volume (Set.univ.pi fun i => Metric.closedBall (c (σ i)) r) = 0
      rw [volume_pi_pi]
      refine Finset.prod_eq_zero (Finset.mem_univ ⟨0, hN⟩) ?_
      rw [EuclideanSpace.volume_closedBall_fin_two, ← h0]
      simp
    refine Disjoint.aedisjoint (Set.disjoint_left.mpr fun x h1 h2 => hστ ?_)
    refine Equiv.ext fun i => ?_
    by_contra hne
    have a1 := h1 i (Set.mem_univ _)
    have a2 := h2 i (Set.mem_univ _)
    rw [Metric.mem_closedBall, dist_eq_norm] at a1 a2
    have a3 := norm_sub_le_norm_sub_add_norm_sub (c (σ i)) (x i) (c (τ i))
    rw [norm_sub_rev (c (σ i)) (x i)] at a3
    have a4 := hsep _ _ hne
    linarith
  have hsub : (⋃ σ, P σ) ⊆ Set.univ.pi fun _ : Fin N => Λ := by
    intro x hx
    obtain ⟨σ, hσ⟩ := Set.mem_iUnion.mp hx
    exact fun i _ => hball (σ i) (hσ i (Set.mem_univ _))
  have h1 : ∑ σ : Equiv.Perm (Fin N), ∫⁻ x in P σ, f x ≤
      ∫⁻ x in Set.univ.pi (fun _ : Fin N => Λ), f x := by
    refine le_trans (le_of_eq ?_) (lintegral_mono_set hsub)
    rw [lintegral_iUnion₀ (fun σ => (hPm σ).nullMeasurableSet) hdisj, tsum_fintype]
  refine le_trans (le_of_eq ?_) ((Finset.sum_le_sum fun σ _ => hone σ).trans h1)
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul,
    hm, mul_assoc, ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]

/-- The cells met by a hard-wall container are few. -/
lemma cells_of_area (κ : ℝ) (hκ : 0 ≤ κ) (N : ℕ) (Λ : Set Plane)
    (h : volume (Metric.cthickening aLJ Λ) ≤ ENNReal.ofReal (κ * N)) :
    ∃ M : Finset (ℤ × ℤ), (∀ z ∈ Λ, cellIdx (aLJ / 2) z ∈ M) ∧
      (M.card : ℝ) ≤ 4 * κ / aLJ ^ 2 * N := by
  classical
  have ha := aLJ_pos
  have ha2 : 0 < aLJ ^ 2 := by positivity
  set S : Set (ℤ × ℤ) := cellIdx (aLJ / 2) '' Λ with hS
  have hsub : ∀ k ∈ S, cellSet k ⊆ Metric.cthickening aLJ Λ := by
    rintro k ⟨z, hz, rfl⟩ w hw
    refine Metric.mem_cthickening_of_dist_le w z aLJ Λ hz ?_
    have h1 := norm_sq_lt_of_cellIdx_eq (show 0 < aLJ / 2 by positivity) hw
    rw [dist_eq_norm]
    refine (pow_le_pow_iff_left₀ (norm_nonneg _) ha.le two_ne_zero).mp ?_
    nlinarith
  have hbound : ∀ F : Finset (ℤ × ℤ), ↑F ⊆ S → (F.card : ℝ) ≤ 4 * κ / aLJ ^ 2 * N := by
    intro F hF
    have hd : Set.PairwiseDisjoint (↑F : Set (ℤ × ℤ)) cellSet := by
      intro k _ l _ hkl
      exact Set.disjoint_left.mpr fun z h1 h2 => hkl (h1.symm.trans h2)
    have h1 : ∑ k ∈ F, volume (cellSet k) ≤ ENNReal.ofReal (κ * N) := by
      rw [← measure_biUnion_finset hd (fun k _ => measurableSet_cellSet k)]
      refine le_trans (measure_mono ?_) h
      exact Set.iUnion₂_subset fun k hk => hsub k (hF hk)
    simp only [volume_cellSet, Finset.sum_const, nsmul_eq_mul] at h1
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _),
      ENNReal.ofReal_le_ofReal_iff (mul_nonneg hκ (Nat.cast_nonneg _))] at h1
    rw [div_mul_eq_mul_div, le_div_iff₀ ha2]
    linarith [show (F.card : ℝ) * (aLJ / 2) ^ 2 = F.card * aLJ ^ 2 / 4 by ring]
  have hfin : S.Finite := by
    by_contra hinf
    obtain ⟨F, hF, hFc⟩ := Set.Infinite.exists_subset_card_eq hinf
      (⌊4 * κ / aLJ ^ 2 * N⌋₊ + 1)
    have h1 := hbound F hF
    rw [hFc] at h1
    push_cast at h1
    linarith [Nat.lt_floor_add_one (4 * κ / aLJ ^ 2 * (N : ℝ))]
  refine ⟨hfin.toFinset, fun z hz => ?_, hbound _ (by rw [hfin.coe_toFinset])⟩
  rw [hfin.mem_toFinset]
  exact ⟨z, hz, rfl⟩

lemma le_exp_bound (y M : ℝ) : y ≤ Real.exp (y - M) + (M - 1) := by
  have := Real.add_one_le_exp (y - M)
  linarith

/-- Hard walls, under `AuxData` and the quadratic contact premise. -/
theorem hardWallGibbs_of_aux (D : AuxData) (hq : QuadContact D) : HardWallGibbs := by
  classical
  intro R ε κ hR hε hκ
  have ha := aLJ_pos
  have ha2 : 0 < aLJ ^ 2 := by positivity
  obtain ⟨A, t0, hA, ht0, hup⟩ := volume_bound D hq
  obtain ⟨K, hK, hlow⟩ := partition_lower
  obtain ⟨C1, hC1, hS1⟩ := localOrder_of_aux D R ε hR hε
  set A1 : ℝ := A * (4 * κ / aLJ ^ 2) * 2 with hA1
  have hA10 : 0 < A1 := by positivity
  set A2 : ℝ := max 0 (Real.log (A1 * Real.exp 1 / π)) + K / 2 with hA2
  have hA20 : 0 ≤ A2 := by
    have := le_max_left (0 : ℝ) (Real.log (A1 * Real.exp 1 / π))
    positivity
  refine ⟨max (2 * t0) (256 / aLJ ^ 2 + 1), 2 * C1 * (A2 + 1 + κ), by positivity, by positivity,
    fun β hβ N hN Λ hΛ => ?_⟩
  obtain ⟨hΛm, hΛv, c, hcsep, hdcu0, hΛb⟩ := hΛ
  have hβ0 : 0 < β := lt_of_lt_of_le (by positivity) ((le_max_right _ _).trans hβ)
  have hβt : t0 ≤ β / 2 := by linarith [(le_max_left (2 * t0) (256 / aLJ ^ 2 + 1)).trans hβ]
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  set r : ℝ := Real.sqrt β⁻¹ with hr
  have hr0 : 0 < r := Real.sqrt_pos.mpr (inv_pos.mpr hβ0)
  have hr2 : r ^ 2 = β⁻¹ := Real.sq_sqrt (inv_nonneg.mpr hβ0.le)
  have hra : r ≤ aLJ / 16 := by
    refine (pow_le_pow_iff_left₀ hr0.le (by positivity) two_ne_zero).mp ?_
    rw [hr2, inv_le_iff_one_le_mul₀ hβ0, div_pow]
    have h1 : 256 / aLJ ^ 2 ≤ β := by
      linarith [(le_max_right (2 * t0) (256 / aLJ ^ 2 + 1)).trans hβ]
    rw [div_le_iff₀ ha2] at h1
    have e : aLJ ^ 2 / 16 ^ 2 * β = β * aLJ ^ 2 / 256 := by ring
    rw [e, le_div_iff₀ (by norm_num : (0:ℝ) < 256)]
    linarith
  have hball : ∀ i, Metric.closedBall (c i) r ⊆ Λ := fun i =>
    (Metric.closedBall_subset_closedBall (by linarith)).trans (hΛb i)
  set dc := excess c with hdc
  have hcinj : Function.Injective c := by
    intro i j e
    by_contra h
    have := hcsep i j h
    rw [e, sub_self, norm_zero] at this
    linarith
  have hdc0 : 0 ≤ dc := excess_nonneg D hcinj
  have hdcu : dc ≤ κ * Real.sqrt N := hdcu0
  set Ω : Set (Fin N → Plane) := Set.univ.pi fun _ => Λ with hΩ
  set Z : ℝ → ℝ≥0∞ := fun t => ∫⁻ x in Ω, ENNReal.ofReal (Real.exp (-t * excess x)) with hZ
  -- lower and upper bounds
  set zl : ℝ := (N.factorial : ℝ) * (π * r ^ 2) ^ N *
    Real.exp (-β * (dc + K * N * r ^ 2 / 2)) with hzl
  have hzl0 : 0 < zl := by
    have := Nat.factorial_pos N
    positivity
  have hZlow : ENNReal.ofReal zl ≤ Z β := hlow N Λ c β r hβ0.le hr0.le hra hcsep hball
  obtain ⟨M, hMΛ, hMc⟩ := cells_of_area κ hκ.le N Λ hΛv
  set zu : ℝ := (A1 * N / β) ^ N with hzu
  have hZup : Z (β / 2) ≤ ENNReal.ofReal zu := by
    refine (hup (β / 2) hβt N Λ M hMΛ).trans (ENNReal.ofReal_le_ofReal ?_)
    refine pow_le_pow_left₀ (by positivity) ?_ N
    have h1 := mul_le_mul_of_nonneg_left hMc hA.le
    have e : A1 * N / β = A * (4 * κ / aLJ ^ 2 * N) / (β / 2) := by rw [hA1]; field_simp
    rw [e]
    exact div_le_div_of_nonneg_right h1 (by positivity)
  set Mx : ℝ := N * A2 + β * dc + 1 with hMx
  have hMx1 : 1 ≤ Mx := by
    have h1 : 0 ≤ (N : ℝ) * A2 := mul_nonneg hN'.le hA20
    have h2 : 0 ≤ β * dc := mul_nonneg hβ0.le hdc0
    linarith
  have hratio : zu ≤ Real.exp Mx * zl := by
    have hNf : (N : ℝ) ^ N * Real.exp (-(N : ℝ)) ≤ N.factorial := by
      have h := Real.pow_div_factorial_le_exp (N : ℝ) hN'.le N
      rw [div_le_iff₀ (by exact_mod_cast Nat.factorial_pos N)] at h
      rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _), mul_comm (N.factorial : ℝ)]
      exact h
    have e1 : π * r ^ 2 = π / β := by rw [hr2, div_eq_mul_inv]
    have e2 : -β * (dc + K * N * r ^ 2 / 2) = -(β * dc) - N * (K / 2) := by
      rw [hr2]; field_simp; ring
    have hlog : A1 * Real.exp 1 / π ≤ Real.exp (A2 - K / 2) := by
      have h1 : 0 < A1 * Real.exp 1 / π := by positivity
      have h2 : Real.log (A1 * Real.exp 1 / π) ≤ A2 - K / 2 := by
        rw [hA2]; linarith [le_max_right (0 : ℝ) (Real.log (A1 * Real.exp 1 / π))]
      have := Real.exp_le_exp.mpr h2
      rwa [Real.exp_log h1] at this
    have h3 := pow_le_pow_left₀ (by positivity) hlog N
    rw [← Real.exp_nat_mul] at h3
    have h4 : (A1 * N / β) ^ N = (A1 * Real.exp 1 / π) ^ N *
        ((N : ℝ) ^ N * Real.exp (-(N : ℝ)) * (π / β) ^ N) := by
      have e3 : Real.exp (-(N : ℝ)) = (Real.exp 1)⁻¹ ^ N := by
        rw [← Real.exp_neg, ← Real.exp_nat_mul]; congr 1; ring
      rw [e3, ← mul_pow, ← mul_pow, ← mul_pow]
      congr 1
      have := Real.exp_pos (1 : ℝ)
      have := Real.pi_pos
      field_simp
    have h5 : (A1 * N / β) ^ N ≤ Real.exp (N * (A2 - K / 2)) *
        ((N.factorial : ℝ) * (π / β) ^ N) := by
      rw [h4]
      exact mul_le_mul h3 (mul_le_mul_of_nonneg_right hNf (by positivity)) (by positivity)
        (Real.exp_pos _).le
    have e4 : Real.exp Mx * zl = Real.exp (N * (A2 - K / 2) + 1) *
        ((N.factorial : ℝ) * (π / β) ^ N) := by
      have e5 : Real.exp Mx * Real.exp (-(β * dc) - N * (K / 2)) =
          Real.exp (N * (A2 - K / 2) + 1) := by
        rw [← Real.exp_add, hMx]; congr 1; ring
      rw [hzl, e1, e2, ← e5]; ring
    rw [hzu, e4]
    refine h5.trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by linarith))
      (by positivity))
  have hZpos : Z β ≠ 0 := by
    intro h
    rw [h] at hZlow
    exact absurd (le_antisymm hZlow zero_le) (ENNReal.ofReal_pos.mpr hzl0).ne'
  have hfm : ∀ t : ℝ, Measurable fun x : Fin N → Plane =>
      ENNReal.ofReal (Real.exp (-t * excess x)) := fun t =>
    (Real.measurable_exp.comp ((measurable_excess N).const_mul (-t))).ennreal_ofReal
  have hZfin : Z β ≠ ⊤ := by
    refine ne_top_of_le_ne_top (b := Z (β / 2)) (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hZup) ?_
    have h1 : ∀ᵐ x ∂(volume.restrict Ω), Function.Injective x :=
      ae_restrict_of_ae (ae_iff.mpr (volume_not_injective N))
    refine lintegral_mono_ae ?_
    filter_upwards [h1] with x hx
    refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_)
    have := mul_le_mul_of_nonneg_right (show β / 2 ≤ β by linarith) (excess_nonneg D hx)
    linarith
  have hrel : Z (β / 2) ≤ ENNReal.ofReal (Real.exp Mx) * Z β := by
    refine hZup.trans ((ENNReal.ofReal_le_ofReal hratio).trans ?_)
    rw [ENNReal.ofReal_mul (Real.exp_pos _).le]
    exact mul_le_mul_right hZlow _
  -- the Gibbs weight
  set e0 : ℝ≥0∞ := ENNReal.ofReal (Real.exp (-β * (N * eTri))) with he0
  have he0p : e0 ≠ 0 := (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne'
  have he0t : e0 ≠ ⊤ := ENNReal.ofReal_ne_top
  have hw : ∀ x : Fin N → Plane, ENNReal.ofReal (Real.exp (-β * energy x)) =
      e0 * ENNReal.ofReal (Real.exp (-β * excess x)) := by
    intro x
    rw [he0, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
    congr 2
    unfold excess; ring
  have hgw : ∀ s : Set (Fin N → Plane), MeasurableSet s → gibbsWeight β Λ N s =
      e0 * ∫⁻ x in Ω, s.indicator (fun x => ENNReal.ofReal (Real.exp (-β * excess x))) x := by
    intro s hs
    unfold gibbsWeight
    rw [withDensity_apply _ hs, ← lintegral_indicator hs,
      ← lintegral_const_mul _ ((hfm β).indicator hs)]
    refine lintegral_congr fun x => ?_
    by_cases h : x ∈ s
    · rw [Set.indicator_of_mem h, Set.indicator_of_mem h, hw]
    · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem h, mul_zero]
  have htot : gibbsWeight β Λ N Set.univ = e0 * Z β := by
    rw [hgw _ MeasurableSet.univ]
    simp [hZ]
  have hprob : IsProbabilityMeasure (gibbs β Λ N) := by
    refine ⟨?_⟩
    unfold gibbs
    rw [Measure.smul_apply, smul_eq_mul, htot]
    exact ENNReal.inv_mul_cancel (mul_ne_zero he0p hZpos) (ENNReal.mul_ne_top he0t hZfin)
  refine ⟨hprob, ?_⟩
  -- expected excess
  set f : (Fin N → Plane) → ℝ≥0∞ := fun x => ENNReal.ofReal (Real.exp (-β * excess x)) with hf
  have hE : ∫⁻ x in Ω, ENNReal.ofReal (excess x) * f x ≤
      ENNReal.ofReal (2 * Mx / β) * Z β := by
    have h1 : ∀ᵐ x ∂(volume.restrict Ω), ENNReal.ofReal (excess x) * f x ≤
        ENNReal.ofReal (2 / β * Real.exp (-Mx)) *
            ENNReal.ofReal (Real.exp (-(β / 2) * excess x)) +
          ENNReal.ofReal (2 / β * (Mx - 1)) * f x := by
      have h2 : ∀ᵐ x ∂(volume.restrict Ω), Function.Injective x :=
        ae_restrict_of_ae (ae_iff.mpr (volume_not_injective N))
      filter_upwards [h2] with x hx
      have hex := excess_nonneg D hx
      have m1 : 0 ≤ Mx - 1 := by linarith
      simp only [hf]
      rw [← ENNReal.ofReal_mul hex, ← ENNReal.ofReal_mul (by positivity),
        ← ENNReal.ofReal_mul (mul_nonneg (by positivity) m1),
        ← ENNReal.ofReal_add (by positivity)
          (mul_nonneg (mul_nonneg (by positivity) m1) (Real.exp_pos _).le)]
      refine ENNReal.ofReal_le_ofReal ?_
      have h3 := le_exp_bound (β / 2 * excess x) Mx
      have h4 := mul_le_mul_of_nonneg_left h3 (show 0 ≤ 2 / β by positivity)
      have e1 : 2 / β * (β / 2 * excess x) = excess x := by field_simp
      rw [e1] at h4
      have h5 := mul_le_mul_of_nonneg_right h4 (Real.exp_pos (-β * excess x)).le
      have e2 : Real.exp (β / 2 * excess x - Mx) * Real.exp (-β * excess x) =
          Real.exp (-Mx) * Real.exp (-(β / 2) * excess x) := by
        rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
      have e3 : 2 / β * (Real.exp (β / 2 * excess x - Mx) + (Mx - 1)) *
          Real.exp (-β * excess x) =
          2 / β * Real.exp (-Mx) * Real.exp (-(β / 2) * excess x) +
            2 / β * (Mx - 1) * Real.exp (-β * excess x) := by
        linear_combination (2 / β) * e2
      linarith
    refine (lintegral_mono_ae h1).trans ?_
    rw [lintegral_add_left ((hfm (β / 2)).const_mul _), lintegral_const_mul _ (hfm (β / 2)),
      lintegral_const_mul _ (hfm β)]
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
  -- sum of the probabilities
  have hbad : ∀ i : Fin N, MeasurableSet {x : Fin N → Plane | ¬ Good R ε x i} :=
    fun i => (measurableSet_good R ε i).compl
  have hsum : ∑ i, ∫⁻ x in Ω, {x : Fin N → Plane | ¬ Good R ε x i}.indicator f x ≤
      ENNReal.ofReal (C1 * (2 * Mx / β)) * Z β := by
    rw [← lintegral_finsetSum _ (fun i _ => (hfm β).indicator (hbad i))]
    have h1 : ∀ᵐ x ∂(volume.restrict Ω),
        ∑ i, {x : Fin N → Plane | ¬ Good R ε x i}.indicator f x ≤
          ENNReal.ofReal C1 * (ENNReal.ofReal (excess x) * f x) := by
      have h2 : ∀ᵐ x ∂(volume.restrict Ω), Function.Injective x :=
        ae_restrict_of_ae (ae_iff.mpr (volume_not_injective N))
      filter_upwards [h2] with x hx
      have e : ∑ i, {x : Fin N → Plane | ¬ Good R ε x i}.indicator f x =
          (nBad R ε x : ℝ≥0∞) * f x := by
        have e1 : ∀ i, {x : Fin N → Plane | ¬ Good R ε x i}.indicator f x =
            if ¬ Good R ε x i then f x else 0 := fun i => by
          by_cases h : Good R ε x i
          · rw [Set.indicator_of_notMem (by simpa using h), if_neg (not_not.mpr h)]
          · rw [Set.indicator_of_mem (by simpa using h), if_pos h]
        simp only [e1]
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
        unfold nBad
        rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
      rw [e, ← mul_assoc, ← ENNReal.ofReal_mul hC1.le, ← ENNReal.ofReal_natCast]
      exact mul_le_mul_left (ENNReal.ofReal_le_ofReal (hS1 N x hx)) _
    refine (lintegral_mono_ae h1).trans ?_
    have hm : Measurable fun x => ENNReal.ofReal (excess x) * f x :=
      ((measurable_excess N).ennreal_ofReal).mul (hfm β)
    rw [lintegral_const_mul _ hm, ENNReal.ofReal_mul hC1.le, mul_assoc]
    exact mul_le_mul_right hE _
  have hfinal : C1 * (2 * Mx / β) ≤ 2 * C1 * (A2 + 1 + κ) * (1 / β + 1 / Real.sqrt N) * N := by
    have hsN : 0 < Real.sqrt N := Real.sqrt_pos.mpr hN'
    have e1 : (N : ℝ) / Real.sqrt N = Real.sqrt N := Real.div_sqrt
    have h1 : Mx / β ≤ (N * (A2 + 1)) / β + κ * Real.sqrt N := by
      have h2 : Mx ≤ N * (A2 + 1) + β * dc := by
        have : (1 : ℝ) ≤ N := by exact_mod_cast hN
        rw [hMx]; linarith [show (N : ℝ) * (A2 + 1) = N * A2 + N by ring]
      refine (div_le_div_of_nonneg_right h2 hβ0.le).trans ?_
      rw [add_div, mul_div_assoc β, mul_div_cancel₀ _ hβ0.ne']
      linarith
    have h3 : (N * (A2 + 1)) / β + κ * Real.sqrt N ≤
        (A2 + 1 + κ) * (1 / β + 1 / Real.sqrt N) * N := by
      have e2 : (A2 + 1 + κ) * (1 / β + 1 / Real.sqrt N) * N =
          (A2 + 1 + κ) * (N / β) + (A2 + 1 + κ) * Real.sqrt N := by
        have h9 : (1 / Real.sqrt N) * N = Real.sqrt N := by rw [one_div, inv_mul_eq_div, e1]
        calc (A2 + 1 + κ) * (1 / β + 1 / Real.sqrt N) * N
            = (A2 + 1 + κ) * (N / β) + (A2 + 1 + κ) * ((1 / Real.sqrt N) * N) := by ring
          _ = _ := by rw [h9]
      rw [e2]
      have h4 : (N * (A2 + 1)) / β ≤ (A2 + 1 + κ) * (N / β) := by
        rw [mul_comm (N : ℝ), mul_div_assoc]
        exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      have h5 : κ * Real.sqrt N ≤ (A2 + 1 + κ) * Real.sqrt N :=
        mul_le_mul_of_nonneg_right (by linarith) hsN.le
      linarith
    have h6 := mul_le_mul_of_nonneg_left (h1.trans h3) (show 0 ≤ 2 * C1 by positivity)
    have e3 : C1 * (2 * Mx / β) = 2 * C1 * (Mx / β) := by ring
    linarith [show 2 * C1 * ((A2 + 1 + κ) * (1 / β + 1 / Real.sqrt N) * N) =
      2 * C1 * (A2 + 1 + κ) * (1 / β + 1 / Real.sqrt N) * N by ring]
  have hgibbs : ∀ i, gibbs β Λ N {x | ¬ Good R ε x i} =
      (Z β)⁻¹ * ∫⁻ x in Ω, {x : Fin N → Plane | ¬ Good R ε x i}.indicator f x := by
    intro i
    unfold gibbs
    rw [Measure.smul_apply, smul_eq_mul, htot, hgw _ (hbad i),
      ENNReal.mul_inv (Or.inl he0p) (Or.inl he0t), mul_mul_mul_comm,
      ENNReal.inv_mul_cancel he0p he0t, one_mul]
  simp only [hgibbs]
  rw [← Finset.mul_sum]
  refine (mul_le_mul_right hsum _).trans ?_
  rw [mul_comm (ENNReal.ofReal _) (Z β), ← mul_assoc, ENNReal.inv_mul_cancel hZpos hZfin, one_mul]
  exact ENNReal.ofReal_le_ofReal hfinal

/-- The hypotheses on the container are satisfiable. -/
theorem hardWall_exists : HardWallExists := by
  have ha := aLJ_pos
  obtain ⟨C3, hC3, hC3b⟩ := excess_refConf_le
  set κ : ℝ := max (π * (3 * aLJ) ^ 2) C3 with hκ
  refine ⟨κ, lt_of_lt_of_le hC3 (le_max_right _ _), fun N hN => ?_⟩
  set Λ : Set Plane := ⋃ k : Fin N, Metric.closedBall (refConf N k) (aLJ / 4) with hΛ
  have hΛc : IsCompact Λ := isCompact_iUnion fun k => isCompact_closedBall _ _
  refine ⟨Λ, hΛc, hΛc.isClosed.measurableSet, ?_, refConf N, fun i j h => ?_,
    (hC3b N hN).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.sqrt_nonneg _)),
    fun k => Set.subset_iUnion (fun k => Metric.closedBall (refConf N k) (aLJ / 4)) k⟩
  swap
  · have h1 : aLJ ≤ ‖refConf N i - refConf N j‖ := by
      rw [refConf, refConf, ← ev_sub]
      exact aLJ_le_norm_ev (sub_ne_zero.mpr fun e => h (refIdx_injective e))
    linarith
  have hsub : Metric.cthickening aLJ Λ ⊆ ⋃ k : Fin N, Metric.closedBall (refConf N k) (3 * aLJ) := by
    intro z hz
    rw [hΛc.cthickening_eq_biUnion_closedBall ha.le] at hz
    obtain ⟨w, hw, hzw⟩ := Set.mem_iUnion₂.mp hz
    obtain ⟨k, hk⟩ := Set.mem_iUnion.mp hw
    refine Set.mem_iUnion.mpr ⟨k, ?_⟩
    rw [Metric.mem_closedBall] at hzw hk ⊢
    linarith [dist_triangle z w (refConf N k)]
  refine (measure_mono hsub).trans ((measure_iUnion_fintype_le _ _).trans ?_)
  simp only [EuclideanSpace.volume_closedBall_fin_two, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  have h1 : (N : ℝ≥0∞) * (ENNReal.ofReal (3 * aLJ) ^ 2 * ENNReal.ofReal π) =
      ENNReal.ofReal (π * (3 * aLJ) ^ 2 * N) := by
    rw [← ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    congr 1; ring
  refine le_trans (le_of_eq h1) (ENNReal.ofReal_le_ofReal
    (mul_le_mul_of_nonneg_right (le_max_left _ _) (Nat.cast_nonneg _)))

end LJ.Local
