import LJLocal.Statement
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Lebesgue.Map
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Lemma 9.3 (abstract form): lower bound for a partition function

`Φ` is a permutation invariant function of `N` points whose second difference around `c` is
bounded by a quadratic form.  Averaging over `N` independent uniform points of a disc gives
`∫ e^{-βΦ} ≥ N! (π r²)^N e^{-β (Φ(c) + C₂ N r²)}`.
-/

open MeasureTheory
open scoped Real ENNReal

namespace LJ.Local

open LJ

variable {N : ℕ}

/-- The product of discs. -/
def discs (N : ℕ) (r : ℝ) : Set (Fin N → Plane) := Set.univ.pi fun _ => Metric.closedBall 0 r

lemma measurableSet_discs (r : ℝ) : MeasurableSet (discs N r) :=
  MeasurableSet.univ_pi fun _ => measurableSet_closedBall

lemma volume_disc {r : ℝ} (hr : 0 ≤ r) (c : Plane) :
    volume (Metric.closedBall c r) = ENNReal.ofReal (π * r ^ 2) := by
  rw [EuclideanSpace.volume_closedBall_fin_two, ENNReal.ofReal_mul Real.pi_pos.le,
    ENNReal.ofReal_pow hr, mul_comm]

lemma volume_discs {r : ℝ} (hr : 0 ≤ r) :
    volume (discs N r) = ENNReal.ofReal ((π * r ^ 2) ^ N) := by
  rw [discs, volume_pi_pi]
  simp only [volume_disc hr, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [ENNReal.ofReal_pow (by positivity)]

/-- `∫_{B_r} |z|² = (r²/2) |B_r|`, as an upper bound. -/
lemma lintegral_disc_sq {r : ℝ} (hr : 0 ≤ r) :
    ∫⁻ z in Metric.closedBall (0 : Plane) r, ENNReal.ofReal (‖z‖ ^ 2) ≤
      ENNReal.ofReal (r ^ 2 / 2 * (π * r ^ 2)) := by
  have hint : IntegrableOn (fun z : Plane => ‖z‖ ^ 2) (Metric.closedBall 0 r) volume :=
    ((continuous_norm.pow 2).continuousOn).integrableOn_compact (isCompact_closedBall _ _)
  rw [← ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun z => by positivity)]
  refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
  rw [← integral_indicator measurableSet_closedBall]
  have e : (Metric.closedBall (0 : Plane) r).indicator (fun z => ‖z‖ ^ 2) =
      fun z => (Set.Iic r).indicator (fun y : ℝ => y ^ 2) ‖z‖ := by
    funext z
    by_cases h : ‖z‖ ≤ r
    · rw [Set.indicator_of_mem (by simpa using h), Set.indicator_of_mem (by simpa using h)]
    · rw [Set.indicator_of_notMem (by simpa using h), Set.indicator_of_notMem (by simpa using h)]
  rw [e, integral_fun_norm_addHaar volume (fun y : ℝ => (Set.Iic r).indicator (fun y => y ^ 2) y)]
  have hdim : Module.finrank ℝ Plane = 2 := by simp
  have hball : volume.real (Metric.ball (0 : Plane) 1) = π := by
    rw [Measure.real, EuclideanSpace.volume_ball_fin_two]
    simp [Real.pi_pos.le]
  rw [hdim, hball]
  have e2 : ∫ y in Set.Ioi (0 : ℝ), y ^ (2 - 1) • (Set.Iic r).indicator (fun y => y ^ 2) y =
      r ^ 4 / 4 := by
    have e3 : (fun y : ℝ => y ^ (2 - 1) • (Set.Iic r).indicator (fun y => y ^ 2) y) =
        (Set.Iic r).indicator fun y => y ^ 3 := by
      funext y
      by_cases h : y ∈ Set.Iic r
      · rw [Set.indicator_of_mem h, Set.indicator_of_mem h, smul_eq_mul]; ring
      · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem h, smul_zero]
    rw [e3, setIntegral_indicator measurableSet_Iic, Set.Ioi_inter_Iic,
      ← intervalIntegral.integral_of_le hr, integral_pow]
    norm_num
  rw [e2, nsmul_eq_mul, smul_eq_mul]
  push_cast
  ring

lemma measurable_nsq : Measurable fun z : Plane => ENNReal.ofReal (‖z‖ ^ 2) :=
  (measurable_norm.pow_const 2).ennreal_ofReal

lemma restrict_discs (r : ℝ) : (volume : Measure (Fin N → Plane)).restrict (discs N r) =
    Measure.pi fun _ => volume.restrict (Metric.closedBall 0 r) := by
  rw [discs, volume_pi, Measure.restrict_pi_pi]

lemma lintegral_discs_sq {r : ℝ} (hr : 0 ≤ r) (i : Fin N) :
    ∫⁻ u in discs N r, ENNReal.ofReal (‖u i‖ ^ 2) ≤
      ENNReal.ofReal (r ^ 2 / 2) * volume (discs N r) := by
  classical
  have h1 : ∫⁻ u in discs N r, ENNReal.ofReal (‖u i‖ ^ 2) =
      ∫⁻ z, ENNReal.ofReal (‖z‖ ^ 2) ∂(((volume : Measure (Fin N → Plane)).restrict
        (discs N r)).map (Function.eval i)) :=
    (lintegral_map measurable_nsq (measurable_pi_apply i)).symm
  rw [h1, restrict_discs, Measure.pi_map_eval, lintegral_smul_measure, smul_eq_mul]
  refine (mul_le_mul_right (lintegral_disc_sq hr) _).trans (le_of_eq ?_)
  rw [ENNReal.ofReal_mul (by positivity), ← volume_disc hr (0 : Plane), discs, volume_pi_pi,
    ← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
  simp only [Measure.restrict_apply MeasurableSet.univ, Set.univ_inter]
  ring

/-- Two independent points: the mixed term vanishes. -/
lemma lintegral_discs_sub {r : ℝ} (hr : 0 ≤ r) {i j : Fin N} (hij : i ≠ j) :
    ∫⁻ u in discs N r, ENNReal.ofReal (‖u i - u j‖ ^ 2) ≤
      ENNReal.ofReal (r ^ 2) * volume (discs N r) := by
  classical
  set f : (k : Fin N) → Plane → Plane := fun k z => if k = i then -z else z with hf
  have hmp : MeasurePreserving (fun (u : Fin N → Plane) k => f k (u k))
      ((volume : Measure (Fin N → Plane)).restrict (discs N r))
      ((volume : Measure (Fin N → Plane)).restrict (discs N r)) := by
    rw [restrict_discs]
    refine measurePreserving_pi _ _ fun k => ?_
    by_cases hk : k = i
    · have e : f k = fun z => -z := by funext z; simp [hf, hk]
      rw [e]
      have h1 := (Measure.measurePreserving_neg (volume : Measure Plane)).restrict_preimage
        (measurableSet_closedBall (x := (0 : Plane)) (ε := r))
      have e2 : (fun z : Plane => -z) ⁻¹' Metric.closedBall 0 r = Metric.closedBall 0 r := by
        ext z; simp
      rwa [e2] at h1
    · have e : f k = id := by funext z; simp [hf, hk]
      rw [e]; exact MeasurePreserving.id _
  have hm : ∀ s : ℝ, Measurable fun u : Fin N → Plane => ENNReal.ofReal (‖u i + s • u j‖ ^ 2) :=
    fun s => measurable_nsq.comp ((measurable_pi_apply i).add ((measurable_pi_apply j).const_smul s))
  have h1 : ∫⁻ u in discs N r, ENNReal.ofReal (‖u i + u j‖ ^ 2) =
      ∫⁻ u in discs N r, ENNReal.ofReal (‖u i - u j‖ ^ 2) := by
    have h2 := hmp.lintegral_comp (hm 1)
    simp only [one_smul] at h2
    rw [← h2]
    refine lintegral_congr fun u => ?_
    have e1 : f i (u i) = -u i := by simp [hf]
    have e2 : f j (u j) = u j := by simp [hf, hij.symm]
    rw [e1, e2, neg_add_eq_sub, norm_sub_rev]
  have h2 : (∫⁻ u in discs N r, ENNReal.ofReal (‖u i - u j‖ ^ 2)) +
      (∫⁻ u in discs N r, ENNReal.ofReal (‖u i - u j‖ ^ 2)) =
      2 * ((∫⁻ u in discs N r, ENNReal.ofReal (‖u i‖ ^ 2)) +
        (∫⁻ u in discs N r, ENNReal.ofReal (‖u j‖ ^ 2))) := by
    nth_rewrite 2 [← h1]
    have hmi : ∀ k : Fin N, Measurable fun u : Fin N → Plane => ENNReal.ofReal (‖u k‖ ^ 2) :=
      fun k => measurable_nsq.comp (measurable_pi_apply k)
    have hms : Measurable fun u : Fin N → Plane => ENNReal.ofReal (‖u i - u j‖ ^ 2) :=
      measurable_nsq.comp ((measurable_pi_apply i).sub (measurable_pi_apply j))
    rw [← lintegral_add_left hms, ← lintegral_add_left (hmi i),
      ← lintegral_const_mul _ (show Measurable fun u : Fin N → Plane =>
        ENNReal.ofReal (‖u i‖ ^ 2) + ENNReal.ofReal (‖u j‖ ^ 2) from (hmi i).add (hmi j))]
    refine lintegral_congr fun u => ?_
    have e2 : ∀ y : ℝ, 2 * ENNReal.ofReal y = ENNReal.ofReal (2 * y) := fun y => by
      rw [ENNReal.ofReal_mul two_pos.le, ENNReal.ofReal_ofNat]
    rw [← ENNReal.ofReal_add (by positivity) (by positivity),
      ← ENNReal.ofReal_add (by positivity) (by positivity), e2]
    congr 1
    have := parallelogram_law_with_norm ℝ (u i) (u j)
    nlinarith
  rw [← two_mul] at h2
  have h3 := (ENNReal.mul_right_inj two_ne_zero ENNReal.ofNat_ne_top).mp h2
  rw [h3]
  refine (add_le_add (lintegral_discs_sq hr i) (lintegral_discs_sq hr j)).trans (le_of_eq ?_)
  rw [← add_mul, ← ENNReal.ofReal_add (by positivity) (by positivity)]
  congr 2; ring

/-- The quadratic form `½ ∑ A_{ij} |u_i - u_j|² + ∑ B_i |u_i|²`. -/
noncomputable def quadF (A : Fin N → Fin N → ℝ) (B : Fin N → ℝ) (u : Fin N → Plane) : ℝ :=
  (∑ i, ∑ j ∈ Finset.univ.erase i, A i j * ‖u i - u j‖ ^ 2) / 2 + ∑ i, B i * ‖u i‖ ^ 2

lemma quadF_nonneg {A : Fin N → Fin N → ℝ} {B : Fin N → ℝ} (hA : ∀ i j, 0 ≤ A i j)
    (hB : ∀ i, 0 ≤ B i) (u : Fin N → Plane) : 0 ≤ quadF A B u :=
  add_nonneg (div_nonneg (Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ =>
    mul_nonneg (hA i j) (by positivity)) two_pos.le)
    (Finset.sum_nonneg fun i _ => mul_nonneg (hB i) (by positivity))

lemma measurable_quadF (A : Fin N → Fin N → ℝ) (B : Fin N → ℝ) : Measurable (quadF A B) := by
  unfold quadF
  refine Measurable.add (Measurable.div_const (Finset.measurable_sum _ fun i _ =>
    Finset.measurable_sum _ fun j _ => ?_) _) (Finset.measurable_sum _ fun i _ => ?_)
  · exact (((measurable_pi_apply i).sub (measurable_pi_apply j)).norm.pow_const 2).const_mul _
  · exact ((measurable_pi_apply i).norm.pow_const 2).const_mul _

/-- The mean of the quadratic form. -/
lemma lintegral_quadF {r : ℝ} (hr : 0 ≤ r) {A : Fin N → Fin N → ℝ} {B : Fin N → ℝ}
    (hA : ∀ i j, 0 ≤ A i j) (hB : ∀ i, 0 ≤ B i) {C : ℝ}
    (hC : ∀ i, ∑ j ∈ Finset.univ.erase i, A i j + B i ≤ 4 * C) :
    ∫⁻ u in discs N r, ENNReal.ofReal (quadF A B u) ≤
      ENNReal.ofReal (2 * (C * N * r ^ 2)) * volume (discs N r) := by
  have e : ∀ u : Fin N → Plane, ENNReal.ofReal (quadF A B u) =
      ∑ i, (∑ j ∈ Finset.univ.erase i, ENNReal.ofReal (A i j / 2) * ENNReal.ofReal (‖u i - u j‖ ^ 2) +
        ENNReal.ofReal (B i) * ENNReal.ofReal (‖u i‖ ^ 2)) := by
    intro u
    have e1 : quadF A B u =
        ∑ i, (∑ j ∈ Finset.univ.erase i, A i j / 2 * ‖u i - u j‖ ^ 2 + B i * ‖u i‖ ^ 2) := by
      unfold quadF
      rw [Finset.sum_add_distrib, Finset.sum_div]
      congr 1
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_div]
      exact Finset.sum_congr rfl fun j _ => by ring
    have h2 : ∀ i j, 0 ≤ A i j / 2 := fun i j => div_nonneg (hA i j) two_pos.le
    rw [e1, ENNReal.ofReal_sum_of_nonneg fun i _ => add_nonneg
      (Finset.sum_nonneg fun j _ => mul_nonneg (h2 i j) (by positivity))
      (mul_nonneg (hB i) (by positivity))]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [ENNReal.ofReal_add (Finset.sum_nonneg fun j _ => mul_nonneg (h2 i j) (by positivity))
      (mul_nonneg (hB i) (by positivity)),
      ENNReal.ofReal_sum_of_nonneg fun j _ => mul_nonneg (h2 i j) (by positivity),
      ENNReal.ofReal_mul (hB i)]
    congr 1
    exact Finset.sum_congr rfl fun j _ => ENNReal.ofReal_mul (h2 i j)
  have m1 : ∀ i j : Fin N, Measurable fun u : Fin N → Plane =>
      ENNReal.ofReal (A i j / 2) * ENNReal.ofReal (‖u i - u j‖ ^ 2) := fun i j =>
    (measurable_nsq.comp ((measurable_pi_apply i).sub (measurable_pi_apply j))).const_mul _
  have m2 : ∀ i : Fin N, Measurable fun u : Fin N → Plane =>
      ENNReal.ofReal (B i) * ENNReal.ofReal (‖u i‖ ^ 2) := fun i =>
    (measurable_nsq.comp (measurable_pi_apply i)).const_mul _
  have ms : ∀ i j : Fin N, Measurable fun u : Fin N → Plane =>
      ENNReal.ofReal (‖u i - u j‖ ^ 2) := fun i j =>
    measurable_nsq.comp ((measurable_pi_apply i).sub (measurable_pi_apply j))
  have ms2 : ∀ i : Fin N, Measurable fun u : Fin N → Plane => ENNReal.ofReal (‖u i‖ ^ 2) :=
    fun i => measurable_nsq.comp (measurable_pi_apply i)
  have m3 : ∀ i : Fin N, Measurable fun u : Fin N → Plane =>
      ∑ j ∈ Finset.univ.erase i, ENNReal.ofReal (A i j / 2) * ENNReal.ofReal (‖u i - u j‖ ^ 2) +
        ENNReal.ofReal (B i) * ENNReal.ofReal (‖u i‖ ^ 2) := fun i =>
    (Finset.measurable_sum _ fun j _ => m1 i j).add (m2 i)
  rw [lintegral_congr e, lintegral_finsetSum _ fun i _ => m3 i]
  have hone : ∀ i : Fin N, ∫⁻ u in discs N r, (∑ j ∈ Finset.univ.erase i,
      ENNReal.ofReal (A i j / 2) * ENNReal.ofReal (‖u i - u j‖ ^ 2) +
        ENNReal.ofReal (B i) * ENNReal.ofReal (‖u i‖ ^ 2)) ≤
      ENNReal.ofReal (2 * (C * r ^ 2)) * volume (discs N r) := by
    intro i
    rw [lintegral_add_right _ (m2 i), lintegral_finsetSum _ fun j _ => m1 i j,
      lintegral_const_mul _ (ms2 i)]
    have h1 : ∑ j ∈ Finset.univ.erase i, ∫⁻ u in discs N r,
        ENNReal.ofReal (A i j / 2) * ENNReal.ofReal (‖u i - u j‖ ^ 2) ≤
        ENNReal.ofReal (∑ j ∈ Finset.univ.erase i, A i j / 2 * r ^ 2) * volume (discs N r) := by
      rw [ENNReal.ofReal_sum_of_nonneg fun j _ =>
        mul_nonneg (div_nonneg (hA i j) two_pos.le) (sq_nonneg r), Finset.sum_mul]
      refine Finset.sum_le_sum fun j hj => ?_
      rw [lintegral_const_mul _ (ms i j), ENNReal.ofReal_mul (div_nonneg (hA i j) two_pos.le),
        mul_assoc]
      exact mul_le_mul_right (lintegral_discs_sub hr (Finset.ne_of_mem_erase hj).symm) _
    have h2 : ENNReal.ofReal (B i) * ∫⁻ u in discs N r, ENNReal.ofReal (‖u i‖ ^ 2) ≤
        ENNReal.ofReal (B i * (r ^ 2 / 2)) * volume (discs N r) := by
      rw [ENNReal.ofReal_mul (hB i), mul_assoc]
      exact mul_le_mul_right (lintegral_discs_sq hr i) _
    refine (add_le_add h1 h2).trans ?_
    rw [← add_mul, ← ENNReal.ofReal_add (Finset.sum_nonneg fun j _ =>
      mul_nonneg (div_nonneg (hA i j) two_pos.le) (sq_nonneg r))
      (mul_nonneg (hB i) (by positivity))]
    refine mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _
    rw [← Finset.sum_mul, ← Finset.sum_div]
    have := mul_le_mul_of_nonneg_right (hC i) (show 0 ≤ r ^ 2 / 2 by positivity)
    linarith
  refine (Finset.sum_le_sum fun i _ => hone i).trans (le_of_eq ?_)
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc,
    ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  congr 2; ring

lemma volume_preserving_perm (σ : Equiv.Perm (Fin N)) :
    MeasurePreserving (fun x : Fin N → Plane => fun k => x (σ k)) volume volume := by
  have h := volume_measurePreserving_piCongrLeft (fun _ : Fin N => Plane) σ.symm
  convert h using 1
  funext x k
  rw [MeasurableEquiv.coe_piCongrLeft]
  have := Equiv.piCongrLeft_apply_apply (fun _ : Fin N => Plane) σ.symm x (σ k)
  rw [Equiv.symm_apply_apply] at this
  exact this.symm

/-- Lemma 9.3, abstract form. -/
theorem partition_ge {Φ : (Fin N → Plane) → ℝ} (hΦ : Measurable Φ)
    (hperm : ∀ (σ : Equiv.Perm (Fin N)) x, Φ (fun k => x (σ k)) = Φ x) (c : Fin N → Plane) {r : ℝ}
    (hr : 0 < r) (hsep : ∀ i j, i ≠ j → 2 * r < ‖c i - c j‖) {A : Fin N → Fin N → ℝ}
    {B : Fin N → ℝ} (hA : ∀ i j, 0 ≤ A i j) (hB : ∀ i, 0 ≤ B i) {C : ℝ}
    (hC0 : 0 ≤ C) (hC : ∀ i, ∑ j ∈ Finset.univ.erase i, A i j + B i ≤ 4 * C)
    (h2 : ∀ u ∈ discs N r, Φ (c + u) + Φ (c - u) ≤ 2 * Φ c + quadF A B u)
    {Λ : Set Plane} (hΛ : ∀ i, Metric.closedBall (c i) r ⊆ Λ) {β : ℝ} (hβ : 0 ≤ β) :
    ENNReal.ofReal ((N.factorial : ℝ) * (π * r ^ 2) ^ N *
        Real.exp (-β * (Φ c + C * N * r ^ 2))) ≤
      ∫⁻ x in Set.univ.pi (fun _ : Fin N => Λ), ENNReal.ofReal (Real.exp (-β * Φ x)) := by
  classical
  set f : (Fin N → Plane) → ℝ≥0∞ := fun x => ENNReal.ofReal (Real.exp (-β * Φ x)) with hf
  have hfm : Measurable f := (Real.measurable_exp.comp (hΦ.const_mul (-β))).ennreal_ofReal
  set K : Set (Fin N → Plane) := discs N r with hK
  have hKm : MeasurableSet K := measurableSet_discs r
  have hKfin : volume K ≠ ⊤ := by rw [hK, volume_discs hr.le]; exact ENNReal.ofReal_ne_top
  set P : Equiv.Perm (Fin N) → Set (Fin N → Plane) := fun σ =>
    Set.univ.pi fun i => Metric.closedBall (c (σ i)) r with hP
  have hPm : ∀ σ, MeasurableSet (P σ) := fun σ =>
    MeasurableSet.univ_pi fun _ => measurableSet_closedBall
  set m : ℝ := C * N * r ^ 2 with hm
  have hm0 : 0 ≤ m := by positivity
  -- one product of discs
  have hone : ENNReal.ofReal ((π * r ^ 2) ^ N * Real.exp (-β * (Φ c + m))) ≤
      ∫⁻ x in P 1, f x := by
    have hshift : ∫⁻ x in P 1, f x = ∫⁻ u in K, f (c + u) := by
      rw [← lintegral_indicator (hPm 1), ← lintegral_indicator hKm,
        ← lintegral_add_left_eq_self ((P 1).indicator f) c]
      refine lintegral_congr fun u => ?_
      have hmem : c + u ∈ P 1 ↔ u ∈ K := by
        simp only [hP, hK, discs, Set.mem_univ_pi, Metric.mem_closedBall, Pi.add_apply,
          dist_eq_norm, Equiv.Perm.one_apply, add_sub_cancel_left, sub_zero]
      by_cases h : u ∈ K
      · rw [Set.indicator_of_mem h, Set.indicator_of_mem (hmem.mpr h)]
      · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem (mt hmem.mp h)]
    have hneg : ∫⁻ u in K, f (c + u) = ∫⁻ u in K, f (c - u) := by
      have hmp : MeasurePreserving (fun u : Fin N → Plane => -u) volume volume :=
        volume_preserving_pi fun _ => Measure.measurePreserving_neg (volume : Measure Plane)
      rw [← lintegral_indicator hKm, ← lintegral_indicator hKm,
        ← hmp.lintegral_comp ((show Measurable fun u => f (c + u) from
          hfm.comp (measurable_const_add c)).indicator hKm)]
      refine lintegral_congr fun u => ?_
      have hmem : -u ∈ K ↔ u ∈ K := by
        simp only [hK, discs, Set.mem_univ_pi, Metric.mem_closedBall, dist_zero_right, Pi.neg_apply,
          norm_neg]
      by_cases h : u ∈ K
      · rw [Set.indicator_of_mem h, Set.indicator_of_mem (hmem.mpr h), sub_eq_add_neg]
      · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem (mt hmem.mp h)]
    set w : ℝ := Real.exp (-β * (Φ c + m)) with hw
    have hw0 : 0 < w := Real.exp_pos _
    -- convexity
    have hpt : ∀ u ∈ K, ENNReal.ofReal (2 * w * (1 + β * m)) ≤
        f (c + u) + f (c - u) + ENNReal.ofReal (w * β) * ENNReal.ofReal (quadF A B u) := by
      intro u hu
      have hq0 := quadF_nonneg hA hB u
      simp only [hf]
      rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (Real.exp_pos _).le
        (Real.exp_pos _).le, ← ENNReal.ofReal_add (by positivity) (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      have h3 := h2 u hu
      set p := Φ (c + u)
      set q := Φ (c - u)
      set y := quadF A B u
      have h4 : ∀ z : ℝ, w * (1 + β * (Φ c + m) - β * z) ≤ Real.exp (-β * z) := by
        intro z
        have h5 := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (β * (Φ c + m) - β * z)) hw0.le
        rw [hw, ← Real.exp_add,
          show -β * (Φ c + m) + (β * (Φ c + m) - β * z) = -β * z by ring] at h5
        rw [hw]; linarith
      have h5 := h4 p
      have h6 := h4 q
      have h7 := mul_le_mul_of_nonneg_left h3 (show 0 ≤ w * β by positivity)
      linarith
    have h3 := lintegral_mono_ae ((ae_restrict_iff' hKm).mpr (ae_of_all volume hpt))
    have mp : Measurable fun u => f (c + u) := hfm.comp (measurable_const_add c)
    have mq : Measurable fun u => f (c - u) := hfm.comp (measurable_const_sub c)
    have mQ : Measurable fun u => ENNReal.ofReal (quadF A B u) :=
      (measurable_quadF A B).ennreal_ofReal
    rw [setLIntegral_const, lintegral_add_left (show Measurable fun u => f (c + u) + f (c - u) from
      mp.add mq), lintegral_add_left mp, ← hneg,
      ← two_mul, lintegral_const_mul _ mQ] at h3
    have h4 : ENNReal.ofReal (w * β) * ∫⁻ u in K, ENNReal.ofReal (quadF A B u) ≤
        ENNReal.ofReal (2 * w * (β * m)) * volume K := by
      refine (mul_le_mul_right (lintegral_quadF hr.le hA hB hC) _).trans (le_of_eq ?_)
      rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
      congr 2; rw [hm]; ring
    have h5 := h3.trans (add_le_add_right h4 _)
    have e1 : ENNReal.ofReal (2 * w * (1 + β * m)) * volume K =
        ENNReal.ofReal (2 * w) * volume K + ENNReal.ofReal (2 * w * (β * m)) * volume K := by
      rw [← add_mul, ← ENNReal.ofReal_add (by positivity) (by positivity)]
      congr 2; ring
    rw [e1] at h5
    have h6 := (ENNReal.add_le_add_iff_right
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hKfin)).mp h5
    rw [ENNReal.ofReal_mul (by norm_num), show ENNReal.ofReal 2 = 2 by simp, mul_assoc] at h6
    have h7 := (ENNReal.mul_le_mul_iff_right two_ne_zero ENNReal.ofNat_ne_top).mp h6
    rw [hshift]
    refine le_trans (le_of_eq ?_) h7
    rw [hK, volume_discs hr.le, mul_comm ((π * r ^ 2) ^ N), ENNReal.ofReal_mul hw0.le]
  -- all of them have the same weight
  have hall : ∀ σ, ∫⁻ x in P σ, f x = ∫⁻ x in P 1, f x := by
    intro σ
    have hmp := volume_preserving_perm σ
    rw [← lintegral_indicator (hPm σ), ← lintegral_indicator (hPm 1),
      ← hmp.lintegral_comp (hfm.indicator (hPm σ))]
    refine lintegral_congr fun x => ?_
    have hmem : (fun k => x (σ k)) ∈ P σ ↔ x ∈ P 1 := by
      simp only [hP, Set.mem_univ_pi, Equiv.Perm.one_apply]
      constructor
      · intro h k
        have := h (σ.symm k)
        rwa [σ.apply_symm_apply] at this
      · exact fun h k => h (σ k)
    have hfσ : f (fun k => x (σ k)) = f x := by simp only [hf]; rw [hperm]
    by_cases h : x ∈ P 1
    · rw [Set.indicator_of_mem h, Set.indicator_of_mem (hmem.mpr h), hfσ]
    · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem (mt hmem.mp h)]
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
    have a4 := hsep _ _ hne
    linarith
  have hsub : (⋃ σ, P σ) ⊆ Set.univ.pi fun _ : Fin N => Λ := by
    intro x hx
    obtain ⟨σ, hσ⟩ := Set.mem_iUnion.mp hx
    exact fun i _ => hΛ (σ i) (hσ i (Set.mem_univ _))
  have h1 : ∑ σ : Equiv.Perm (Fin N), ∫⁻ x in P σ, f x ≤
      ∫⁻ x in Set.univ.pi (fun _ : Fin N => Λ), f x := by
    refine le_trans (le_of_eq ?_) (lintegral_mono_set hsub)
    rw [lintegral_iUnion₀ (fun σ => (hPm σ).nullMeasurableSet) hdisj, tsum_fintype]
  refine le_trans ?_ h1
  rw [Finset.sum_congr rfl fun σ _ => hall σ, Finset.sum_const, Finset.card_univ,
    Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul, mul_assoc,
    ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
  exact mul_le_mul_right hone _

end LJ.Local
