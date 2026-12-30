import LJLow.Slice

/-!
# The variance inequality for one slice, integrated
-/

open MeasureTheory Set Filter Topology

set_option linter.unusedSectionVars false

namespace LJ.Low

open LJ

section
variable {σ : Type*} [Fintype σ] [DecidableEq σ] {ρ : ℝ} {P : σ → Fin 2 → ℤ} {t K₃ CS G : ℝ} {Φ D : (σ → Plane) → ℝ}

lemma measurable_pc (k : σ × Fin 2) : Measurable fun u : σ → Plane => u k.1 k.2 :=
  (measurable_coord k.2).comp (measurable_pi_apply k.1)

lemma coord_bound (hρ : 0 < ρ) {u : σ → Plane} (hu : ∀ k, |cc ρ P u k| ≤ 1) (k : σ × Fin 2) :
    ρ * (P k.1 k.2 - 1) ≤ u k.1 k.2 ∧ u k.1 k.2 ≤ ρ * (P k.1 k.2 + 1) := by
  have h := abs_le.mp (hu k)
  have e : u k.1 k.2 = ρ * (cc ρ P u k + P k.1 k.2) := by unfold cc; field_simp; ring
  rw [e]
  exact ⟨mul_le_mul_of_nonneg_left (by linarith [h.1]) hρ.le, mul_le_mul_of_nonneg_left (by linarith [h.2]) hρ.le⟩

lemma coord_abs (hρ : 0 < ρ) {u : σ → Plane} (hu : KU ρ P u) (k : σ × Fin 2) : |u k.1 k.2| ≤ ρ * (|(P k.1 k.2 : ℝ)| + 1) := by
  obtain ⟨h1, h2⟩ := coord_bound hρ (fun k => (hu k).le) k
  rw [abs_le]
  have h3 := neg_abs_le (P k.1 k.2 : ℝ)
  have h4 := le_abs_self (P k.1 k.2 : ℝ)
  constructor <;> nlinarith

/-- Integrability of `bump · e^{-sΦ} · g` for `g` bounded on the cell. -/
lemma int_bump (hρ : 0 < ρ) (mΦ : Measurable Φ) (bΦ : ∃ M, ∀ u, KU ρ P u → |Φ u| ≤ M) (s : ℝ) {g : (σ → Plane) → ℝ}
    (hg : Measurable g) {M : ℝ} (hM : ∀ u, KU ρ P u → |g u| ≤ M) :
    Integrable fun u => bump ρ P u * Real.exp (s * Φ u) * g u := by
  obtain ⟨M', hM'⟩ := bΦ
  refine intK (P := P) hρ (((continuous_bump.measurable).mul (mΦ.const_mul s).exp).mul hg) (M := Real.exp (|s| * M') * M) ?_ ?_
  · intro u hu
    rw [abs_mul, abs_mul, abs_of_nonneg (bump_nonneg u), abs_of_pos (Real.exp_pos _)]
    have h1 : Real.exp (s * Φ u) ≤ Real.exp (|s| * M') := Real.exp_le_exp.mpr <| (le_abs_self _).trans (by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hM' u hu) (abs_nonneg _))
    have h2 : bump ρ P u * Real.exp (s * Φ u) ≤ Real.exp (|s| * M') :=
      (mul_le_of_le_one_left (Real.exp_pos _).le (bump_le_one u)).trans h1
    exact mul_le_mul h2 (hM u hu) (abs_nonneg _) (Real.exp_pos _).le
  · intro u hu; rw [bump_zero hu]; ring

lemma int_bump' (hρ : 0 < ρ) (mΦ : Measurable Φ) (bΦ : ∃ M, ∀ u, KU ρ P u → |Φ u| ≤ M) (s : ℝ) :
    Integrable fun u => bump ρ P u * Real.exp (s * Φ u) := by
  have := int_bump hρ mΦ bΦ s (g := fun _ => 1) measurable_const (M := 1) fun _ _ => by norm_num
  simpa using this

lemma int_bad (hρ : 0 < ρ) (mΦ : Measurable Φ) (bΦ : ∃ M, ∀ u, KU ρ P u → |Φ u| ≤ M) (s : ℝ) :
    Integrable fun u => bad ρ P u * Real.exp (s * Φ u) := by
  obtain ⟨M', hM'⟩ := bΦ
  refine intK (P := P) hρ (measurable_bad.mul (mΦ.const_mul s).exp) (M := 2 * Fintype.card σ * Real.exp (|s| * M')) ?_ ?_
  · intro u hu
    rw [abs_mul, abs_of_nonneg (bad_nonneg u), abs_of_pos (Real.exp_pos _)]
    have h1 : Real.exp (s * Φ u) ≤ Real.exp (|s| * M') := Real.exp_le_exp.mpr <| (le_abs_self _).trans (by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hM' u hu) (abs_nonneg _))
    exact mul_le_mul (bad_le u) h1 (Real.exp_pos _).le (by positivity)
  · intro u hu; rw [bad_zero hu]; ring

lemma bump_pos {u : σ → Plane} (hρ : 0 < ρ) (hu : bump ρ P u ≠ 0) : 0 < bump ρ P u := lt_of_le_of_ne (bump_nonneg u) (Ne.symm hu)

/-- `bump` is positive in the open cell. -/
lemma qq_pos {z : ℝ} (h : |z| < 1) : 0 < qc z := by
  refine lt_of_lt_of_le ?_ (qs_le_qq z)
  rw [qs_of_mem h.le]
  obtain ⟨h1, h2⟩ := abs_lt.mp h
  have h3 : 0 < Real.cos (Real.pi * z / 2) := Real.cos_pos_of_mem_Ioo ⟨by nlinarith [Real.pi_pos], by nlinarith [Real.pi_pos]⟩
  have h4 : Real.cos (Real.pi * z) = 2 * Real.cos (Real.pi * z / 2) ^ 2 - 1 := by rw [← Real.cos_two_mul]; congr 1; ring
  rw [h4]; nlinarith [pow_pos h3 2]

lemma bump_pos' {u : σ → Plane} (hu : KU ρ P u) : 0 < bump ρ P u := Finset.prod_pos fun k _ => pow_pos (qq_pos (hu k)) 2

lemma Zpos (hρ : 0 < ρ) (mΦ : Measurable Φ) (bΦ : ∃ M, ∀ u, KU ρ P u → |Φ u| ≤ M) (s : ℝ) :
    0 < ∫ u, bump ρ P u * Real.exp (s * Φ u) := by
  rw [integral_pos_iff_support_of_nonneg (fun u => mul_nonneg (bump_nonneg u) (Real.exp_pos _).le) (int_bump' hρ mΦ bΦ s)]
  refine lt_of_lt_of_le (KK_volume_pos (P := P) hρ) (measure_mono fun u hu => ?_)
  exact (mul_pos (bump_pos' hu) (Real.exp_pos _)).ne'

/-- The spread about the mean value. -/
lemma spread (hρ : 0 < ρ) (hCS : 0 ≤ CS) (H : SliceHyp ρ K₃ CS G P Φ D) (s : ℝ) {c : σ → Plane}
    (hc : ∀ k : σ × Fin 2, c k.1 k.2 * ∫ u, bump ρ P u * Real.exp (s * Φ u) = ∫ u, bump ρ P u * Real.exp (s * Φ u) * u k.1 k.2) :
    ∫ u, bump ρ P u * Real.exp (s * Φ u) * ∑ i, ‖u i - c i‖ ^ 2 ≤ 2 * CS * ∫ u, bump ρ P u * Real.exp (s * Φ u) * D u := by
  obtain ⟨MD, hMD⟩ := H.bD
  have iF := int_bump' (P := P) hρ H.mΦ H.bΦ s
  have iD := int_bump (P := P) hρ H.mΦ H.bΦ s H.mD (M := MD) fun u hu => by rw [abs_of_nonneg (H.D0 u hu)]; exact hMD u hu
  have i1 : ∀ k : σ × Fin 2, Integrable fun u => bump ρ P u * Real.exp (s * Φ u) * u k.1 k.2 := fun k =>
    int_bump hρ H.mΦ H.bΦ s (measurable_pc k) fun u hu => coord_abs hρ hu k
  have i2 : ∀ k : σ × Fin 2, Integrable fun u => bump ρ P u * Real.exp (s * Φ u) * u k.1 k.2 ^ 2 := fun k =>
    int_bump hρ H.mΦ H.bΦ s ((measurable_pc k).pow_const 2) (M := (ρ * (|(P k.1 k.2 : ℝ)| + 1)) ^ 2) fun u hu => by
      rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (coord_abs hρ hu k) 2
  set Z := ∫ u, bump ρ P u * Real.exp (s * Φ u) with hZ
  have Z0 : 0 < Z := Zpos hρ H.mΦ H.bΦ s
  -- the second moment about any point
  have mom : ∀ v : σ → Plane, ∫ u, bump ρ P u * Real.exp (s * Φ u) * ∑ i, ‖u i - v i‖ ^ 2 =
      ∑ k : σ × Fin 2, ((∫ u, bump ρ P u * Real.exp (s * Φ u) * u k.1 k.2 ^ 2) - 2 * v k.1 k.2 * (c k.1 k.2 * Z) + v k.1 k.2 ^ 2 * Z) := by
    intro v
    have e1 : ∀ u : σ → Plane, bump ρ P u * Real.exp (s * Φ u) * ∑ i, ‖u i - v i‖ ^ 2 = ∑ k : σ × Fin 2,
        (bump ρ P u * Real.exp (s * Φ u) * u k.1 k.2 ^ 2 - 2 * v k.1 k.2 * (bump ρ P u * Real.exp (s * Φ u) * u k.1 k.2) +
          v k.1 k.2 ^ 2 * (bump ρ P u * Real.exp (s * Φ u))) := fun u => by
      rw [Fintype.sum_prod_type, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Fin.sum_univ_two, norm_two]; simp only [PiLp.sub_apply]; ring
    simp_rw [e1]
    rw [integral_finsetSum _ fun k _ => ((i2 k).sub' ((i1 k).const_mul _)).fun_add (iF.const_mul _)]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [integral_add ((i2 k).sub' ((i1 k).const_mul _)) (iF.const_mul _), integral_sub (i2 k) ((i1 k).const_mul _),
      integral_const_mul, integral_const_mul, ← hc k]
  have least : ∀ v : σ → Plane, ∫ u, bump ρ P u * Real.exp (s * Φ u) * ∑ i, ‖u i - c i‖ ^ 2 ≤
      ∫ u, bump ρ P u * Real.exp (s * Φ u) * ∑ i, ‖u i - v i‖ ^ 2 := fun v => by
    rw [mom, mom]
    refine Finset.sum_le_sum fun k _ => ?_
    nlinarith [mul_nonneg Z0.le (sq_nonneg (v k.1 k.2 - c k.1 k.2))]
  obtain ⟨I, hI⟩ : ∃ I, I = ∫ u, bump ρ P u * Real.exp (s * Φ u) * D u := ⟨_, rfl⟩
  rw [← hI]
  refine le_of_forall_pos_le_add fun δ hδ => ?_
  obtain ⟨d, hd⟩ : ∃ d, d = δ / (CS * Z + 1) := ⟨_, rfl⟩
  have hd0 : 0 < d := by rw [hd]; positivity
  -- a point where `D` is at most its mean value
  obtain ⟨v, hv, hvD⟩ : ∃ v, KU ρ P v ∧ D v ≤ I / Z + d := by
    by_contra hcon
    push Not at hcon
    have h1 : (I / Z + d) * Z ≤ I := by
      rw [hI, hZ, ← integral_const_mul]
      refine integral_mono (iF.const_mul _) iD fun u => ?_
      by_cases hu : KU ρ P u
      · have h2 := (hcon u hu).le
        have h3 := mul_le_mul_of_nonneg_left h2 (mul_nonneg (bump_nonneg (ρ := ρ) (P := P) u) (Real.exp_pos (s * Φ u)).le)
        rw [← hI, ← hZ]; simp only []; linarith
      · simp only [bump_zero hu]; simp
    rw [add_mul, div_mul_cancel₀ _ Z0.ne'] at h1
    nlinarith
  refine (least v).trans ?_
  have h1 : ∫ u, bump ρ P u * Real.exp (s * Φ u) * ∑ i, ‖u i - v i‖ ^ 2 ≤
      ∫ u, (CS * (bump ρ P u * Real.exp (s * Φ u) * D u) + CS * D v * (bump ρ P u * Real.exp (s * Φ u))) := by
    refine integral_mono_of_nonneg (ae_of_all _ fun u => mul_nonneg (mul_nonneg (bump_nonneg u) (Real.exp_pos _).le)
      (Finset.sum_nonneg fun _ _ => sq_nonneg _)) ((iD.const_mul _).fun_add (iF.const_mul _)) (ae_of_all _ fun u => ?_)
    by_cases hu : KU ρ P u
    · have h3 := mul_le_mul_of_nonneg_left (H.str u v hu hv) (mul_nonneg (bump_nonneg (ρ := ρ) (P := P) u) (Real.exp_pos (s * Φ u)).le)
      simp only []; linarith
    · simp only [bump_zero hu]; simp
  rw [integral_add (iD.const_mul _) (iF.const_mul _), integral_const_mul, integral_const_mul, ← hI, ← hZ] at h1
  refine h1.trans ?_
  have h2 : CS * D v * Z ≤ CS * (I / Z + d) * Z := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hvD hCS) Z0.le
  have h3 : CS * (I / Z + d) * Z = CS * I + CS * Z * d := by field_simp
  have h4 : CS * Z * d ≤ δ := by
    rw [hd, mul_div_assoc', div_le_iff₀ (by positivity)]
    nlinarith
  linarith

/-- **The inequality for one slice.** -/
theorem slice (hρ : 0 < ρ) (ht : 0 < t) (hG : 0 ≤ G) (hK : 0 ≤ K₃) (hCS : 0 ≤ CS) (H : SliceHyp ρ K₃ CS G P Φ D)
    {ε p q : ℝ} (h : PQ ε p q) (h4 : ε ≤ 1 / 4) (hεG : t * ε ^ 2 * G ≤ 1) (hcard : ε ^ 2 * Fintype.card σ / 2 ≤ 1)
    {α κ : ℝ} (hα : 0 < α) (hκ : 0 < κ) :
    (1 + ε ^ 2 * Fintype.card σ / 2) * (∫ u, bump ρ P u * Real.exp (-t * Φ u)) ≤
      α / 2 * (∫ u, bump ρ P u * Real.exp (-(t * p ^ 2) * Φ u)) + α⁻¹ / 2 * (∫ u, bump ρ P u * Real.exp (-(t * q ^ 2) * Φ u)) +
        ε ^ 2 * ((4 * t * K₃ + 2400 / (κ * ρ ^ 2)) * CS) * (∫ u, bump ρ P u * Real.exp (-t * Φ u) * D u) +
        (1200 * ε ^ 2 * κ + 96000 * ε ^ 4) * (∫ u, bad ρ P u * Real.exp (-t * Φ u)) := by
  have hε := h.e0
  obtain ⟨MD, hMD⟩ := H.bD
  have iF := int_bump' (P := P) hρ H.mΦ H.bΦ (-t)
  have iD := int_bump (P := P) hρ H.mΦ H.bΦ (-t) H.mD (M := MD) fun u hu => by rw [abs_of_nonneg (H.D0 u hu)]; exact hMD u hu
  have iB := int_bad (P := P) hρ H.mΦ H.bΦ (-t)
  have i1 : ∀ k : σ × Fin 2, Integrable fun u => bump ρ P u * Real.exp (-t * Φ u) * u k.1 k.2 := fun k =>
    int_bump hρ H.mΦ H.bΦ (-t) (measurable_pc k) fun u hu => coord_abs hρ hu k
  obtain ⟨Z, hZ⟩ : ∃ Z, Z = ∫ u, bump ρ P u * Real.exp (-t * Φ u) := ⟨_, rfl⟩
  have Z0 : 0 < Z := by rw [hZ]; exact Zpos hρ H.mΦ H.bΦ (-t)
  -- the mean value
  obtain ⟨c, hcd⟩ : ∃ c : σ → Plane, ∀ k : σ × Fin 2, c k.1 k.2 = (∫ u, bump ρ P u * Real.exp (-t * Φ u) * u k.1 k.2) / Z :=
    ⟨fun i => WithLp.toLp 2 fun a => (∫ u, bump ρ P u * Real.exp (-t * Φ u) * u i a) / Z, fun k => rfl⟩
  have hcZ : ∀ k : σ × Fin 2, c k.1 k.2 * Z = ∫ u, bump ρ P u * Real.exp (-t * Φ u) * u k.1 k.2 := fun k => by
    rw [hcd, div_mul_cancel₀ _ Z0.ne']
  have hc : ∀ k, |cc ρ P c k| ≤ 1 := fun k => by
    have lo : ρ * (P k.1 k.2 - 1) * Z ≤ c k.1 k.2 * Z := by
      rw [hcZ, hZ, ← integral_const_mul]
      refine integral_mono (iF.const_mul _) (i1 k) fun u => ?_
      by_cases hu : KU ρ P u
      · have := mul_le_mul_of_nonneg_left (coord_bound hρ (fun k => (hu k).le) k).1
          (mul_nonneg (bump_nonneg (ρ := ρ) (P := P) u) (Real.exp_pos (-t * Φ u)).le)
        simp only []; linarith
      · simp only [bump_zero hu]; simp
    have hi : c k.1 k.2 * Z ≤ ρ * (P k.1 k.2 + 1) * Z := by
      rw [hcZ, hZ, ← integral_const_mul]
      refine integral_mono (i1 k) (iF.const_mul _) fun u => ?_
      by_cases hu : KU ρ P u
      · have := mul_le_mul_of_nonneg_left (coord_bound hρ (fun k => (hu k).le) k).2
          (mul_nonneg (bump_nonneg (ρ := ρ) (P := P) u) (Real.exp_pos (-t * Φ u)).le)
        simp only []; linarith
      · simp only [bump_zero hu]; simp
    have lo' := le_of_mul_le_mul_right lo Z0
    have hi' := le_of_mul_le_mul_right hi Z0
    unfold cc
    rw [abs_le, le_sub_iff_add_le, sub_le_iff_le_add, le_div_iff₀ hρ, div_le_iff₀ hρ]
    constructor <;> linarith
  obtain ⟨L, hLG, hL⟩ := H.lin c hc
  -- the linear term has mean zero
  have e1 : ∀ u : σ → Plane, bump ρ P u * Real.exp (-t * Φ u) * L (u - c) = ∑ k : σ × Fin 2,
      (L (Pi.single k.1 (EuclideanSpace.single k.2 (1 : ℝ))) * (bump ρ P u * Real.exp (-t * Φ u) * u k.1 k.2) -
        L (Pi.single k.1 (EuclideanSpace.single k.2 (1 : ℝ))) * c k.1 k.2 * (bump ρ P u * Real.exp (-t * Φ u))) := fun u => by
    rw [lin_coord L (u - c), Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [Pi.sub_apply, PiLp.sub_apply]; ring
  have iL : Integrable fun u => bump ρ P u * Real.exp (-t * Φ u) * L (u - c) := by
    simp_rw [e1]; exact integrable_finsetSum _ fun k _ => ((i1 k).const_mul _).sub' (iF.const_mul _)
  have mL : ∫ u, bump ρ P u * Real.exp (-t * Φ u) * L (u - c) = 0 := by
    simp_rw [e1]
    rw [integral_finsetSum _ fun k _ => ((i1 k).const_mul _).sub' (iF.const_mul _)]
    refine Finset.sum_eq_zero fun k _ => ?_
    rw [integral_sub ((i1 k).const_mul _) (iF.const_mul _), integral_const_mul, integral_const_mul, ← hcZ k, ← hZ]; ring
  have iW : Integrable fun u => bump ρ P u * Real.exp (-t * Φ u) * ∑ i, ‖u i - c i‖ ^ 2 := by
    refine int_bump hρ H.mΦ H.bΦ (-t) ?_ (M := ρ ^ 2 * ∑ _k : σ × Fin 2, 4) fun u hu => ?_
    · refine Finset.measurable_fun_sum _ fun i _ => ?_
      exact (((measurable_pi_apply i).sub_const _).norm).pow_const 2
    · rw [abs_of_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
      have h5 := sum_coord hρ (u - c)
      have h6 : ∑ i, ‖u i - c i‖ ^ 2 = ρ ^ 2 * ∑ k : σ × Fin 2, ((u - c) k.1 k.2 / ρ) ^ 2 := by
        rw [h5]; field_simp; rfl
      rw [h6]
      refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ => ?_) (sq_nonneg _)
      have e : (u - c) k.1 k.2 / ρ = cc ρ P u k - cc ρ P c k := by unfold cc; simp only [Pi.sub_apply, PiLp.sub_apply]; ring
      have h7 : |cc ρ P u k - cc ρ P c k| ≤ 2 := (abs_sub _ _).trans (by linarith [(hu k).le, hc k])
      rw [e, ← sq_abs]
      nlinarith [abs_nonneg (cc ρ P u k - cc ρ P c k)]
  -- integrate the pointwise inequality
  obtain ⟨N, hN⟩ : ∃ N, N = Fintype.card σ := ⟨_, rfl⟩
  have pN : 0 < p ^ N := pow_pos h.p0 N
  have qN : 0 < q ^ N := pow_pos h.q0 N
  obtain ⟨β, hβ⟩ : ∃ β, β = α * q ^ N / p ^ N := ⟨_, rfl⟩
  have hβ0 : 0 < β := by rw [hβ]; positivity
  have iP := int_bump' (P := P) hρ H.mΦ H.bΦ (-(t * p ^ 2))
  have iQ := int_bump' (P := P) hρ H.mΦ H.bΦ (-(t * q ^ 2))
  have iP' := integrable_dil iP c h.p0
  have iQ' := integrable_dil iQ c h.q0
  have key := integral_mono ((((iF.fun_add (iL.const_mul (t * (1 - (p + q) / 2)))).sub'
    (iW.const_mul (t * ε ^ 2 * K₃ + 600 * ε ^ 2 / (κ * ρ ^ 2)))).sub' (iB.const_mul (600 * ε ^ 2 * κ + 48000 * ε ^ 4))))
    ((iP'.const_mul (β / 2)).fun_add (iQ'.const_mul (β⁻¹ / 2)))
    (slice_point hρ ht hG hK h h4 hεG hκ hβ0 hc hLG fun w h1 h2 h3 => hL w ε p q h h1 h2 h3)
  rw [integral_sub ((iF.fun_add (iL.const_mul _)).sub' (iW.const_mul _)) (iB.const_mul _),
    integral_sub (iF.fun_add (iL.const_mul _)) (iW.const_mul _), integral_add iF (iL.const_mul _),
    integral_const_mul, integral_const_mul, integral_const_mul, mL, mul_zero, add_zero,
    integral_add (iP'.const_mul _) (iQ'.const_mul _), integral_const_mul, integral_const_mul,
    integral_dil (fun u => bump ρ P u * Real.exp (-(t * p ^ 2) * Φ u)) c h.p0,
    integral_dil (fun u => bump ρ P u * Real.exp (-(t * q ^ 2) * Φ u)) c h.q0, ← hZ, ← hN] at key
  have sp := spread hρ hCS H (-t) (c := c) fun k => by rw [← hZ]; exact hcZ k
  rw [← hN] at hcard ⊢
  rw [← hZ]
  obtain ⟨I, hI⟩ : ∃ I, I = ∫ u, bump ρ P u * Real.exp (-t * Φ u) * D u := ⟨_, rfl⟩
  obtain ⟨J, hJ⟩ : ∃ J, J = ∫ u, bad ρ P u * Real.exp (-t * Φ u) := ⟨_, rfl⟩
  obtain ⟨Zp, hZp⟩ : ∃ Zp, Zp = ∫ u, bump ρ P u * Real.exp (-(t * p ^ 2) * Φ u) := ⟨_, rfl⟩
  obtain ⟨Zq, hZq⟩ : ∃ Zq, Zq = ∫ u, bump ρ P u * Real.exp (-(t * q ^ 2) * Φ u) := ⟨_, rfl⟩
  obtain ⟨X, hX⟩ : ∃ X, X = ∫ u, bump ρ P u * Real.exp (-t * Φ u) * ∑ i, ‖u i - c i‖ ^ 2 := ⟨_, rfl⟩
  rw [← hI, ← hX] at sp
  rw [← hJ, ← hZp, ← hZq, ← hX] at key
  rw [← hI, ← hJ, ← hZp, ← hZq]
  have I0 : 0 ≤ I := by
    rw [hI]
    refine integral_nonneg fun u => ?_
    by_cases hu : KU ρ P u
    · exact mul_nonneg (mul_nonneg (bump_nonneg u) (Real.exp_pos _).le) (H.D0 u hu)
    · simp only [bump_zero hu]; simp
  have J0 : 0 ≤ J := by rw [hJ]; exact integral_nonneg fun u => mul_nonneg (bad_nonneg u) (Real.exp_pos _).le
  have Zp0 : 0 < Zp := by rw [hZp]; exact Zpos hρ H.mΦ H.bΦ _
  have Zq0 : 0 < Zq := by rw [hZq]; exact Zpos hρ H.mΦ H.bΦ _
  obtain ⟨R, hR⟩ : ∃ R, R = α / 2 * Zp + α⁻¹ / 2 * Zq := ⟨_, rfl⟩
  have R0 : 0 < R := by rw [hR]; positivity
  have e2 : β / 2 * ((p ^ N) ^ 2 * Zp) + β⁻¹ / 2 * ((q ^ N) ^ 2 * Zq) = (p * q) ^ N * R := by
    rw [hR, hβ, mul_pow]; field_simp
  rw [e2] at key
  have jac := h.jac N
  have pqN : 0 < (p * q) ^ N := pow_pos (mul_pos h.p0 h.q0) N
  obtain ⟨a, ha⟩ : ∃ a, a = ε ^ 2 * N / 2 := ⟨_, rfl⟩
  have a0 : 0 ≤ a := by rw [ha]; positivity
  rw [← ha] at hcard jac ⊢
  have k1 : (1 + a) * ((p * q) ^ N * R) ≤ R := by
    have := mul_le_mul_of_nonneg_right jac (mul_pos pqN R0).le
    rwa [← mul_assoc (((p * q) ^ N)⁻¹), inv_mul_cancel₀ pqN.ne', one_mul] at this
  have k2 := mul_le_mul_of_nonneg_left sp (show 0 ≤ t * ε ^ 2 * K₃ + 600 * ε ^ 2 / (κ * ρ ^ 2) by positivity)
  obtain ⟨Y, hY⟩ : ∃ Y, Y = (t * ε ^ 2 * K₃ + 600 * ε ^ 2 / (κ * ρ ^ 2)) * (2 * CS * I) + (600 * ε ^ 2 * κ + 48000 * ε ^ 4) * J := ⟨_, rfl⟩
  have Y0 : 0 ≤ Y := by rw [hY]; positivity
  have k3 : Z - Y ≤ (p * q) ^ N * R := by rw [hY]; linarith
  have k4 := mul_le_mul_of_nonneg_left k3 (show 0 ≤ 1 + a by linarith)
  have k5 : (1 + a) * Y ≤ 2 * Y := mul_le_mul_of_nonneg_right (by linarith) Y0
  have k6 : 2 * Y ≤ ε ^ 2 * ((4 * t * K₃ + 2400 / (κ * ρ ^ 2)) * CS) * I + (1200 * ε ^ 2 * κ + 96000 * ε ^ 4) * J := by
    rw [hY]
    refine le_of_eq ?_
    ring
  rw [← hR]
  nlinarith

end

end LJ.Low