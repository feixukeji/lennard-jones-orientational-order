import LJ.Mix.TauPair
import Mathlib.NumberTheory.ModularForms.EisensteinSeries.Summable
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic

/-!
# General exponents: reduction to the one-parameter family

For `1 < q < p` the potential `v(s) = A s^{-p} - B s^{-q}` is `∫ ρ(u) e^{-us} du` with a density
`ρ` that changes sign once, and `∫ ρ M = 0` expresses that the lattice is stationary.  The excess
of a configuration is therefore `∫ ρ M F` with `F(u) = δ^G_u / M(u)`, where `δ^G_u` is the excess
for the Gaussian `e^{-us}`.  Since `F' = δ_τ ≥ 0`, the excess is at least a multiple of the
increase of `F` over any interval.
-/

open MeasureTheory Set
open scoped Real

namespace LJ

open OAI.SharpPlanar (b b_pos b_sq hexNat)

/-! ### Lattice sums -/

/-- `∑_{v ≠ 0} |v|^{-2σ}`. -/
noncomputable def Zs (σ : ℝ) : ℝ := ∑' p : NZ, (hexNat p.1 : ℝ) ^ (-σ)

lemma hexNat_pos (p : NZ) : (0 : ℝ) < hexNat p.1 := lt_of_lt_of_le one_pos (by
  exact_mod_cast one_le_hexNat p)

lemma hexNat_ge_sup (p : ℤ × ℤ) (x : Fin 2 → ℤ) (hx : x = ![p.1, p.2]) :
    3 / 4 * ‖x‖ ^ 2 ≤ (hexNat p : ℝ) := by
  have h1 : ‖x‖ = max |(p.1 : ℝ)| |(p.2 : ℝ)| := by
    rw [hx, EisensteinSeries.norm_eq_max_natAbs]
    simp [Nat.cast_natAbs]
  rw [h1, hexNat_cast]
  rcases max_choice |(p.1 : ℝ)| |(p.2 : ℝ)| with h | h <;> rw [h, sq_abs]
  · nlinarith [sq_nonneg ((p.1 : ℝ) + 2 * p.2)]
  · nlinarith [sq_nonneg (2 * (p.1 : ℝ) + p.2)]

lemma summable_Zs {σ : ℝ} (hσ : 1 < σ) : Summable (fun p : NZ => (hexNat p.1 : ℝ) ^ (-σ)) := by
  have h1 := EisensteinSeries.summable_one_div_norm_rpow (k := 2 * σ) (by linarith)
  have h2 : Summable fun p : NZ => ‖(![p.1.1, p.1.2] : Fin 2 → ℤ)‖ ^ (-(2 * σ)) := by
    refine h1.comp_injective (i := fun p : NZ => (![p.1.1, p.1.2] : Fin 2 → ℤ)) fun p q h => ?_
    have a := congrFun h 0
    have b := congrFun h 1
    simp at a b
    exact Subtype.ext (Prod.ext a b)
  refine Summable.of_nonneg_of_le (fun p => Real.rpow_nonneg (Nat.cast_nonneg _) _) (fun p => ?_)
    (h2.mul_left ((3 / 4 : ℝ) ^ (-σ)))
  set x : Fin 2 → ℤ := ![p.1.1, p.1.2] with hx
  have h3 := hexNat_ge_sup p.1 x hx
  have hx0 : 0 < ‖x‖ := by
    refine norm_pos_iff.mpr fun h => p.2 ?_
    have a := congrFun h 0
    have b := congrFun h 1
    simp [hx] at a b
    exact Prod.ext a b
  calc (hexNat p.1 : ℝ) ^ (-σ) ≤ (3 / 4 * ‖x‖ ^ 2) ^ (-σ) :=
        Real.rpow_le_rpow_of_nonpos (by positivity) h3 (by linarith)
    _ = (3 / 4 : ℝ) ^ (-σ) * ‖x‖ ^ (-(2 * σ)) := by
        rw [Real.mul_rpow (by norm_num) (by positivity), ← Real.rpow_natCast ‖x‖ 2,
          ← Real.rpow_mul (norm_nonneg _)]
        congr 2; push_cast; ring

lemma Zs_pos {σ : ℝ} (hσ : 1 < σ) : 0 < Zs σ :=
  (summable_Zs hσ).tsum_pos (fun p => Real.rpow_nonneg (Nat.cast_nonneg _) _) ⟨(1, 0), by decide⟩
    (Real.rpow_pos_of_pos (hexNat_pos _) _)

/-! ### Mellin integrals -/

lemma mellin_exp {σ s : ℝ} (hσ : 0 < σ) (hs : 0 < s) :
    IntegrableOn (fun u : ℝ => u ^ (σ - 1) * Real.exp (-u * s)) (Ioi 0) ∧
      ∫ u in Ioi (0 : ℝ), u ^ (σ - 1) * Real.exp (-u * s) = Real.Gamma σ * s ^ (-σ) := by
  have e : ∀ u : ℝ, u ^ (σ - 1) * Real.exp (-u * s) = u ^ (σ - 1) * Real.exp (-(s * u)) :=
    fun u => by congr 2; ring
  simp_rw [e]
  have h := Real.integral_rpow_mul_exp_neg_mul_Ioi hσ hs
  constructor
  · by_contra hn
    rw [integral_undef hn] at h
    have h1 : 0 < (1 / s) ^ σ * Real.Gamma σ :=
      mul_pos (Real.rpow_pos_of_pos (by positivity) _) (Real.Gamma_pos_of_pos hσ)
    linarith
  · rw [h, one_div, Real.inv_rpow hs.le, Real.rpow_neg hs.le, mul_comm]

lemma integrable_tsum_nonneg {ι : Type*} [Countable ι] {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {F : ι → α → ℝ} (hF : ∀ i, Integrable (F i) μ)
    (hs : Summable fun i => ∫ a, ‖F i a‖ ∂μ) : Integrable (fun a => ∑' i, F i a) μ := by
  have h0 : ∑' i, ∫⁻ a, ‖F i a‖ₑ ∂μ ≠ ⊤ := by
    have h1 : ∀ i, ∫⁻ a, ‖F i a‖ₑ ∂μ = ENNReal.ofReal (∫ a, ‖F i a‖ ∂μ) := fun i => by
      rw [ofReal_integral_norm_eq_lintegral_enorm (hF i)]
    simp_rw [h1]
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun i => integral_nonneg fun a => norm_nonneg _) hs]
    exact ENNReal.ofReal_ne_top
  have h2 : ∫⁻ a, ∑' i, ‖F i a‖ₑ ∂μ ≠ ⊤ := by
    rwa [lintegral_tsum fun i => (hF i).aestronglyMeasurable.enorm]
  have hae : ∀ᵐ a ∂μ, Summable fun i => F i a := by
    filter_upwards [ae_lt_top' (AEMeasurable.ennreal_tsum fun i =>
      (hF i).aestronglyMeasurable.enorm) h2] with a ha
    refine Summable.of_norm ?_
    have h3 : Summable fun i => ‖F i a‖₊ := by
      rw [← ENNReal.tsum_coe_ne_top_iff_summable]
      exact ha.ne
    exact NNReal.summable_coe.mpr h3
  refine ⟨?_, ?_⟩
  · refine aestronglyMeasurable_of_tendsto_ae (u := Filter.atTop)
      (f := fun (S : Finset ι) a => ∑ i ∈ S, F i a)
      (fun S => ?_) ?_
    · exact Finset.aestronglyMeasurable_fun_sum _ fun i _ => (hF i).aestronglyMeasurable
    · filter_upwards [hae] with a ha
      exact ha.hasSum
  · refine lt_of_le_of_lt (lintegral_mono fun a => ?_) (lt_top_iff_ne_top.mpr h2)
    exact enorm_tsum_le_tsum_enorm

lemma mellin_Th (j : ℕ) {σ : ℝ} (hσ : 1 < σ - j) :
    IntegrableOn (fun u : ℝ => u ^ (σ - 1) * Th j u) (Ioi 0) ∧
      ∫ u in Ioi (0 : ℝ), u ^ (σ - 1) * Th j u = Real.Gamma σ * Zs (σ - j) := by
  have hj : (0 : ℝ) ≤ j := Nat.cast_nonneg _
  have hσ0 : 0 < σ := by linarith
  set F : NZ → ℝ → ℝ := fun p u =>
    (hexNat p.1 : ℝ) ^ j * (u ^ (σ - 1) * Real.exp (-u * hexNat p.1)) with hF
  have h1 : ∀ p, IntegrableOn (F p) (Ioi 0) := fun p =>
    (mellin_exp hσ0 (hexNat_pos p)).1.const_mul _
  have h2 : ∀ p, ∫ u in Ioi (0 : ℝ), F p u = Real.Gamma σ * (hexNat p.1 : ℝ) ^ (-(σ - j)) := by
    intro p
    rw [hF]
    dsimp only
    rw [integral_const_mul, (mellin_exp hσ0 (hexNat_pos p)).2, mul_left_comm,
      ← Real.rpow_natCast, ← Real.rpow_add (hexNat_pos p)]
    congr 2; ring
  have h3 : ∀ p, ∫ u in Ioi (0 : ℝ), ‖F p u‖ = Real.Gamma σ * (hexNat p.1 : ℝ) ^ (-(σ - j)) := by
    intro p
    rw [← h2]
    refine setIntegral_congr_fun measurableSet_Ioi fun u hu => ?_
    have hu' : 0 < u := hu
    exact Real.norm_of_nonneg (by rw [hF]; positivity)
  have h4 : Summable fun p => ∫ u in Ioi (0 : ℝ), ‖F p u‖ := by
    simp_rw [h3]; exact (summable_Zs hσ).mul_left _
  have e : ∀ u, ∑' p, F p u = u ^ (σ - 1) * Th j u := fun u => by
    unfold Th
    rw [← tsum_mul_left]
    exact tsum_congr fun p => by rw [hF]; ring
  constructor
  · exact (integrable_tsum_nonneg h1 h4).congr (Filter.Eventually.of_forall e)
  · rw [← integral_congr_ae (Filter.Eventually.of_forall e),
      ← integral_tsum_of_summable_integral_norm h1 h4]
    simp_rw [h2]
    rw [tsum_mul_left]; rfl

/-! ### The weights -/

/-- `v(s) = A s^{-p} - B s^{-q}`, stationary at the lattice. -/
structure PowPair where
  p : ℝ
  q : ℝ
  A : ℝ
  B : ℝ
  hq : 1 < q
  hpq : q < p
  hA : 0 < A
  hB : 0 < B
  stat : A * p * Zs p = B * q * Zs q

namespace PowPair

variable (L : PowPair)

lemma q0 : 0 < L.q := by linarith [L.hq]
lemma p0 : 0 < L.p := by linarith [L.hq, L.hpq]
lemma p1 : 1 < L.p := by linarith [L.hq, L.hpq]

noncomputable def v (s : ℝ) : ℝ := L.A * s ^ (-L.p) - L.B * s ^ (-L.q)

/-- The density of `v` with respect to the exponentials. -/
noncomputable def rho (u : ℝ) : ℝ :=
  L.A / Real.Gamma L.p * u ^ (L.p - 1) - L.B / Real.Gamma L.q * u ^ (L.q - 1)

lemma cA : 0 < L.A / Real.Gamma L.p := div_pos L.hA (Real.Gamma_pos_of_pos L.p0)
lemma cB : 0 < L.B / Real.Gamma L.q := div_pos L.hB (Real.Gamma_pos_of_pos L.q0)

/-- The density changes sign once. -/
lemma rho_sign : ∃ u₀ : ℝ, 0 < u₀ ∧ (∀ u, 0 < u → u < u₀ → L.rho u < 0) ∧
    ∀ u, u₀ < u → 0 < L.rho u := by
  have hA := L.cA
  have hB := L.cB
  have hd : 0 < L.p - L.q := sub_pos.mpr L.hpq
  set k := L.B / Real.Gamma L.q / (L.A / Real.Gamma L.p) with hk
  have hk0 : 0 < k := div_pos hB hA
  set u₀ := k ^ (1 / (L.p - L.q)) with hu
  have hu0 : 0 < u₀ := Real.rpow_pos_of_pos hk0 _
  have huk : u₀ ^ (L.p - L.q) = k := by
    rw [hu, ← Real.rpow_mul hk0.le, one_div, inv_mul_cancel₀ hd.ne', Real.rpow_one]
  have e : ∀ u, 0 < u → L.rho u =
      L.A / Real.Gamma L.p * u ^ (L.q - 1) * (u ^ (L.p - L.q) - k) := by
    intro u hu
    have h1 : u ^ (L.p - 1) = u ^ (L.q - 1) * u ^ (L.p - L.q) := by
      rw [← Real.rpow_add hu]; congr 1; ring
    have h2 : L.A / Real.Gamma L.p * k = L.B / Real.Gamma L.q := by
      rw [hk, mul_div_cancel₀ _ hA.ne']
    unfold rho
    rw [h1, ← h2]; ring
  refine ⟨u₀, hu0, fun u hu hlt => ?_, fun u hlt => ?_⟩
  · rw [e u hu]
    refine mul_neg_of_pos_of_neg (mul_pos hA (Real.rpow_pos_of_pos hu _)) (sub_neg.mpr ?_)
    rw [← huk]; exact Real.rpow_lt_rpow hu.le hlt hd
  · have hu := hu0.trans hlt
    rw [e u hu]
    refine mul_pos (mul_pos hA (Real.rpow_pos_of_pos hu _)) (sub_pos.mpr ?_)
    rw [← huk]; exact Real.rpow_lt_rpow hu0.le hlt hd

lemma rho_exp {s : ℝ} (hs : 0 < s) :
    IntegrableOn (fun u => L.rho u * Real.exp (-u * s)) (Ioi 0) ∧
      ∫ u in Ioi (0 : ℝ), L.rho u * Real.exp (-u * s) = L.v s := by
  obtain ⟨a1, a2⟩ := mellin_exp L.p0 hs
  obtain ⟨b1, b2⟩ := mellin_exp L.q0 hs
  have e : ∀ u, L.rho u * Real.exp (-u * s) =
      L.A / Real.Gamma L.p * (u ^ (L.p - 1) * Real.exp (-u * s)) -
        L.B / Real.Gamma L.q * (u ^ (L.q - 1) * Real.exp (-u * s)) := fun u => by
    unfold rho; ring
  simp_rw [e]
  refine ⟨(a1.const_mul _).sub (b1.const_mul _), ?_⟩
  rw [integral_sub (a1.const_mul _) (b1.const_mul _), integral_const_mul, integral_const_mul, a2,
    b2]
  have h1 := (Real.Gamma_pos_of_pos L.p0).ne'
  have h2 := (Real.Gamma_pos_of_pos L.q0).ne'
  unfold v; field_simp

lemma summable_v : Summable fun p : NZ => L.v (hexNat p.1) :=
  ((summable_Zs L.p1).mul_left _).sub ((summable_Zs L.hq).mul_left _)

lemma tsum_v : ∑' p : NZ, L.v (hexNat p.1) = L.A * Zs L.p - L.B * Zs L.q := by
  unfold v Zs
  rw [((summable_Zs L.p1).mul_left _).tsum_sub ((summable_Zs L.hq).mul_left _), tsum_mul_left,
    tsum_mul_left]

lemma rho_Th0 : IntegrableOn (fun u => L.rho u * Th 0 u) (Ioi 0) ∧
    ∫ u in Ioi (0 : ℝ), L.rho u * Th 0 u = ∑' p : NZ, L.v (hexNat p.1) := by
  obtain ⟨a1, a2⟩ := mellin_Th 0 (σ := L.p) (by simpa using L.p1)
  obtain ⟨b1, b2⟩ := mellin_Th 0 (σ := L.q) (by simpa using L.hq)
  have e : ∀ u, L.rho u * Th 0 u =
      L.A / Real.Gamma L.p * (u ^ (L.p - 1) * Th 0 u) -
        L.B / Real.Gamma L.q * (u ^ (L.q - 1) * Th 0 u) := fun u => by
    unfold rho; ring
  simp_rw [e]
  refine ⟨(a1.const_mul _).sub (b1.const_mul _), ?_⟩
  rw [integral_sub (a1.const_mul _) (b1.const_mul _), integral_const_mul, integral_const_mul, a2,
    b2, L.tsum_v]
  have h1 := (Real.Gamma_pos_of_pos L.p0).ne'
  have h2 := (Real.Gamma_pos_of_pos L.q0).ne'
  simp only [Nat.cast_zero, sub_zero]
  field_simp

/-- The normalised density. -/
noncomputable def om (u : ℝ) : ℝ := L.rho u * Mt u

lemma integral_om : IntegrableOn L.om (Ioi 0) ∧ ∫ u in Ioi (0 : ℝ), L.om u = 0 := by
  obtain ⟨a1, a2⟩ := mellin_Th 1 (σ := L.p + 1) (by simpa using L.p1)
  obtain ⟨b1, b2⟩ := mellin_Th 1 (σ := L.q + 1) (by simpa using L.hq)
  have e : ∀ u ∈ Ioi (0 : ℝ),
      L.A / Real.Gamma L.p * (u ^ (L.p + 1 - 1) * Th 1 u) -
        L.B / Real.Gamma L.q * (u ^ (L.q + 1 - 1) * Th 1 u) = L.om u := fun u hu => by
    have h1 : ∀ r : ℝ, u ^ (r + 1 - 1) = u ^ (r - 1) * u := fun r => by
      rw [show r + 1 - 1 = r - 1 + 1 by ring, Real.rpow_add_one (ne_of_gt hu)]
    unfold om rho Mt
    rw [h1, h1]; ring
  constructor
  · exact IntegrableOn.congr_fun ((a1.const_mul _).sub (b1.const_mul _)) e measurableSet_Ioi
  · rw [← setIntegral_congr_fun measurableSet_Ioi e,
      integral_sub (a1.const_mul _) (b1.const_mul _), integral_const_mul, integral_const_mul, a2,
      b2, Real.Gamma_add_one L.p0.ne', Real.Gamma_add_one L.q0.ne']
    have h1 := (Real.Gamma_pos_of_pos L.p0).ne'
    have h2 := (Real.Gamma_pos_of_pos L.q0).ne'
    have h3 := L.stat
    simp only [Nat.cast_one, add_sub_cancel_right]
    field_simp
    linarith

end PowPair

/-! ### Excesses -/

section excess

variable {N : ℕ} (s : Fin N → Fin N → ℝ)

/-- Gaussian excess divided by `M`. -/
noncomputable def FX (u : ℝ) : ℝ :=
  ((∑ i, ∑ j ∈ Finset.univ.erase i, Real.exp (-u * s i j)) - N * Th 0 u) / 2 / Mt u

/-- The excess for the potential `phi τ`. -/
noncomputable def dphi (τ : ℝ) : ℝ :=
  ((∑ i, ∑ j ∈ Finset.univ.erase i, phi τ (s i j)) - N * ∑' p : NZ, phi τ (hexNat p.1)) / 2

lemma hasDerivAt_FX {τ : ℝ} (hτ : 0 < τ) : HasDerivAt (FX s) (dphi s τ) τ := by
  have h1 : HasDerivAt (fun u => ∑ i, ∑ j ∈ Finset.univ.erase i, Real.exp (-u * s i j) / Mt u)
      (∑ i, ∑ j ∈ Finset.univ.erase i, phi τ (s i j)) τ :=
    HasDerivAt.fun_sum fun i _ => HasDerivAt.fun_sum fun j _ => hasDerivAt_ratio hτ (s i j)
  have hM := (Mt_pos hτ).ne'
  have h2 : HasDerivAt (fun u => Th 0 u / Mt u) (∑' p : NZ, phi τ (hexNat p.1)) τ := by
    refine ((hasDerivAt_Th 0 hτ).div (hasDerivAt_Mt hτ) hM).congr_deriv ?_
    rw [tsum_phi hτ]; field_simp; ring
  have h3 := ((h1.fun_sub (h2.const_mul (N : ℝ))).div_const 2)
  refine h3.congr_of_eventuallyEq (Filter.Eventually.of_forall fun u => ?_)
  unfold FX
  simp only [← Finset.sum_div]
  ring

variable {s} (h0 : ∀ τ, 0 < τ → 0 ≤ dphi s τ)

include h0

lemma FX_mono {u v : ℝ} (hu : 0 < u) (huv : u ≤ v) : FX s u ≤ FX s v := by
  have h1 : MonotoneOn (FX s) (Ioi 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ioi 0)
      (fun u hu => (hasDerivAt_FX s hu).continuousAt.continuousWithinAt)
      (fun u hu => ?_) (fun u hu => ?_)
    · rw [interior_Ioi] at hu
      exact (hasDerivAt_FX s hu).differentiableAt.differentiableWithinAt
    · rw [interior_Ioi] at hu
      rw [(hasDerivAt_FX s hu).deriv]; exact h0 u hu
  exact h1 hu (lt_of_lt_of_le hu huv) huv

variable (L : PowPair)

/-- The excess for the potential `v`. -/
noncomputable def _root_.LJ.PowPair.exc (L : PowPair) {N : ℕ} (s : Fin N → Fin N → ℝ) : ℝ :=
  ((∑ i, ∑ j ∈ Finset.univ.erase i, L.v (s i j)) - N * ∑' p : NZ, L.v (hexNat p.1)) / 2

omit h0 in
lemma exc_eq (hs : ∀ i j, i ≠ j → 0 < s i j) (u₀ : ℝ) :
    IntegrableOn (fun u => L.om u * (FX s u - FX s u₀)) (Ioi 0) ∧
      ∫ u in Ioi (0 : ℝ), L.om u * (FX s u - FX s u₀) = L.exc s := by
  obtain ⟨a1, a2⟩ := L.rho_Th0
  obtain ⟨b1, b2⟩ := L.integral_om
  have c1 : ∀ i, ∀ j ∈ Finset.univ.erase i,
      IntegrableOn (fun u => L.rho u * Real.exp (-u * s i j)) (Ioi 0) := fun i j hj =>
    (L.rho_exp (hs i j (Finset.ne_of_mem_erase hj).symm)).1
  have c1' : ∀ i, IntegrableOn (fun u => ∑ j ∈ Finset.univ.erase i,
      L.rho u * Real.exp (-u * s i j)) (Ioi 0) := fun i => integrable_finsetSum _ (c1 i)
  have c2 : IntegrableOn (fun u => ∑ i, ∑ j ∈ Finset.univ.erase i,
      L.rho u * Real.exp (-u * s i j)) (Ioi 0) := integrable_finsetSum _ fun i _ => c1' i
  have c3 : ∫ u in Ioi (0 : ℝ), ∑ i, ∑ j ∈ Finset.univ.erase i, L.rho u * Real.exp (-u * s i j) =
      ∑ i, ∑ j ∈ Finset.univ.erase i, L.v (s i j) := by
    rw [integral_finsetSum _ fun i _ => c1' i]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [integral_finsetSum _ (c1 i)]
    exact Finset.sum_congr rfl fun j hj =>
      (L.rho_exp (hs i j (Finset.ne_of_mem_erase hj).symm)).2
  have e : ∀ u ∈ Ioi (0 : ℝ), ((∑ i, ∑ j ∈ Finset.univ.erase i, L.rho u * Real.exp (-u * s i j)) -
      N * (L.rho u * Th 0 u)) / 2 - L.om u * FX s u₀ = L.om u * (FX s u - FX s u₀) := by
    intro u hu
    have hM := (Mt_pos hu).ne'
    have e1 : L.om u * FX s u = ((∑ i, ∑ j ∈ Finset.univ.erase i, L.rho u * Real.exp (-u * s i j)) -
      N * (L.rho u * Th 0 u)) / 2 := by
      simp only [← Finset.mul_sum]
      unfold PowPair.om FX
      field_simp
    rw [← e1]; ring
  have d1 : IntegrableOn (fun u => ((∑ i, ∑ j ∈ Finset.univ.erase i,
      L.rho u * Real.exp (-u * s i j)) - N * (L.rho u * Th 0 u)) / 2) (Ioi 0) :=
    (c2.sub (a1.const_mul (N : ℝ))).div_const 2
  have d2 : IntegrableOn (fun u => L.om u * FX s u₀) (Ioi 0) := b1.mul_const (FX s u₀)
  constructor
  · exact IntegrableOn.congr_fun (d1.sub d2) e measurableSet_Ioi
  · rw [← setIntegral_congr_fun measurableSet_Ioi e]
    rw [integral_sub d1 d2, integral_div, integral_sub c2 (a1.const_mul _), integral_const_mul,
      integral_mul_const, c3, a2, b2, zero_mul, sub_zero]
    rfl

omit h0 in
lemma _root_.LJ.setIntegral_pos_of_pos {f : ℝ → ℝ} {S : Set ℝ} (hS : MeasurableSet S)
    (hf : IntegrableOn f S) (h : ∀ x ∈ S, 0 < f x) (hv : volume S ≠ 0) : 0 < ∫ x in S, f x := by
  rw [setIntegral_pos_iff_support_of_nonneg_ae
    ((ae_restrict_iff' hS).mpr (Filter.Eventually.of_forall fun x hx => (h x hx).le)) hf]
  have e : Function.support f ∩ S = S := inter_eq_right.mpr fun x hx => (h x hx).ne'
  rw [e]; exact pos_iff_ne_zero.mpr hv

lemma om_nonneg_aux {u₀ : ℝ} (hu₀ : 0 < u₀) (hneg : ∀ u, 0 < u → u < u₀ → L.rho u < 0)
    (hpos : ∀ u, u₀ < u → 0 < L.rho u) {u : ℝ} (hu : 0 < u) :
    0 ≤ L.om u * (FX s u - FX s u₀) := by
  have hM := Mt_pos hu
  unfold PowPair.om
  rcases lt_trichotomy u u₀ with h | h | h
  · have h1 := FX_mono h0 hu h.le
    exact mul_nonneg_of_nonpos_of_nonpos (mul_neg_of_neg_of_pos (hneg u hu h) hM).le
      (by linarith)
  · rw [h, sub_self, mul_zero]
  · have h1 := FX_mono h0 hu₀ h.le
    exact mul_nonneg (mul_pos (hpos u h) hM).le (by linarith)

/-- The excess is at least the part of the integral over a subset. -/
lemma exc_ge_set (hs : ∀ i j, i ≠ j → 0 < s i j) {u₀ : ℝ} (hu₀ : 0 < u₀)
    (hneg : ∀ u, 0 < u → u < u₀ → L.rho u < 0) (hpos : ∀ u, u₀ < u → 0 < L.rho u) {S : Set ℝ}
    (hS : S ⊆ Ioi 0) : ∫ u in S, L.om u * (FX s u - FX s u₀) ≤ L.exc s := by
  obtain ⟨a, b⟩ := exc_eq L hs u₀
  rw [← b]
  refine setIntegral_mono_set a ?_ (Filter.Eventually.of_forall fun x hx => hS hx)
  exact (ae_restrict_iff' measurableSet_Ioi).mpr
    (Filter.Eventually.of_forall fun u hu => om_nonneg_aux h0 L hu₀ hneg hpos hu)

omit h0 s in
/-- The excess is at least a multiple of the increase of `F` over a suitable interval. -/
theorem exc_ge (L : PowPair) : ∃ α β c : ℝ, 4 ≤ α ∧ α < β ∧ β ≤ 5 ∧ 0 < c ∧
    ∀ (N : ℕ) (s : Fin N → Fin N → ℝ), (∀ i j, i ≠ j → 0 < s i j) →
      (∀ τ, 0 < τ → 0 ≤ dphi s τ) → c * (FX s β - FX s α) ≤ L.exc s := by
  obtain ⟨u₀, hu₀, hneg, hpos⟩ := L.rho_sign
  have hI := L.integral_om.1
  by_cases h : u₀ ≤ 9 / 2
  · have hS : Ioi (5 : ℝ) ⊆ Ioi 0 := Ioi_subset_Ioi (by norm_num)
    refine ⟨9 / 2, 5, ∫ u in Ioi (5 : ℝ), L.om u, by norm_num, by norm_num, le_rfl,
      setIntegral_pos_of_pos measurableSet_Ioi (hI.mono_set hS) (fun u hu => ?_) (by simp),
      fun N s hs h0 => ?_⟩
    · have hu5 : 5 < u := hu
      exact mul_pos (hpos u (by linarith)) (Mt_pos (by linarith))
    · refine le_trans ?_ (exc_ge_set h0 L hs hu₀ hneg hpos hS)
      rw [← integral_mul_const]
      refine setIntegral_mono_on ((hI.mono_set hS).mul_const _)
        ((exc_eq L hs u₀).1.mono_set hS) measurableSet_Ioi fun u hu => ?_
      have hu5 : 5 < u := hu
      have h1 : 0 < L.om u := mul_pos (hpos u (by linarith)) (Mt_pos (by linarith))
      have h2 := FX_mono h0 (by norm_num : (0 : ℝ) < 5) hu5.le
      have h3 := FX_mono h0 hu₀ h
      exact mul_le_mul_of_nonneg_left (by linarith) h1.le
  · have h' := not_le.mp h
    have hS : Ioo (0 : ℝ) 4 ⊆ Ioi 0 := Ioo_subset_Ioi_self
    refine ⟨4, 9 / 2, ∫ u in Ioo (0 : ℝ) 4, -L.om u, le_rfl, by norm_num, by norm_num,
      setIntegral_pos_of_pos measurableSet_Ioo (hI.mono_set hS).neg (fun u hu => ?_) (by simp),
      fun N s hs h0 => ?_⟩
    · exact neg_pos.mpr (mul_neg_of_neg_of_pos (hneg u hu.1 (by linarith [hu.2])) (Mt_pos hu.1))
    · refine le_trans ?_ (exc_ge_set h0 L hs hu₀ hneg hpos hS)
      rw [← integral_mul_const]
      refine setIntegral_mono_on ((hI.mono_set hS).neg.mul_const _)
        ((exc_eq L hs u₀).1.mono_set hS) measurableSet_Ioo fun u hu => ?_
      have h1 : L.om u < 0 :=
        mul_neg_of_neg_of_pos (hneg u hu.1 (by linarith [hu.2])) (Mt_pos hu.1)
      have h2 := FX_mono h0 hu.1 hu.2.le
      have h3 := FX_mono h0 (by norm_num : (0 : ℝ) < 9 / 2) h'.le
      have h4 := mul_le_mul_of_nonneg_left
        (by linarith : FX s (9 / 2) - FX s 4 ≤ FX s u₀ - FX s u) (neg_pos.mpr h1).le
      refine h4.trans (le_of_eq (by ring))

end excess

end LJ
