import LJLocal.GibbsLat
import LJLocal.CanonPhi

/-!
# Gibbs states: the central inequality

`gibbs_core` combines `dlr_le` and `mean_le`.  It replaces Steps 1, 3 of the proof in the paper
(upper and lower bound for the relative entropy); `partG_lower` is Step 4.
-/

open MeasureTheory Filter Set
open scoped ENNReal

namespace LJ.Local

open LJ

variable {P : Measure Config} {β μ : ℝ}

lemma attr_add (S : Config) {L : ℝ} {n : ℕ} {x : Fin n → Plane} (hxi : Function.Injective x)
    (hx : ∀ i, x i ∈ square 0 L) : attr L ((S.out (square 0 L)).add x) =
      ∑ i, nbr (S.out (square 0 L)) (x i) := by
  unfold attr
  rw [Config.out_add hx]
  exact S.setLIntegral_add (measurableSet_square 0 L) hxi hx _

theorem gibbs_core (hG : IsGibbs β μ P) (hβ : 0 < β) {L : ℝ} (hL : 0 < L) {a : Config → ℝ≥0∞}
    (ham : Measurable a) (hat : ∀ S, a S ≠ ⊤) {U : ∀ n : ℕ, (Fin n → Plane) → ℝ} {k z0 u0 : ℝ}
    (hU : poissonInt (square 0 L) (fun n x => ENNReal.ofReal (Real.exp (U n x))) ≤
      ENNReal.ofReal (Real.exp k))
    (hz : ∀ S : Config, ENNReal.ofReal (Real.exp z0) ≤
      partG β μ (square 0 L) (S.out (square 0 L)))
    (h : ∀ (S : Config) (n : ℕ), ∀ᵐ x : Fin n → Plane, (∀ i, x i ∈ square 0 L) →
      (a ((S.out (square 0 L)).add x)).toReal - β * (energy x - μ * n) ≤ U n x + u0) :
    ∫⁻ S, a S ∂P ≤ ENNReal.ofReal β * ∫⁻ S, attr L S ∂P + ENNReal.ofReal (k + u0 - z0) := by
  classical
  haveI := hG.prob
  set Λ := square 0 L with hΛ
  set b : Config → ℝ≥0∞ := fun S => ENNReal.ofReal β * attr L S with hb
  have hbm : Measurable b := (measurable_attr L).const_mul _
  set c : ℝ := z0 - k - u0 with hc
  set f : Config → ℝ≥0∞ := fun S => if b S = ⊤ then 0 else
    ENNReal.ofReal (Real.exp ((a S).toReal - (b S).toReal + c)) with hf
  have hfm : Measurable f := Measurable.ite (hbm (measurableSet_singleton ⊤)) measurable_const
    (Real.measurable_exp.comp ((ham.ennreal_toReal.sub hbm.ennreal_toReal).add_const c)).ennreal_ofReal
  have hβ0 : ENNReal.ofReal β ≠ 0 := (ENNReal.ofReal_pos.mpr hβ).ne'
  have h1 : ∫⁻ S, f S ∂P ≤ 1 := by
    refine dlr_le hG hL hfm (K := ENNReal.ofReal (Real.exp k))
      (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne' ENNReal.ofReal_ne_top hU
      (Eventually.of_forall fun S _ n => ?_)
    filter_upwards [ae_injective n, h S n] with x hxi hx hm
    have hx1 := hx hm
    set ξ := S.out Λ with hξ
    have hbx : b (ξ.add x) = ENNReal.ofReal β * ∑ i, nbr ξ (x i) := by
      simp only [hb]; rw [hξ, attr_add S hxi hm]
    by_cases ht : b (ξ.add x) = ⊤
    · simp only [hf]; rw [if_pos ht, mul_zero, mul_zero]; exact zero_le
    have hs : ∑ i, nbr ξ (x i) ≠ ⊤ := by
      intro h'
      rw [hbx, h', ENNReal.mul_top hβ0] at ht
      exact ht rfl
    have ho := outer_ge hs
    have hbr : (b (ξ.add x)).toReal = β * (∑ i, nbr ξ (x i)).toReal := by
      rw [hbx, ENNReal.toReal_mul, ENNReal.toReal_ofReal hβ.le]
    set w := (∑ i, nbr ξ (x i)).toReal with hw
    simp only [hf]
    rw [if_neg ht, hbr]
    unfold gWeight
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add,
      ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
    refine le_trans ?_ (mul_le_mul_left (hz S) _)
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
    refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_)
    have h3 : 0 ≤ β * (outer x ξ + w) := mul_nonneg hβ.le (by linarith)
    rw [hc]
    linarith
  have h2 := mean_le ham hbm hat h1
  have h3 : ∫⁻ S, b S ∂P = ENNReal.ofReal β * ∫⁻ S, attr L S ∂P :=
    lintegral_const_mul _ (measurable_attr L)
  rw [h3] at h2
  refine le_self_add.trans (h2.trans (le_of_eq ?_))
  congr 2; rw [hc]; ring

/-- Exponential series: the Poisson expectation of `ζ^N e^{D}`. -/
lemma poissonInt_exp_le {L : ℝ} (hL : 0 ≤ L) {D : ∀ n : ℕ, (Fin n → Plane) → ℝ} {ζ κ : ℝ}
    (hζ : 0 < ζ) (hκ : 0 ≤ κ)
    (h : ∀ n, ∫⁻ x in univ.pi (fun _ : Fin n => square 0 L), ENNReal.ofReal (Real.exp (D n x)) ≤
      ENNReal.ofReal (κ ^ n)) :
    poissonInt (square 0 L) (fun n x => ENNReal.ofReal (Real.exp (n * Real.log ζ + D n x))) ≤
      ENNReal.ofReal (Real.exp (-L ^ 2 + ζ * κ)) := by
  unfold poissonInt
  rw [volume_square 0 hL, ENNReal.toReal_ofReal (by positivity), Real.exp_add,
    ENNReal.ofReal_mul (Real.exp_pos _).le]
  refine mul_le_mul_right ?_ _
  have hs := Real.summable_pow_div_factorial (ζ * κ)
  have he : Real.exp (ζ * κ) = ∑' n : ℕ, (ζ * κ) ^ n / n.factorial := by
    rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
  rw [he, ENNReal.ofReal_tsum_of_nonneg (fun n => by positivity) hs]
  refine ENNReal.tsum_le_tsum fun n => ?_
  have e : ∀ x : Fin n → Plane, ENNReal.ofReal (Real.exp (n * Real.log ζ + D n x)) =
      ENNReal.ofReal (ζ ^ n) * ENNReal.ofReal (Real.exp (D n x)) := by
    intro x
    rw [Real.exp_add, mul_comm (n : ℝ), Real.exp_mul, Real.exp_log hζ, Real.rpow_natCast,
      ENNReal.ofReal_mul (by positivity)]
  simp only [e]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  calc (n.factorial : ℝ≥0∞)⁻¹ * (ENNReal.ofReal (ζ ^ n) *
        ∫⁻ x in univ.pi (fun _ : Fin n => square 0 L), ENNReal.ofReal (Real.exp (D n x)))
      ≤ (n.factorial : ℝ≥0∞)⁻¹ * (ENNReal.ofReal (ζ ^ n) * ENNReal.ofReal (κ ^ n)) := by
        gcongr; exact h n
    _ = _ := by
        rw [← ENNReal.ofReal_mul (by positivity), ← mul_pow, ENNReal.ofReal_div_of_pos
          (by positivity), ENNReal.ofReal_natCast, ENNReal.div_eq_inv_mul]

/-! ### The lower bound for the partition function -/

lemma V_nonpos {r : ℝ} (hr : 1 ≤ r) : V r ≤ 0 := by
  have e : V r = (r ^ 6)⁻¹ * ((r ^ 6)⁻¹ - 2) := by
    unfold V; rw [show r ^ 12 = (r ^ 6) ^ 2 by ring, ← inv_pow]; ring
  have h1 : (r ^ 6)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ hr)
  have h2 : 0 ≤ (r ^ 6)⁻¹ := by positivity
  rw [e]
  exact mul_nonpos_of_nonneg_of_nonpos h2 (by linarith)

/-- Points far from the boundary are attracted by the points outside. -/
lemma outer_nonpos {L : ℝ} {n : ℕ} {x : Fin n → Plane} (hx : ∀ i, x i ∈ innerSq 0 L 1)
    (S : Config) : outer x (S.out (square 0 L)) ≤ 0 := by
  unfold outer
  refine Finset.sum_nonpos fun i _ => tsum_nonpos fun y => V_nonpos ?_
  rw [dist_eq_norm]
  exact le_norm_of_inner (hx i) y.2.2

/-- The exponent in the lower bound for the partition function. -/
noncomputable def zLow (β μ t L : ℝ) : ℝ :=
  -L ^ 2 + (winC (spc t) L).card * Real.log (Real.pi / (Real.exp 1 * 2400 * β)) -
    β * ((winC (spc t) L).card * eT t - bdS (spc t) (winC (spc t) L) / 2 -
      μ * (winC (spc t) L).card)

theorem partG_lower (hβ : 1e12 ≤ β) {t : ℝ} (ht : 1 ≤ t) (ht2 : t ≤ 2) {L : ℝ} (hL : 0 ≤ L)
    (S : Config) : ENNReal.ofReal (Real.exp (zLow β μ t L)) ≤
      partG β μ (square 0 L) (S.out (square 0 L)) := by
  classical
  have hβ0 : 0 < β := lt_of_lt_of_le (by norm_num) hβ
  have hℓ := spc_ge ht ht2
  have hℓ0 := spc_pos ht
  set ℓ := spc t with hℓd
  set C := winC ℓ L with hC
  set N := C.card with hN
  set e : Fin N ≃ C := C.equivFin.symm with he
  set p : Fin N → ℤ × ℤ := fun i => (e i).1 with hp
  have hpi : Function.Injective p := Subtype.val_injective.comp e.injective
  set Λ' := innerSq 0 L 1 with hΛ'
  have hball : ∀ i, Metric.closedBall (triPoint ℓ (p i)) 1e-6 ⊆ Λ' := by
    intro i y hy
    have h1 := (mem_winC hℓ0).mp (e i).2
    rw [mem_closedBall_iff_norm] at hy
    refine mem_innerSq.mpr fun j => ?_
    have h2 := (abs_le.mp ((abs_coord_le _ j).trans hy))
    have e1 : (y - triPoint ℓ (p i)) j = y j - triPoint ℓ (p i) j := rfl
    have e0 : (0 : Plane) j = 0 := rfl
    rw [e1] at h2
    rw [e0]
    have h3 := h1 j
    norm_num at h2
    constructor <;> linarith [h2.1, h2.2, h3.1, h3.2]
  have hlow := free_lower hℓ hpi hball (C := 2400) (by norm_num) (C2_le hℓ) hβ0 (by linarith)
  set A := Real.pi / (Real.exp 1 * 2400 * β) with hA
  have hA0 : 0 < A := by have := Real.pi_pos; positivity
  have hE : energy (fun i => triPoint ℓ (p i)) = N * eT t - bdS ℓ C / 2 := energy_sites ht e
  -- the integrand
  have hint : ENNReal.ofReal (Real.exp (-β * (eTri - μ) * N)) *
      partZ (volume.restrict (univ.pi fun _ : Fin N => Λ')) excess β ≤
      ∫⁻ x in univ.pi (fun _ : Fin N => square 0 L), gWeight β μ (S.out (square 0 L)) x := by
    unfold partZ
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine le_trans ?_ (lintegral_mono_set (pi_mono fun _ _ => innerSq_subset zero_le_one))
    refine setLIntegral_mono' (MeasurableSet.univ_pi fun _ => measurableSet_innerSq _ _ _) fun x hx => ?_
    have h1 := outer_nonpos (fun i => hx i (mem_univ i)) S
    unfold gWeight
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
    refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_)
    have e1 : excess x = energy x - N * eTri := rfl
    have h2 : 0 ≤ β * -outer x (S.out (square 0 L)) := mul_nonneg hβ0.le (by linarith)
    rw [e1]; linarith
  have hfac : (N.factorial : ℝ≥0∞) ≠ 0 := by exact_mod_cast N.factorial_ne_zero
  have hfac' : (N.factorial : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
  have h2 : ENNReal.ofReal (A ^ N * Real.exp (-β * (N * eT t - bdS ℓ C / 2 - μ * N))) ≤
      (N.factorial : ℝ≥0∞)⁻¹ *
        ∫⁻ x in univ.pi (fun _ : Fin N => square 0 L), gWeight β μ (S.out (square 0 L)) x := by
    refine le_trans ?_ (mul_le_mul_right ((mul_le_mul_right hlow _).trans hint) _)
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, mul_assoc (N.factorial : ℝ),
      mul_left_comm, ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast, ← mul_assoc,
      ENNReal.inv_mul_cancel hfac hfac', one_mul]
    refine le_of_eq ?_
    congr 1
    have e1 : excess (fun i => triPoint ℓ (p i)) = N * eT t - bdS ℓ C / 2 - N * eTri := by
      rw [← hE]; rfl
    rw [e1, mul_left_comm, ← Real.exp_add]
    congr 2; ring
  unfold partG poissonInt
  rw [volume_square 0 hL, ENNReal.toReal_ofReal (by positivity)]
  have e3 : Real.exp (zLow β μ t L) = Real.exp (-L ^ 2) *
      (A ^ N * Real.exp (-β * (N * eT t - bdS ℓ C / 2 - μ * N))) := by
    unfold zLow
    rw [← hℓd, ← hC, ← hN, ← hA]
    have e4 : A ^ N = Real.exp (N * Real.log A) := by
      rw [mul_comm, Real.exp_mul, Real.exp_log hA0, Real.rpow_natCast]
    rw [e4, ← Real.exp_add, ← Real.exp_add]
    congr 1; ring
  rw [e3, ENNReal.ofReal_mul (Real.exp_pos _).le]
  exact mul_le_mul_right (h2.trans (ENNReal.le_tsum (f := fun n : ℕ => (n.factorial : ℝ≥0∞)⁻¹ *
    ∫⁻ x in univ.pi (fun _ : Fin n => square 0 L), gWeight β μ (S.out (square 0 L)) x) N)) _

lemma partG_lower_empty {L : ℝ} (hL : 0 ≤ L) (S : Config) : ENNReal.ofReal (Real.exp (-L ^ 2)) ≤
    partG β μ (square 0 L) (S.out (square 0 L)) := by
  have h := partG_ge β μ (square 0 L) (S.out (square 0 L))
  rwa [volume_square 0 hL, ENNReal.toReal_ofReal (by positivity)] at h

end LJ.Local
