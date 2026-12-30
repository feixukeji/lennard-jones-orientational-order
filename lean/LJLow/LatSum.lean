import LJLocal.LatPair
import LJLocal.Hex
import LJ.Gen.Rep

/-!
# Lattice sums of functions with power decay
-/

open MeasureTheory Set Filter Topology
open scoped Real

namespace LJ.Low

open LJ
open OAI.SharpPlanar (hexNat)

/-- The decay function `(1 + |z|)^{-r}`. -/
noncomputable def dcy (r : ℝ) (z : Plane) : ℝ := (1 + ‖z‖) ^ (-r)

lemma dcy_pos (r : ℝ) (z : Plane) : 0 < dcy r z := Real.rpow_pos_of_pos (by positivity) _

lemma dcy_neg (r : ℝ) (z : Plane) : dcy r (-z) = dcy r z := by unfold dcy; rw [norm_neg]

lemma dcy_sub_comm (r : ℝ) (x y : Plane) : dcy r (x - y) = dcy r (y - x) := by
  unfold dcy; rw [norm_sub_rev]

/-- Peetre's inequality. -/
lemma dcy_shift {r : ℝ} (hr : 0 ≤ r) (z x : Plane) : dcy r (z - x) ≤ (1 + ‖z‖) ^ r * dcy r x := by
  have h1 : 0 < 1 + ‖z‖ := by positivity
  have h2 : 0 < 1 + ‖x‖ := by positivity
  have h3 : 0 < 1 + ‖z - x‖ := by positivity
  have h4 : 1 + ‖x‖ ≤ (1 + ‖z‖) * (1 + ‖z - x‖) := by
    have := norm_le_norm_add_norm_sub' x z
    rw [norm_sub_rev] at this
    nlinarith [norm_nonneg z, norm_nonneg (z - x)]
  unfold dcy
  rw [Real.rpow_neg h3.le, Real.rpow_neg h2.le, ← div_eq_mul_inv,
    le_div_iff₀ (Real.rpow_pos_of_pos h2 _), inv_mul_le_iff₀ (Real.rpow_pos_of_pos h3 _),
    ← Real.mul_rpow h3.le h1.le, mul_comm]
  exact Real.rpow_le_rpow h2.le h4 hr

lemma dcy_mono {r s : ℝ} (h : r ≤ s) (z : Plane) : dcy s z ≤ dcy r z :=
  Real.rpow_le_rpow_of_exponent_le (by linarith [norm_nonneg z]) (neg_le_neg h)

lemma dcy_le_one {r : ℝ} (hr : 0 ≤ r) (z : Plane) : dcy r z ≤ 1 :=
  Real.rpow_le_one_of_one_le_of_nonpos (by linarith [norm_nonneg z]) (by linarith)

/-- Decay at distance at least `R`. -/
lemma dcy_far {r s R : ℝ} (hs : s ≤ r) (hR : 0 ≤ R) {z : Plane} (hz : R ≤ ‖z‖) :
    dcy r z ≤ (1 + R) ^ (-(r - s)) * dcy s z := by
  have h1 : 0 < 1 + ‖z‖ := by positivity
  have e : dcy r z = (1 + ‖z‖) ^ (-(r - s)) * dcy s z := by
    unfold dcy; rw [← Real.rpow_add h1]; congr 1; ring
  rw [e]
  refine mul_le_mul_of_nonneg_right ?_ (dcy_pos _ _).le
  exact Real.rpow_le_rpow_of_nonpos (by linarith) (by linarith) (by linarith)

lemma dcy_mul (r s : ℝ) (z : Plane) : dcy r z * dcy s z = dcy (r + s) z := by
  have h1 : 0 < 1 + ‖z‖ := by positivity
  unfold dcy; rw [← Real.rpow_add h1]; congr 1; ring

section

variable {ℓ : ℝ}

lemma triPoint_zero' (ℓ : ℝ) : triPoint ℓ 0 = 0 := by
  ext i; fin_cases i <;> simp [triPoint]

lemma triPoint_add' (ℓ : ℝ) (p q : ℤ × ℤ) : triPoint ℓ (p + q) = triPoint ℓ p + triPoint ℓ q := by
  ext i
  fin_cases i <;> simp [triPoint] <;> ring

lemma triPoint_sub' (ℓ : ℝ) (p q : ℤ × ℤ) : triPoint ℓ (p - q) = triPoint ℓ p - triPoint ℓ q := by
  rw [sub_eq_add_neg, triPoint_add', Local.triPoint_neg, sub_eq_add_neg]

lemma norm_triPoint_pos (hℓ : 0 < ℓ) {p : ℤ × ℤ} (hp : p ≠ 0) : ℓ ≤ ‖triPoint ℓ p‖ := by
  have h1 := norm_triPoint_sq ℓ p
  have h2 : (1 : ℝ) ≤ hexNat p := by exact_mod_cast one_le_hexNat ⟨p, hp⟩
  refine (pow_le_pow_iff_left₀ hℓ.le (norm_nonneg _) two_ne_zero).mp ?_
  rw [h1]
  exact le_mul_of_one_le_right (sq_nonneg _) h2

lemma triPoint_ne_zero (hℓ : 0 < ℓ) {p : ℤ × ℤ} (hp : p ≠ 0) : triPoint ℓ p ≠ 0 :=
  norm_pos_iff.mp (hℓ.trans_le (norm_triPoint_pos hℓ hp))

lemma triPoint_injective (hℓ : 0 < ℓ) : Function.Injective (triPoint ℓ) := fun p q h => by
  by_contra hne
  exact triPoint_ne_zero hℓ (sub_ne_zero.mpr hne) (by rw [triPoint_sub', h, sub_self])

/-- From the punctured lattice to the lattice. -/
lemma summable_of_nz {G : ℤ × ℤ → ℝ} (h : Summable fun p : NZ => G p.1) : Summable G := by
  refine (Finset.summable_compl_iff ({0} : Finset (ℤ × ℤ))).mp ?_
  exact (Equiv.subtypeEquivRight (p := fun d => d ∉ ({0} : Finset (ℤ × ℤ))) (q := fun d => d ≠ 0)
    (fun d => by simp)).summable_iff.mpr h

lemma summable_dcy_zero (hℓ : 0 < ℓ) {r : ℝ} (hr : 2 < r) :
    Summable fun p : ℤ × ℤ => dcy r (triPoint ℓ p) := by
  refine summable_of_nz ?_
  refine Summable.of_nonneg_of_le (fun p => (dcy_pos _ _).le) (fun p => ?_)
    ((summable_Zs (σ := r / 2) (by linarith)).mul_left (ℓ ^ (-r)))
  have h1 := norm_triPoint_sq ℓ p.1
  have h0 := hexNat_pos p
  have h2 : 0 < ‖triPoint ℓ p.1‖ := hℓ.trans_le (norm_triPoint_pos hℓ p.2)
  have e : ‖triPoint ℓ p.1‖ = ℓ * Real.sqrt (hexNat p.1) := by
    refine (pow_left_inj₀ h2.le (by positivity) two_ne_zero).mp ?_
    rw [h1, mul_pow, Real.sq_sqrt h0.le]
  have e2 : ℓ ^ (-r) * (hexNat p.1 : ℝ) ^ (-(r / 2)) = ‖triPoint ℓ p.1‖ ^ (-r) := by
    rw [e, Real.mul_rpow hℓ.le (Real.sqrt_nonneg _), Real.sqrt_eq_rpow, ← Real.rpow_mul h0.le]
    congr 2; ring
  rw [e2]
  exact Real.rpow_le_rpow_of_nonpos h2 (by linarith) (by linarith)

lemma summable_dcy (hℓ : 0 < ℓ) {r : ℝ} (hr : 2 < r) (z : Plane) :
    Summable fun p : ℤ × ℤ => dcy r (z - triPoint ℓ p) :=
  Summable.of_nonneg_of_le (fun p => (dcy_pos _ _).le) (fun p => dcy_shift (by linarith) _ _)
    ((summable_dcy_zero hℓ hr).mul_left _)

/-- Every point is within `ℓ` of a lattice point. -/
lemma exists_near (hℓ : 0 < ℓ) (z : Plane) : ∃ p : ℤ × ℤ, ‖z - triPoint ℓ p‖ ≤ 2 / 3 * ℓ := by
  have ha := aLJ_pos
  obtain ⟨p, hp⟩ := Local.exists_near_lattice ((aLJ / ℓ) • z)
  refine ⟨p, ?_⟩
  have e : (aLJ / ℓ) • z - Local.ev p = (aLJ / ℓ) • (z - triPoint ℓ p) := by
    have h1 : Local.ev p = (aLJ / ℓ) • triPoint ℓ p := by
      change triPoint aLJ p = _
      rw [Local.triPoint_smul aLJ, Local.triPoint_smul ℓ, smul_smul, div_mul_cancel₀ _ hℓ.ne']
    rw [h1, smul_sub]
  have hc : 0 < aLJ / ℓ := div_pos ha hℓ
  rw [e, norm_smul, Real.norm_of_nonneg hc.le] at hp
  have h2 : aLJ / ℓ * ‖z - triPoint ℓ p‖ ≤ aLJ / ℓ * (2 / 3 * ℓ) := by
    refine hp.trans (le_of_eq ?_); field_simp
  exact le_of_mul_le_mul_left h2 hc

/-- The lattice sum of the decay function is bounded uniformly in the shift. -/
theorem exists_dcy_bound (hℓ : 0 < ℓ) {r : ℝ} (hr : 2 < r) : ∃ K : ℝ, 0 < K ∧
    ∀ z : Plane, ∑' p : ℤ × ℤ, dcy r (z - triPoint ℓ p) ≤ K := by
  have hs := summable_dcy_zero hℓ hr
  have h0 : 0 ≤ ∑' p : ℤ × ℤ, dcy r (triPoint ℓ p) := tsum_nonneg fun p => (dcy_pos _ _).le
  refine ⟨(1 + ℓ) ^ r * ∑' p : ℤ × ℤ, dcy r (triPoint ℓ p) + 1, by positivity, fun z => ?_⟩
  obtain ⟨q, hq⟩ := exists_near hℓ z
  have e : ∑' p : ℤ × ℤ, dcy r (z - triPoint ℓ p) =
      ∑' p : ℤ × ℤ, dcy r (z - triPoint ℓ q - triPoint ℓ p) := by
    rw [← (Equiv.addLeft q).tsum_eq (fun p => dcy r (z - triPoint ℓ p))]
    refine tsum_congr fun p => ?_
    simp only [Equiv.coe_addLeft]
    rw [triPoint_add']; congr 1; abel
  rw [e]
  have h1 : ∑' p : ℤ × ℤ, dcy r (z - triPoint ℓ q - triPoint ℓ p) ≤
      ∑' p : ℤ × ℤ, (1 + ℓ) ^ r * dcy r (triPoint ℓ p) := by
    refine (summable_dcy hℓ hr _).tsum_le_tsum (fun p => ?_) (hs.mul_left _)
    refine (dcy_shift (by linarith) _ _).trans (mul_le_mul_of_nonneg_right ?_ (dcy_pos _ _).le)
    exact Real.rpow_le_rpow (by positivity) (by linarith) (by linarith)
  rw [tsum_mul_left] at h1
  linarith

/-- Partial sums at distance at least `R` are small, uniformly. -/
theorem exists_dcy_tail (hℓ : 0 < ℓ) {r : ℝ} (hr : 2 < r) : ∃ K s : ℝ, 0 < K ∧ 0 < s ∧
    ∀ (z : Plane) (R : ℝ), 0 ≤ R → ∀ T : Set (ℤ × ℤ), (∀ p ∈ T, R ≤ ‖z - triPoint ℓ p‖) →
      ∑' p : T, dcy r (z - triPoint ℓ p.1) ≤ K * (1 + R) ^ (-s) := by
  obtain ⟨s, hs0, hr1⟩ : ∃ s : ℝ, 0 < s ∧ 2 < r - s :=
    ⟨(r - 2) / 2, by linarith, by linarith⟩
  obtain ⟨K, hK, h⟩ := exists_dcy_bound hℓ hr1
  refine ⟨K, s, hK, hs0, fun z R hR T hT => ?_⟩
  have hp : 0 ≤ (1 + R) ^ (-s) := Real.rpow_nonneg (by linarith) _
  have h2 : Summable fun p : ℤ × ℤ => dcy (r - s) (z - triPoint ℓ p) := summable_dcy hℓ hr1 z
  have h3 : Summable fun p : ℤ × ℤ => dcy r (z - triPoint ℓ p) := summable_dcy hℓ hr z
  have h4 : Summable fun p : T => dcy r (z - triPoint ℓ p.1) := h3.subtype T
  have h5 : Summable fun p : T => dcy (r - s) (z - triPoint ℓ p.1) := h2.subtype T
  have h1 : ∀ p : T, dcy r (z - triPoint ℓ p.1) ≤
      (1 + R) ^ (-s) * dcy (r - s) (z - triPoint ℓ p.1) := fun p => by
    have := dcy_far (r := r) (s := r - s) (by linarith) hR (hT p.1 p.2)
    rwa [sub_sub_cancel] at this
  have h6 : ∑' p : T, dcy r (z - triPoint ℓ p.1) ≤
      (1 + R) ^ (-s) * ∑' p : T, dcy (r - s) (z - triPoint ℓ p.1) := by
    rw [← tsum_mul_left]
    exact h4.tsum_le_tsum h1 (h5.mul_left _)
  have h7 : ∑' p : T, dcy (r - s) (z - triPoint ℓ p.1) ≤
      ∑' p : ℤ × ℤ, dcy (r - s) (z - triPoint ℓ p) :=
    Summable.tsum_subtype_le (fun p : ℤ × ℤ => dcy (r - s) (z - triPoint ℓ p)) T
      (fun p => (dcy_pos _ _).le) h2
  have h8 := mul_le_mul_of_nonneg_left (h7.trans (h z)) hp
  linarith

end

end LJ.Low