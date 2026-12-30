import LJLocal.StatementCanon
import LJLocal.CanonPhi

/-!
# Theorem 1.6 (a): the frozen boundary ensemble
-/

open MeasureTheory
open scoped Real ENNReal

namespace LJ.Local

open LJ

variable {N : ℕ}

/-! ### Comparison of the partition functions -/

lemma boltz_eq {X : Type*} [MeasurableSpace X] (ν : Measure X) (E : X → ℝ) (β : ℝ) :
    ((ν.withDensity fun x => ENNReal.ofReal (Real.exp (-β * E x))) Set.univ)⁻¹ •
      (ν.withDensity fun x => ENNReal.ofReal (Real.exp (-β * E x))) = boltz ν E β := by
  unfold boltz partZ
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]

/-- `(A N/β)^N ≤ e^{NL} N! (π/(eCβ))^N` if `A e² C / π ≤ e^L`. -/
lemma pow_ratio {A C β L : ℝ} (hA : 0 < A) (hC : 0 < C) (hβ : 0 < β)
    (h : A * Real.exp 1 ^ 2 * C / π ≤ Real.exp L) :
    (A * N / β) ^ N ≤
      Real.exp (N * L) * ((N.factorial : ℝ) * (π / (Real.exp 1 * C * β)) ^ N) := by
  have hN : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have he := Real.exp_pos 1
  have hpi := Real.pi_pos
  have hNf : ((N : ℝ) * (Real.exp 1)⁻¹) ^ N ≤ N.factorial := by
    have h1 := Real.pow_div_factorial_le_exp (N : ℝ) hN N
    rw [div_le_iff₀ (by exact_mod_cast Nat.factorial_pos N)] at h1
    rw [mul_pow, inv_pow, ← Real.exp_nat_mul, mul_one, ← div_eq_mul_inv,
      div_le_iff₀ (Real.exp_pos _), mul_comm]
    exact h1
  have e : (A * N / β) ^ N = (A * Real.exp 1 ^ 2 * C / π) ^ N *
      (((N : ℝ) * (Real.exp 1)⁻¹) ^ N * (π / (Real.exp 1 * C * β)) ^ N) := by
    rw [← mul_pow, ← mul_pow]
    congr 1
    field_simp
  rw [e, Real.exp_nat_mul]
  exact mul_le_mul (pow_le_pow_left₀ (by positivity) h N)
    (mul_le_mul_of_nonneg_right hNf (by positivity)) (by positivity) (by positivity)

lemma exp_one_sq_le : Real.exp 1 ^ 2 ≤ 7.3892 := by
  have h := Real.exp_one_lt_d9
  refine (pow_le_pow_left₀ (Real.exp_pos 1).le h.le 2).trans (by norm_num)

lemma const_frozen : 16 * (2 * 65 ^ 6 * 1.545) * Real.exp 1 ^ 2 * 2400 / π ≤ Real.exp 38 := by
  have h1 := exp_one_sq_le
  have h2 := Real.pi_gt_d6
  have h3 : Real.exp 38 = Real.exp 1 ^ 38 := by rw [← Real.exp_nat_mul]; norm_num
  have h4 : (2.2e16 : ℝ) ≤ Real.exp 1 ^ 38 := by
    refine le_trans ?_ (pow_le_pow_left₀ (by norm_num)
      (show (2.71 : ℝ) ≤ Real.exp 1 by linarith [Real.exp_one_gt_d9]) 38)
    norm_num
  rw [h3, div_le_iff₀ Real.pi_pos]
  have h5 := mul_le_mul h4 h2.le (by norm_num) (by positivity)
  have h6 := mul_le_mul_of_nonneg_left h1 (show (0 : ℝ) ≤ 16 * (2 * 65 ^ 6 * 1.545) * 2400 by
    norm_num)
  norm_num at h5 h6 ⊢
  linarith

/-! ### Voronoi cells and squares -/

lemma triPoint_coord (ℓ : ℝ) (v : ℤ × ℤ) : triPoint ℓ v 0 = ℓ * (v.1 + v.2 / 2) ∧
    triPoint ℓ v 1 = ℓ * (√3 / 2 * v.2) := by
  constructor <;> simp [triPoint] <;> ring

/-- A Voronoi cell of `ℓ A₂` lies in a box of size `ℓ × 1.16 ℓ`. -/
lemma voronoi_box {ℓ : ℝ} (hℓ : 0 < ℓ) {p : ℤ × ℤ} {z : Plane} (hz : z ∈ voronoi ℓ p) :
    |z 0 - triPoint ℓ p 0| ≤ ℓ / 2 ∧ |z 1 - triPoint ℓ p 1| ≤ 58 / 100 * ℓ := by
  set w := z - triPoint ℓ p with hw
  have w0 : z 0 - triPoint ℓ p 0 = w 0 := by rw [hw, PiLp.sub_apply]
  have w1 : z 1 - triPoint ℓ p 1 = w 1 := by rw [hw, PiLp.sub_apply]
  rw [w0, w1]
  have key : ∀ v : ℤ × ℤ, 2 * (w 0 * triPoint ℓ v 0 + w 1 * triPoint ℓ v 1) ≤
      triPoint ℓ v 0 ^ 2 + triPoint ℓ v 1 ^ 2 := by
    intro v
    have h1 := hz (p + v)
    rw [triPoint_add, ← sub_sub, ← hw] at h1
    have h2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
    have e0 : (w - triPoint ℓ v) 0 = w 0 - triPoint ℓ v 0 := rfl
    have e1 : (w - triPoint ℓ v) 1 = w 1 - triPoint ℓ v 1 := rfl
    rw [norm_sq_coord, norm_sq_coord, e0, e1] at h2
    linarith
  have hs : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hs1 : (1.73 : ℝ) ≤ √3 := Real.le_sqrt_of_sq_le (by norm_num)
  have k1 := key (1, 0)
  have k2 := key (-1, 0)
  have k3 := key (0, 1)
  have k4 := key (-1, 1)
  have k5 := key (0, -1)
  have k6 := key (1, -1)
  simp only [triPoint_coord, Int.cast_one, Int.cast_zero, Int.cast_neg] at k1 k2 k3 k4 k5 k6
  have q3 : (ℓ * (√3 / 2 * 1)) ^ 2 = 3 / 4 * ℓ ^ 2 := by
    rw [mul_pow, mul_one, div_pow, hs]; ring
  have q4 : (ℓ * (√3 / 2 * -1)) ^ 2 = 3 / 4 * ℓ ^ 2 := by
    rw [mul_neg_one, mul_neg, neg_sq, mul_pow, div_pow, hs]; ring
  rw [q3] at k3 k4
  rw [q4] at k5 k6
  have a1 : w 0 ≤ ℓ / 2 := by
    refine le_of_mul_le_mul_left ?_ hℓ; linarith
  have a2 : -w 0 ≤ ℓ / 2 := by
    refine le_of_mul_le_mul_left ?_ hℓ; linarith
  have b1 : w 1 * √3 ≤ ℓ := by
    refine le_of_mul_le_mul_left ?_ hℓ; linarith
  have b2 : -w 1 * √3 ≤ ℓ := by
    refine le_of_mul_le_mul_left ?_ hℓ; linarith
  have c : ∀ y : ℝ, y * √3 ≤ ℓ → y ≤ 58 / 100 * ℓ := by
    intro y hy
    by_contra h
    have h1 := not_le.mp h
    have h2 := mul_le_mul h1.le hs1 (by norm_num) (by linarith)
    norm_num at h2
    linarith
  refine ⟨abs_le.mpr ⟨by linarith, a1⟩, abs_le.mpr ⟨?_, c _ b1⟩⟩
  linarith [c _ b2]

/-- The squares of side `ℓ/2` meeting the container: at most `16` for each site. -/
lemma box_cells {ℓ : ℝ} (hℓ : 0 < ℓ) {S : Finset (ℤ × ℤ)} {Λ : Set Plane}
    (h : ∀ z ∈ Λ, ∃ p ∈ S, z ∈ voronoi ℓ p) :
    ∃ M : Finset (ℤ × ℤ), (∀ z ∈ Λ, cellIdx (ℓ / 2) z ∈ M) ∧ M.card ≤ 16 * S.card := by
  classical
  set bx : ℤ × ℤ → Finset (ℤ × ℤ) := fun p =>
    Finset.Icc (⌊triPoint ℓ p 0 / (ℓ / 2)⌋ - 1) (⌊triPoint ℓ p 0 / (ℓ / 2)⌋ + 1) ×ˢ
      Finset.Icc (⌊triPoint ℓ p 1 / (ℓ / 2)⌋ - 2) (⌊triPoint ℓ p 1 / (ℓ / 2)⌋ + 2) with hbx
  refine ⟨S.biUnion bx, fun z hz => ?_, ?_⟩
  · obtain ⟨p, hp, hzp⟩ := h z hz
    refine Finset.mem_biUnion.mpr ⟨p, hp, ?_⟩
    obtain ⟨h0, h1⟩ := voronoi_box hℓ hzp
    have key : ∀ (y b κ : ℝ), |y - b| ≤ κ * (ℓ / 2) → b / (ℓ / 2) - κ ≤ y / (ℓ / 2) ∧
        y / (ℓ / 2) ≤ b / (ℓ / 2) + κ := by
      intro y b κ hy
      obtain ⟨h1, h2⟩ := abs_le.mp hy
      have hc : 0 < ℓ / 2 := by positivity
      constructor
      · rw [sub_le_iff_le_add, ← sub_le_iff_le_add', ← sub_div, div_le_iff₀ hc]; linarith
      · rw [← sub_le_iff_le_add', ← sub_div, div_le_iff₀ hc]; linarith
    obtain ⟨a1, a2⟩ := key (z 0) (triPoint ℓ p 0) 1 (by linarith)
    obtain ⟨b1, b2⟩ := key (z 1) (triPoint ℓ p 1) (116 / 100) (by linarith)
    have f1 := Int.floor_le (triPoint ℓ p 0 / (ℓ / 2))
    have f2 := Int.lt_floor_add_one (triPoint ℓ p 0 / (ℓ / 2))
    have g1 := Int.floor_le (triPoint ℓ p 1 / (ℓ / 2))
    have g2 := Int.lt_floor_add_one (triPoint ℓ p 1 / (ℓ / 2))
    simp only [hbx, cellIdx, Finset.mem_product, Finset.mem_Icc]
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
    · rw [Int.le_floor]; push_cast; linarith
    · rw [← Int.lt_add_one_iff, Int.floor_lt]; push_cast; linarith
    · rw [Int.le_floor]; push_cast; linarith
    · rw [← Int.lt_add_one_iff, Int.floor_lt]; push_cast; linarith
  · refine Finset.card_biUnion_le.trans ?_
    have h1 : ∀ p ∈ S, (bx p).card ≤ 16 := by
      intro p _
      simp only [hbx, Finset.card_product, Int.card_Icc]
      have e1 : ∀ m : ℤ, (m + 1 + 1 - (m - 1)).toNat = 3 := fun m => by omega
      have e2 : ∀ m : ℤ, (m + 2 + 1 - (m - 2)).toNat = 5 := fun m => by omega
      rw [e1, e2]; norm_num
    refine (Finset.sum_le_card_nsmul _ _ _ h1).trans (le_of_eq ?_)
    rw [smul_eq_mul, mul_comm]

/-! ### The spacing -/

lemma spc_le {t : ℝ} (ht : 1 ≤ t) : spc t ≤ aLJ :=
  mul_le_of_le_one_right aLJ_pos.le (Real.rpow_le_one_of_one_le_of_nonpos ht (by norm_num))

lemma spc_ge {t : ℝ} (ht : 1 ≤ t) (ht2 : t ≤ 2) : 0.88 ≤ spc t := by
  have h1 := spc_pow_six ht
  have h2 := pow_le_pow_left₀ (by norm_num) le_aLJ_sq 3
  rw [← pow_mul] at h2
  refine le_of_pow_le_pow_left₀ (n := 6) (by norm_num) (spc_pos ht).le ?_
  rw [h1, le_div_iff₀ (by linarith)]
  norm_num at h2 ⊢
  linarith


end LJ.Local
