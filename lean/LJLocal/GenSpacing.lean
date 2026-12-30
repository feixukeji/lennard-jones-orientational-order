import LJLocal.GenBase

/-!
# The optimal spacing

The energy per particle of the lattice `ℓ A₂` is minimal exactly for `ℓ = a`, and its minimum is
`e = -½ a^{-n} Z(n) < 0`; the potential has its minimum `-1` exactly at `r = 1`.
-/

namespace LJ.Gen

open LJ
open OAI.SharpPlanar (hexNat)

/-- `½ ∑_{v ∈ ℓ A₂ \ 0} V(|v|)`. -/
noncomputable def latEnergy (m n ℓ : ℝ) : ℝ :=
  (1 / 2) * ∑' p : {p : ℤ × ℤ // p ≠ 0}, V m n ‖triPoint ℓ p.1‖

/-- The facts on `V`, `a` and `e` stated with their definition. -/
def SpacingFacts : Prop :=
  ∀ m n : ℝ, 2 < n → n < m →
    (V m n 1 = -1 ∧ ∀ r : ℝ, 0 < r → r ≠ 1 → -1 < V m n r) ∧
    latEnergy m n (spacing m n) = e m n ∧
    (∀ ℓ : ℝ, 0 < ℓ → ℓ ≠ spacing m n → e m n < latEnergy m n ℓ) ∧
    e m n = -(1 / 2) * spacing m n ^ (-n) * Z n ∧ e m n < 0

lemma V_gt {m n r : ℝ} (hn : 0 < n) (hm : n < m) (hr : 0 < r) (h1 : r ≠ 1) : -1 < V m n r := by
  have hy : 0 < r ^ (-n) := Real.rpow_pos_of_pos hr _
  have hy1 : r ^ (-n) - 1 ≠ 0 := by
    intro h
    rcases lt_or_gt_of_ne h1 with h2 | h2
    · have := Real.one_lt_rpow_of_pos_of_lt_one_of_neg hr h2 (by linarith : -n < 0)
      linarith
    · have := Real.rpow_lt_one_of_one_lt_of_neg h2 (by linarith : -n < 0)
      linarith
  have h2 := one_add_mul_self_lt_rpow_one_add (s := r ^ (-n) - 1) (p := m / n) (by linarith) hy1
    (by rw [lt_div_iff₀ hn]; linarith)
  rw [add_sub_cancel, ← Real.rpow_mul hr.le, show -n * (m / n) = -m by field_simp] at h2
  have h3 := mul_lt_mul_of_pos_left h2 hn
  have h4 : n * (1 + m / n * (r ^ (-n) - 1)) = n + m * (r ^ (-n) - 1) := by field_simp
  rw [h4] at h3
  unfold V
  rw [lt_div_iff₀ (by linarith)]
  linarith

lemma triPoint_one_norm (ℓ : ℝ) (hℓ : 0 < ℓ) (p : ℤ × ℤ) :
    ‖triPoint ℓ p‖ = ℓ * ‖triPoint 1 p‖ := by
  have h1 := norm_triPoint_sq ℓ p
  have h2 := norm_triPoint_sq 1 p
  rw [one_pow, one_mul] at h2
  rw [← h2, ← mul_pow] at h1
  exact (pow_left_inj₀ (norm_nonneg _) (by positivity) two_ne_zero).mp h1

lemma triPoint_one_pos (p : NZ) : 0 < ‖triPoint 1 p.1‖ := by
  have h1 := norm_triPoint_sq 1 p.1
  have h2 := hexNat_pos p
  rw [one_pow, one_mul] at h1
  refine lt_of_le_of_ne (norm_nonneg _) fun h => ?_
  rw [← h] at h1
  norm_num at h1
  linarith

lemma summable_Z {s : ℝ} (hs : 2 < s) :
    Summable fun p : {p : ℤ × ℤ // p ≠ 0} => ‖triPoint 1 p.1‖ ^ (-s) := by
  refine (summable_Zs (σ := s / 2) (by linarith)).congr fun p => ?_
  have h := norm_triPoint_sq 1 p.1
  rw [one_pow, one_mul] at h
  rw [← h, ← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg _)]
  congr 1; push_cast; ring

lemma latEnergy_eq {m n ℓ : ℝ} (hn : 2 < n) (hm : n < m) (hℓ : 0 < ℓ) :
    latEnergy m n ℓ = 1 / 2 * (spacing m n ^ (-n) * Z n) * V m n (ℓ / spacing m n) := by
  have ha := spacing_pos hn hm
  have hd : m - n ≠ 0 := by linarith
  have h1 : ∑' p : {p : ℤ × ℤ // p ≠ 0}, V m n ‖triPoint ℓ p.1‖ =
      (n * ℓ ^ (-m) * Z m - m * ℓ ^ (-n) * Z n) / (m - n) := by
    unfold Z
    rw [← tsum_mul_left, ← tsum_mul_left,
      ← ((summable_Z (hn.trans hm)).mul_left _).tsum_sub ((summable_Z hn).mul_left _),
      ← tsum_div_const]
    refine tsum_congr fun p => ?_
    have hp := triPoint_one_pos p
    unfold V
    rw [triPoint_one_norm ℓ hℓ, Real.mul_rpow hℓ.le hp.le, Real.mul_rpow hℓ.le hp.le]
    ring
  have h2 : spacing m n ^ (-m) * Z m = spacing m n ^ (-n) * Z n := by
    have h3 := spacing_rpow hn hm
    have h4 := (Zn_pos hn).ne'
    have h5 : spacing m n ^ (-n) = spacing m n ^ (-m) * spacing m n ^ (m - n) := by
      rw [← Real.rpow_add ha]; congr 1; ring
    rw [h5, h3]; field_simp
  have h3 : ∀ k : ℝ, ℓ ^ (-k) = (ℓ / spacing m n) ^ (-k) * spacing m n ^ (-k) := fun k => by
    rw [← Real.mul_rpow (by positivity) ha.le, div_mul_cancel₀ _ ha.ne']
  unfold latEnergy
  rw [h1, h3 m, h3 n]
  unfold V
  have h4 : n * ((ℓ / spacing m n) ^ (-m) * spacing m n ^ (-m)) * Z m =
      n * (ℓ / spacing m n) ^ (-m) * (spacing m n ^ (-n) * Z n) := by rw [← h2]; ring
  rw [h4]; ring

theorem spacingFacts : SpacingFacts := by
  intro m n hn hm
  have ha := spacing_pos hn hm
  have hc : 0 < spacing m n ^ (-n) * Z n :=
    mul_pos (Real.rpow_pos_of_pos ha _) (Zn_pos hn)
  have hV1 : V m n 1 = -1 := by
    unfold V
    rw [Real.one_rpow, Real.one_rpow, mul_one, mul_one, div_eq_iff (by linarith)]; ring
  have he : e m n = -(1 / 2) * spacing m n ^ (-n) * Z n := by
    have h1 : e m n = latEnergy m n (spacing m n) := rfl
    rw [h1, latEnergy_eq hn hm ha, div_self ha.ne', hV1]; ring
  refine ⟨⟨hV1, fun r hr h1 => V_gt (by linarith) hm hr h1⟩, rfl, fun ℓ hℓ hne => ?_, he, ?_⟩
  · have h1 := V_gt (r := ℓ / spacing m n) (by linarith) hm (by positivity)
      (fun h => hne ((div_eq_one_iff_eq ha.ne').mp h))
    rw [he, latEnergy_eq hn hm hℓ]
    nlinarith
  · rw [he]; linarith

end LJ.Gen
