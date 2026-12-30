import LJLow.CrSym

/-!
# Lemma 11.2(a). Uniqueness of the pattern up to six rotations

The six scalar products with an exact hexagon determine the norm.
This avoids angles and yields enough slack for an approximate pattern.
-/

open Set

namespace LJ.Low
open LJ LowStatement
open LJ.Local (eu lat lat_eu rot6 rp)

variable {R : ℕ} {ℓ τ : ℝ} {Y : Set Plane} {x : Plane} {Φ Ψ : Site → Plane}

private lemma hex_cover (hℓ : 0 < ℓ) (u v : Plane)
    (hu : |‖u‖ ^ 2 - ℓ ^ 2| ≤ 1 / 1000 * ℓ ^ 2)
    (hv : |‖v‖ ^ 2 - ℓ ^ 2| ≤ 1 / 1000 * ℓ ^ 2) :
    ∃ k : Fin 6, ‖v - lat u (eu k)‖ ≤ 79 / 100 * ℓ := by
  by_contra! hc
  rw [abs_le] at hu hv
  have hs : 0 < ℓ ^ 2 := by positivity
  have h : ∀ k : Fin 6, inner ℝ v (rp k u) ≤ 7 / 10 * ℓ ^ 2 := by
    intro k
    have ht := (hc k).le
    rw [lat_eu] at ht
    have he := pow_le_pow_left₀ (by positivity) ht 2
    rw [norm_sub_sq_real, LJ.Local.norm_rp] at he
    linarith
  have hsq : ∀ k : ℕ, k < 3 → inner ℝ v (rp k u) ^ 2 ≤ (7 / 10 * ℓ ^ 2) ^ 2 := by
    intro k hk
    have h1 : inner ℝ v (rp k u) ≤ 7 / 10 * ℓ ^ 2 := h ⟨k, by omega⟩
    have h2 : inner ℝ v (rp (k + 3) u) ≤ 7 / 10 * ℓ ^ 2 := h ⟨k + 3, by omega⟩
    rw [LJ.Local.rp_add_three, inner_neg_right] at h2
    exact sq_le_sq.mpr (by rw [abs_of_nonneg (by positivity : 0 ≤ 7 / 10 * ℓ ^ 2)]; exact abs_le.mpr ⟨by linarith, h1⟩)
  have h0 := hsq 0 (by decide)
  have h1 := hsq 1 (by decide)
  have h2 := hsq 2 (by decide)
  simp only [rp, LJ.Local.rot6_rot6, inner_sub_right] at h0 h1 h2
  have hid : inner ℝ v u ^ 2 - inner ℝ v u * inner ℝ v (rot6 u) +
      inner ℝ v (rot6 u) ^ 2 = 3 / 4 * (‖v‖ ^ 2 * ‖u‖ ^ 2) := by
    have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    simp only [LJ.Local.inner_coord, LJ.Local.rot6_apply0, LJ.Local.rot6_apply1, LJ.Local.norm_sq_coord]
    linear_combination (1 / 4 * (v 0 * u 1 - v 1 * u 0) ^ 2) * h3
  have hl := mul_le_mul (show 999 / 1000 * ℓ ^ 2 ≤ ‖v‖ ^ 2 by linarith)
    (show 999 / 1000 * ℓ ^ 2 ≤ ‖u‖ ^ 2 by linarith) (by positivity) (by positivity)
  linarith [show 0 < ℓ ^ 4 by positivity]

lemma pattern_edges (hℓ : 0 < ℓ) (h : IsPattern ℓ τ R Y x Φ) (v : Site) (hv : v ∈ patSet R)
    (k : Fin 6) (hk : v + eu k ∈ patSet R) :
    |‖Φ (v + eu k) - Φ v‖ ^ 2 - ℓ ^ 2| ≤ 2 * τ * ℓ ^ 2 := by
  have he := mul_le_mul_of_nonneg_right (h.near v hv k hk).le (sq_nonneg ℓ)
  rwa [← abs_of_pos (show 0 < ℓ ^ 2 by positivity), ← abs_mul,
    abs_of_pos (show 0 < ℓ ^ 2 by positivity), sub_mul, div_mul_cancel₀ _ (by positivity), one_mul] at he

lemma pattern_iter (h : IsPattern ℓ τ R Y x Φ) (p : ℕ) :
    IsPattern ℓ τ R Y x (Φ ∘ rot60^[p]) := by
  induction p with
  | zero => exact h
  | succ p ih => exact pattern_rot ih

lemma iter_eu (k : Fin 6) : rot60^[k.val] (eu 0) = eu k := by revert k; decide

private lemma pat_eq_of_close (h : IsPattern ℓ τ R Y x Φ) {v : Site}
    (hv : v ∈ patSet R) {z : Plane} (hz : z ∈ Y) (he : ‖z - Φ v‖ ≤ 8 / 10 * ℓ) :
    z = Φ v := by
  exact by_contra fun hne => (h.sep v hv z hz hne).not_ge he

/-- The tolerance is independent of the spacing, configuration, centre and kernel. -/
theorem pattern_unique (hR : 1 ≤ R) :
    ∃ τ₀ : ℝ, 0 < τ₀ ∧ ∀ ℓ τ : ℝ, 0 < ℓ → 0 < τ → τ ≤ τ₀ →
      ∀ Y x Φ Ψ, IsPattern ℓ τ R Y x Φ → IsPattern ℓ τ R Y x Ψ →
      ∃ k : Fin 6, ∀ v ∈ patSet R, Ψ v = Φ (rot60^[k.val] v) := by
  obtain ⟨C, hC, hm⟩ := exists_patC hR
  refine ⟨1 / (2000 * (C + 1)), by positivity, ?_⟩
  intro ℓ τ hℓ hτ ht Y x Φ Ψ hΦ hΨ
  rw [le_div_iff₀ (by positivity)] at ht
  have hu : 2 * τ ≤ 1 / 1000 := by nlinarith
  have hc : C * (2 * τ) * ℓ ≤ 1 / 100 * ℓ := mul_le_mul_of_nonneg_right (by linarith) hℓ.le
  have approx : ∀ f, IsPattern ℓ τ R Y x f → ∀ v ∈ patSet R,
      ‖f v - x - lat (f (eu 0) - x) v‖ ≤ 1 / 100 * ℓ := by
    intro f hf v hv
    have := hm ℓ (2 * τ) f hℓ (by positivity) (by linarith) (pattern_edges hℓ hf) hf.orient v hv
    rw [hf.zero] at this
    exact this.trans hc
  have edge : ∀ f, IsPattern ℓ τ R Y x f → |‖f (eu 0) - x‖ ^ 2 - ℓ ^ 2| ≤ 1 / 1000 * ℓ ^ 2 := by
    intro f hf
    have he := pattern_edges hℓ hf 0 (zero_mem_patSet R) 0 (by simpa using eu_mem_patSet hR 0)
    rw [zero_add, hf.zero] at he
    exact he.trans (mul_le_mul_of_nonneg_right hu (sq_nonneg _))
  obtain ⟨k, hk⟩ := hex_cover hℓ _ _ (edge Φ hΦ) (edge Ψ hΨ)
  have h1 : Ψ (eu 0) = Φ (eu k) := by
    refine pat_eq_of_close hΦ (eu_mem_patSet hR k) (hΨ.mem _ (eu_mem_patSet hR 0)) ?_
    have h2 := norm_sub_le (Ψ (eu 0) - x - lat (Φ (eu 0) - x) (eu k))
      (Φ (eu k) - x - lat (Φ (eu 0) - x) (eu k))
    rw [sub_sub_sub_cancel_right, sub_sub_sub_cancel_right] at h2
    linarith [approx Φ hΦ _ (eu_mem_patSet hR k)]
  let f := Φ ∘ rot60^[k.val]
  have hf : IsPattern ℓ τ R Y x f := pattern_iter hΦ k.val
  have he : f (eu 0) = Ψ (eu 0) := by simp [f, iter_eu, h1]
  refine ⟨k, fun v hv => pat_eq_of_close hf hv (hΨ.mem _ hv) ?_⟩
  have h2 := approx f hf v hv
  rw [he] at h2
  have h3 := norm_sub_le (Ψ v - x - lat (Ψ (eu 0) - x) v) (f v - x - lat (Ψ (eu 0) - x) v)
  rw [sub_sub_sub_cancel_right, sub_sub_sub_cancel_right] at h3
  linarith [approx Ψ hΨ v hv]

theorem patternChoice (hR : 1 ≤ R) :
    ∃ τ₀ : ℝ, 0 < τ₀ ∧ ∀ ℓ τ : ℝ, 0 < ℓ → 0 < τ → τ ≤ τ₀ →
      ∀ B : Finset Site, (∀ v ∈ B, rot60 v ∈ B) → ∀ θ₀ θ₁ Y x Φ, IsPattern ℓ τ R Y x Φ →
        patField θ₀ θ₁ B ℓ τ R Y x = patVal θ₀ θ₁ B ℓ τ R Y Φ := by
  obtain ⟨τ₀, ht, hu⟩ := pattern_unique hR
  refine ⟨τ₀, ht, ?_⟩
  intro ℓ τ hℓ hτ ht' B hB θ₀ θ₁ Y x Φ hΦ
  have hex : ∃ f, IsPattern ℓ τ R Y x f := ⟨Φ, hΦ⟩
  obtain ⟨k, hk⟩ := hu ℓ τ hℓ hτ ht' Y x Φ hex.choose hΦ hex.choose_spec
  unfold patField
  rw [dite_eq_left hex, patVal_congr (Ψ := Φ ∘ rot60^[k.val]) hk]
  suffices ∀ p : ℕ, patVal θ₀ θ₁ B ℓ τ R Y (Φ ∘ rot60^[p]) = patVal θ₀ θ₁ B ℓ τ R Y Φ from this _
  intro p
  induction p with
  | zero => rfl
  | succ p ih => exact (patVal_rot hB θ₀ θ₁ ℓ τ R Y (Φ ∘ rot60^[p])).trans ih

end LJ.Low
