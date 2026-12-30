import LJLow.CrGaussian

/-! # Controlling the discarded Fourier term on every finite set -/

open MeasureTheory Set Filter Topology Matrix
open scoped Real ContDiff
namespace LJ.Low
open LJ

private lemma split_amplitude (A : Finset Site) (x : A × Fin 2 → ℝ) (ξ : Plane) (a : A → ℝ) :
    (∑ p, x p * (2 * π * ξ p.2) * a p.1) ^ 2 ≤
      (2 * π) ^ 2 * ‖ξ‖ ^ 2 * (∑ j, (∑ v, x (v,j) * a v) ^ 2) := by
  have he : ∑ p, x p * (2 * π * ξ p.2) * a p.1 =
      2 * π * ∑ j, ξ j * (∑ v, x (v,j) * a v) := by
    rw [Fintype.sum_prod_type,Finset.sum_comm,Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.mul_sum,Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring
  have hs : ‖ξ‖ ^ 2 = ∑ j, ξ j ^ 2 := by rw [norm_two,Fin.sum_univ_two]
  rw [he,mul_pow,hs,mul_assoc]
  exact mul_le_mul_of_nonneg_left (Finset.sum_mul_sq_le_sq_mul_sq _ _ _) (sq_nonneg _)

lemma residual_gram {ℓ c : ℝ} (hl : 0 < ℓ) (hc : 0 < c) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ (K : Ker) (a : ℝ), 0 ≤ a → (∀ ξ, 0 ≤ K.k ξ) →
      (∀ ξ, K.k ξ * ‖ξ‖ ^ 2 ≤ a * (Ker.gauss hc).k ξ) →
      ∀ (A : Finset Site) (x : A × Fin 2 → ℝ),
      x ⬝ᵥ tm (hK K ℓ) A *ᵥ x ≤ a * D * (x ⬝ᵥ x) := by
  obtain ⟨C,hC,hu⟩ := Ker.gaussian_gram hl hc
  refine ⟨(2 * π) ^ 2 * C, by positivity, fun K a ha hk h A x => ?_⟩
  let z := fun v : A => triPoint ℓ v.1
  let b := fun j v => x (v,j)
  let P := Ker.gauss hc
  let g := fun j ξ => P.k ξ * Ker.sf (b j) z ξ
  have hg : ∀ j, Integrable (g j) := fun j => P.integrable_sf _ _
  have hi : Integrable (fun ξ => (a * (2 * π) ^ 2) * ∑ j, g j ξ) :=
    (integrable_finsetSum _ (fun j _ => hg j)).const_mul _
  rw [hK_integral]
  refine (integral_mono_of_nonneg (.of_forall fun ξ => mul_nonneg (hk ξ) (by positivity)) hi ?_).trans ?_
  · refine .of_forall fun ξ => ?_
    let r := fun v : A => 2 * π * inner ℝ (z v) ξ
    have h1 := split_amplitude A x ξ (fun v => Real.cos (r v))
    have h2 := split_amplitude A x ξ (fun v => Real.sin (r v))
    have he : ∑ j, g j ξ = P.k ξ * ∑ j, Ker.sf (b j) z ξ := (Finset.mul_sum _ _ _).symm
    dsimp only
    rw [he]
    refine (mul_le_mul_of_nonneg_left (add_le_add h1 h2) (hk ξ)).trans ?_
    rw [← mul_add, ← Finset.sum_add_distrib]
    have hs := Finset.sum_nonneg (s := Finset.univ) (fun j _ => Ker.sf_nonneg (b j) z ξ)
    have h3 := mul_le_mul_of_nonneg_right (h ξ) (mul_nonneg (sq_nonneg (2 * π)) hs)
    change K.k ξ * ((2 * π)^2 * ‖ξ‖ ^ 2 * ∑ j, Ker.sf (b j) z ξ) ≤ _
    change K.k ξ * ‖ξ‖ ^ 2 * _ ≤ a * P.k ξ * _ at h3
    linarith only [h3]
  · rw [integral_const_mul,integral_finsetSum _ fun j _ => hg j]
    have hh := Finset.sum_le_sum (s := Finset.univ) fun j _ => hu A (b j)
    have e : ∑ j, (C * ∑ v, (b j v) ^ 2) = C * (x ⬝ᵥ x) := by
      rw [← Finset.mul_sum, dotProduct, Fintype.sum_prod_type, Finset.sum_comm]
      simp only [b, pow_two]
    rw [e] at hh
    exact (mul_le_mul_of_nonneg_left hh (by positivity : 0 ≤ a * (2 * π)^2)).trans_eq (by ring)

theorem small_fourier_remainder {ℓ : ℝ} (hl : 0 < ℓ) (K : Ker) (hk : ∀ ξ, 0 ≤ K.k ξ)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ (G : Ker) (h : ∀ ξ, G.k ξ ^ 2 ≤ K.k ξ), (∀ ξ, 0 ≤ G.k ξ) ∧ G.k 0 = 0 ∧
      ContDiff ℝ ∞ G.k ∧ HasCompactSupport G.k ∧ G.Rapid ∧ G.sqr.Rapid ∧
      ∀ (A : Finset Site) (x : A × Fin 2 → ℝ), x ⬝ᵥ tm (hK (K.dif G h) ℓ) A *ᵥ x ≤ δ * (x ⬝ᵥ x) := by
  obtain ⟨C,c,hc,hC,he⟩ := K.root_envelope
  obtain ⟨D,hD,hu⟩ := residual_gram hl hc
  let ε := δ / (C * D + 1)
  have hε : 0 < ε := by unfold ε; positivity
  obtain ⟨G, hg, h, hz, hs, hcs, _, hb⟩ := exists_sqrt_weighted K hk hε
  refine ⟨G,h,hg,hz,hs,hcs,G.rapid hs hcs,G.sqr.rapid (hs.pow 2)
    (hcs.comp_left (g := fun a : ℝ => a ^ 2) (by simp)),fun A x => ?_⟩
  have h0 : ∀ ξ, 0 ≤ (K.dif G h).k ξ := fun ξ => sub_nonneg.mpr (h ξ)
  have h1 : ∀ ξ, (K.dif G h).k ξ * ‖ξ‖ ^ 2 ≤ ε * C * (Ker.gauss hc).k ξ := by
    intro ξ
    rw [mul_assoc ε]
    exact (hb ξ).trans (mul_le_mul_of_nonneg_left (he ξ) hε.le)
  have h2 : ε * C * D ≤ δ := by
    have heq : ε * (C * D + 1) = δ := div_mul_cancel₀ _ (by positivity)
    linarith
  have hx : 0 ≤ x ⬝ᵥ x := Finset.sum_nonneg fun _ _ => mul_self_nonneg _
  exact (hu _ _ (by positivity) h0 h1 A x).trans (mul_le_mul_of_nonneg_right h2 hx)

end LJ.Low
