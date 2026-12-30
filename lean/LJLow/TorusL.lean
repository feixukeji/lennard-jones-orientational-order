import LJLow.TorusE

/-!
# The lower bound for periodic boundary conditions
-/

open MeasureTheory Set Filter Topology Matrix
open scoped ENNReal

namespace LJ.Low

open LJ LowStatement

lemma bf_zero_mat (ζ η : Plane) : bf 0 ζ η = 0 := by simp [bf]

section
variable {m n ℓ : ℝ} (hn : 2 < n) (hm : n < m) (hℓ : 0 < ℓ)
include hn hm hℓ

/-- The second difference of the energy on the torus. -/
theorem torus_second : ∃ C : ℝ, 0 ≤ C ∧ ∀ (Γ : AddSubgroup Site) (S : Finset Site), Reps Γ S → ∀ (u : S → Plane) (ω : ℝ),
    (∀ i, ‖u i‖ ≤ ω) → ω ≤ ℓ / 16 →
    torusEnergy m n ℓ Γ (sites ℓ S + u) + torusEnergy m n ℓ Γ (sites ℓ S - u) - 2 * torusEnergy m n ℓ Γ (sites ℓ S) ≤
      qS m n ℓ S u + C * S.card * ω ^ 3 + C * ω ^ 2 * bdS n ℓ S := by
  classical
  obtain ⟨C₁, hC₁, h1⟩ := V_second hn hm hℓ
  obtain ⟨C₂, hC₂, h2⟩ := HV_bound hn hm hℓ
  set A := ∑' z, dcy n (triPoint ℓ z) with hA
  have hAs : Summable fun z => dcy n (triPoint ℓ z) := summable_dcy_zero hℓ hn
  have hA0 : 0 ≤ A := tsum_nonneg fun z => (dcy_pos _ _).le
  refine ⟨8 * C₁ * A + 16 * C₂, by positivity, fun Γ S hS u ω hu hω => ?_⟩
  -- the differences of the displacements
  set w : S → Site → Plane := fun i q => u i - u (rp hS q) with hw
  have hwn : ∀ i q, ‖w i q‖ ≤ 2 * ω := fun i q => (norm_sub_le _ _).trans (by linarith [hu i, hu (rp hS q)])
  have e1 : ∀ i q, (sites ℓ S + u) i - ((sites ℓ S + u) (rp hS q) + triPoint ℓ (q - (rp hS q).1)) = triPoint ℓ (i.1 - q) + w i q :=
    fun i q => by simp only [Pi.add_apply, sites, triPoint_sub', hw]; abel
  have e2 : ∀ i q, (sites ℓ S - u) i - ((sites ℓ S - u) (rp hS q) + triPoint ℓ (q - (rp hS q).1)) = triPoint ℓ (i.1 - q) - w i q :=
    fun i q => by simp only [Pi.sub_apply, sites, triPoint_sub', hw]; abel
  have e3 : ∀ i q, sites ℓ S i - (sites ℓ S (rp hS q) + triPoint ℓ (q - (rp hS q).1)) = triPoint ℓ (i.1 - q) :=
    fun i q => by simp only [sites, triPoint_sub']; abel
  have s1 := summable_row hn hm hℓ hS (sites ℓ S + u)
  have s2 := summable_row hn hm hℓ hS (sites ℓ S - u)
  have s3 := summable_row hn hm hℓ hS (sites ℓ S)
  rw [torus_eq hn hm hℓ hS, torus_eq hn hm hℓ hS, torus_eq hn hm hℓ hS]
  simp only [e1, e2, e3] at s1 s2 s3 ⊢
  -- the terms with the Hessian
  have sH : ∀ i, Summable fun q => bf (HV m n (triPoint ℓ (i.1 - q))) (w i q) (w i q) := fun i => by
    have h3 : Summable fun q : Site => 4 * (C₂ * dcy n (triPoint ℓ (i.1 - q))) * (2 * ω) ^ 2 := by
      refine Summable.mul_right _ (Summable.mul_left _ (Summable.mul_left _ ?_))
      exact ((Equiv.subLeft i.1).summable_iff (f := fun z => dcy n (triPoint ℓ z))).mpr hAs
    refine Summable.of_norm_bounded h3 fun q => ?_
    by_cases hq : i.1 - q = 0
    · rw [hq, triPoint_zero', HV_zero hn hm, bf_zero_mat, norm_zero]
      have := (dcy_pos n (0 : Plane)).le; positivity
    · rw [Real.norm_eq_abs]
      refine (bf_le (h2 _ (norm_triPoint_pos hℓ hq)) (w i q)).trans ?_
      have := (dcy_pos n (triPoint ℓ (i.1 - q))).le
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hwn i q) 2) (by positivity)
  have key : ∀ i : S, ∑' q, pot m n (triPoint ℓ (i.1 - q) + w i q) + ∑' q, pot m n (triPoint ℓ (i.1 - q) - w i q) -
      2 * ∑' q, pot m n (triPoint ℓ (i.1 - q)) ≤
        ∑' q, bf (HV m n (triPoint ℓ (i.1 - q))) (w i q) (w i q) + 8 * C₁ * A * ω ^ 3 := fun i => by
    have hsd : Summable fun q : Site => C₁ * dcy n (triPoint ℓ (i.1 - q)) * (8 * ω ^ 3) :=
      ((((Equiv.subLeft i.1).summable_iff (f := fun z => dcy n (triPoint ℓ z))).mpr hAs).mul_left _).mul_right _
    have h3 : ∑' q, C₁ * dcy n (triPoint ℓ (i.1 - q)) * (8 * ω ^ 3) = 8 * C₁ * A * ω ^ 3 := by
      rw [tsum_mul_right, tsum_mul_left, tsum_site_sub (fun z => dcy n (triPoint ℓ z))]; ring
    rw [← h3, ← tsum_mul_left, ← (s1 i).tsum_add (s2 i), ← ((s1 i).add (s2 i)).tsum_sub ((s3 i).mul_left 2),
      ← (sH i).tsum_add hsd]
    refine Summable.tsum_le_tsum (fun q => ?_) (((s1 i).add (s2 i)).sub ((s3 i).mul_left 2)) ((sH i).add hsd)
    have hω0 : 0 ≤ ω := (norm_nonneg _).trans (hu i)
    have hd := (dcy_pos n (triPoint ℓ (i.1 - q))).le
    by_cases hq : i.1 - q = 0
    · have h4 : w i q = 0 := by
        have : rp hS q = i := by rw [← sub_eq_zero.mp hq]; exact rp_mem hS i
        simp only [hw, this, sub_self]
      rw [h4, add_zero, sub_zero, hq, triPoint_zero', HV_zero hn hm, bf_zero_mat, pot, V_zero hn hm]
      rw [hq, triPoint_zero'] at hd
      have : 0 ≤ C₁ * dcy n (0 : Plane) * (8 * ω ^ 3) := by positivity
      linarith
    · have h4 := h1 (triPoint ℓ (i.1 - q)) (w i q) (norm_triPoint_pos hℓ hq) ((hwn i q).trans (by linarith))
      unfold pot
      have h5 : ‖w i q‖ ^ 3 ≤ 8 * ω ^ 3 := by
        calc ‖w i q‖ ^ 3 ≤ (2 * ω) ^ 3 := pow_le_pow_left₀ (norm_nonneg _) (hwn i q) 3
          _ = _ := by ring
      have h6 := mul_le_mul_of_nonneg_left h5 (mul_nonneg hC₁ hd)
      linarith
  have key2 : ∀ i : S, 1 / 2 * ∑' q, bf (HV m n (triPoint ℓ (i.1 - q))) (w i q) (w i q) ≤
      1 / 2 * ∑ j : S, bf (HV m n (triPoint ℓ (i.1 - j.1))) (u i - u j) (u i - u j) +
        ∑' p : {p : Site // p ∉ S}, bf (HV m n (triPoint ℓ (i.1 - p.1))) (u i) (u i) +
          16 * C₂ * ω ^ 2 * ∑' p : {p : Site // p ∉ S}, dcy n (triPoint ℓ i.1 - triPoint ℓ p.1) := fun i => by
    have h3 := tsum_notMem (sH i) S
    have h4 : ∑ s : S, bf (HV m n (triPoint ℓ (i.1 - s.1))) (w i s.1) (w i s.1) =
        ∑ j : S, bf (HV m n (triPoint ℓ (i.1 - j.1))) (u i - u j) (u i - u j) :=
      Finset.sum_congr rfl fun j _ => by simp only [hw, rp_mem]
    rw [h4] at h3
    have s4 : Summable fun p : {p : Site // p ∉ S} => bf (HV m n (triPoint ℓ (i.1 - p.1))) (u i) (u i) :=
      (((Equiv.subLeft i.1).summable_iff (f := fun z => bf (HV m n (triPoint ℓ z)) (u i) (u i))).mpr
        (summable_bf hn hm hℓ (u i) (u i))).subtype _
    have s5 : Summable fun p : {p : Site // p ∉ S} => dcy n (triPoint ℓ i.1 - triPoint ℓ p.1) :=
      (summable_dcy hℓ hn _).subtype _
    have h5 : 1 / 2 * ∑' p : {p : Site // p ∉ S}, bf (HV m n (triPoint ℓ (i.1 - p.1))) (w i p.1) (w i p.1) ≤
        ∑' p : {p : Site // p ∉ S}, bf (HV m n (triPoint ℓ (i.1 - p.1))) (u i) (u i) +
          16 * C₂ * ω ^ 2 * ∑' p : {p : Site // p ∉ S}, dcy n (triPoint ℓ i.1 - triPoint ℓ p.1) := by
      rw [← tsum_mul_left, ← tsum_mul_left, ← s4.tsum_add (s5.mul_left _)]
      refine Summable.tsum_le_tsum (fun p => ?_) (((sH i).subtype _).mul_left _) (s4.add (s5.mul_left _))
      have hne : i.1 - p.1 ≠ 0 := sub_ne_zero.mpr fun h => p.2 (h ▸ i.2)
      have h6 := bf_le (h2 (triPoint ℓ (i.1 - p.1)) (norm_triPoint_pos hℓ hne))
      have h7 := (abs_le.mp (h6 (u i))).1
      have h8 := (abs_le.mp (h6 (w i p.1))).2
      rw [triPoint_sub'] at h7 h8 ⊢
      have h9 : 0 ≤ 4 * (C₂ * dcy n (triPoint ℓ i.1 - triPoint ℓ p.1)) := by
        have := (dcy_pos n (triPoint ℓ i.1 - triPoint ℓ p.1)).le
        positivity
      have h10 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hu i) 2) h9
      have h11 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hwn i p.1) 2) h9
      nlinarith
    linarith
  have sum1 := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => key i
  have sum2 := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => key2 i
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
    Fintype.card_coe, nsmul_eq_mul] at sum1 sum2
  have h0 : 0 ≤ C₂ * S.card * ω ^ 3 ∧ 0 ≤ C₁ * A * ω ^ 2 * bdS n ℓ S ∧ 0 ≤ C₁ * A * S.card * ω ^ 3 := by
    have hb := bdS_nonneg n ℓ S
    refine ⟨?_, by positivity, ?_⟩ <;>
    · rcases S.eq_empty_or_nonempty with rfl | ⟨s₀, hs₀⟩
      · simp
      · have hω0 : 0 ≤ ω := (norm_nonneg _).trans (hu ⟨s₀, hs₀⟩)
        positivity
  unfold qS bdS at *
  linarith [h0.1, h0.2.1, h0.2.2]

end

end LJ.Low