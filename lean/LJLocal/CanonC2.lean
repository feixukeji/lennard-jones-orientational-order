import LJLocal.VolNum

/-!
# Second differences of the pair potential, and the constant `C₂(ℓ)`

`M₂(d) = sup_{|r-d| ≤ 2·10⁻⁶} max (|V''(r)|, |V'(r)|/r)`, `C₂(ℓ) = ¼ ∑_{v ∈ ℓA₂∖0} M₂(|v|)`;
The bounds are in `CanonC2Num.lean`.
-/

open scoped Real

namespace LJ.Local

open LJ
open OAI.SharpPlanar (hexNat firstShell firstShell_iff)

/-- `max (|V''|, |V'|/r)`. -/
noncomputable def curv (r : ℝ) : ℝ :=
  max |156 * (r ^ 14)⁻¹ - 84 * (r ^ 8)⁻¹| |12 * (r ^ 8)⁻¹ - 12 * (r ^ 14)⁻¹|

lemma hasDerivAt_V {r : ℝ} (hr : r ≠ 0) :
    HasDerivAt V (r * (12 * (r ^ 8)⁻¹ - 12 * (r ^ 14)⁻¹)) r := by
  have h1 := (hasDerivAt_pow 12 r).fun_inv (pow_ne_zero 12 hr)
  have h2 := ((hasDerivAt_pow 6 r).fun_inv (pow_ne_zero 6 hr)).const_mul 2
  refine (h1.sub h2).congr_deriv ?_
  field_simp
  ring

/-- `curv` in terms of the derivatives of `V`. -/
lemma curv_eq {r : ℝ} (hr : 0 < r) : curv r = max |deriv (deriv V) r| (|deriv V r| / r) := by
  have h1 : deriv V r = r * (12 * (r ^ 8)⁻¹ - 12 * (r ^ 14)⁻¹) := (hasDerivAt_V hr.ne').deriv
  have h2 : deriv (deriv V) r = 156 * (r ^ 14)⁻¹ - 84 * (r ^ 8)⁻¹ := by
    have h3 : deriv V =ᶠ[nhds r] fun r => r * (12 * (r ^ 8)⁻¹ - 12 * (r ^ 14)⁻¹) := by
      filter_upwards [eventually_ne_nhds hr.ne'] with s hs
      exact (hasDerivAt_V hs).deriv
    rw [h3.deriv_eq]
    have h4 := ((hasDerivAt_pow 8 r).fun_inv (pow_ne_zero 8 hr.ne')).const_mul 12
    have h5 := ((hasDerivAt_pow 14 r).fun_inv (pow_ne_zero 14 hr.ne')).const_mul 12
    refine (((hasDerivAt_id r).mul (h4.sub h5)).congr_deriv ?_).deriv
    have := hr.ne'
    simp only [id, Pi.sub_apply]
    field_simp
    ring
  rw [h1, h2, abs_mul, abs_of_pos hr, mul_div_assoc, mul_comm r, div_mul_cancel₀ _ hr.ne', curv]

/-- `M₂(d)`. -/
noncomputable def M2 (d : ℝ) : ℝ := sSup (curv '' Set.Icc (d - 2e-6) (d + 2e-6))

/-- `C₂(ℓ)`. -/
noncomputable def C2 (ℓ : ℝ) : ℝ := (∑' p : NZ, M2 ‖triPoint ℓ p.1‖) / 4

lemma curv_nonneg (r : ℝ) : 0 ≤ curv r := le_max_of_le_left (abs_nonneg _)

lemma M2_nonneg (d : ℝ) : 0 ≤ M2 d := by
  refine Real.sSup_nonneg ?_
  rintro _ ⟨r, _, rfl⟩
  exact curv_nonneg r

lemma C2_nonneg (ℓ : ℝ) : 0 ≤ C2 ℓ :=
  div_nonneg (tsum_nonneg fun _ => M2_nonneg _) (by norm_num)

lemma curv_le {q r : ℝ} (hq : 0 < q) (hr : q ≤ r) :
    curv r ≤ 156 * (q ^ 14)⁻¹ + 84 * (q ^ 8)⁻¹ := by
  have h1 : (r ^ 14)⁻¹ ≤ (q ^ 14)⁻¹ := inv_anti₀ (by positivity) (pow_le_pow_left₀ hq.le hr 14)
  have h2 : (r ^ 8)⁻¹ ≤ (q ^ 8)⁻¹ := inv_anti₀ (by positivity) (pow_le_pow_left₀ hq.le hr 8)
  have h3 : 0 < (r ^ 14)⁻¹ := inv_pos.mpr (pow_pos (hq.trans_le hr) _)
  have h4 : 0 < (r ^ 8)⁻¹ := inv_pos.mpr (pow_pos (hq.trans_le hr) _)
  unfold curv
  refine max_le (abs_le.mpr ⟨?_, ?_⟩) (abs_le.mpr ⟨?_, ?_⟩) <;> linarith

lemma M2_le {d M : ℝ} (h : ∀ r, d - 2e-6 ≤ r → r ≤ d + 2e-6 → curv r ≤ M) : M2 d ≤ M := by
  refine csSup_le ((Set.nonempty_Icc.mpr (by norm_num; linarith)).image _) ?_
  rintro _ ⟨r, hr, rfl⟩
  exact h r hr.1 hr.2

lemma curv_le_M2 {d r : ℝ} (hd : 2e-6 < d) (h1 : d - 2e-6 ≤ r) (h2 : r ≤ d + 2e-6) :
    curv r ≤ M2 d := by
  refine le_csSup ⟨156 * ((d - 2e-6) ^ 14)⁻¹ + 84 * ((d - 2e-6) ^ 8)⁻¹, ?_⟩ ⟨r, ⟨h1, h2⟩, rfl⟩
  rintro _ ⟨s, hs, rfl⟩
  exact curv_le (sub_pos.mpr hd) hs.1

/-- Taylor's formula for a pair at distance `|d|`. -/
theorem pair_second {d h : Plane} (hd : 4e-6 < ‖d‖) (hh : ‖h‖ ≤ 2e-6) :
    V ‖d + h‖ + V ‖d - h‖ - 2 * V ‖d‖ ≤ M2 ‖d‖ * ‖h‖ ^ 2 := by
  set M := M2 ‖d‖ with hM
  set H := ‖h‖ ^ 2 with hH
  have hH0 : 0 ≤ H := by positivity
  set q : ℝ → ℝ := fun s => ‖d‖ ^ 2 + 2 * inner ℝ d h * s + H * s ^ 2 with hq
  have hqn : ∀ s, q s = ‖d + s • h‖ ^ 2 := by
    intro s
    rw [norm_add_sq_real, real_inner_smul_right, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
    simp only [hq, hH]; ring
  have hVq : ∀ z : Plane, V ‖z‖ = ((‖z‖ ^ 2) ^ 6)⁻¹ - 2 * ((‖z‖ ^ 2) ^ 3)⁻¹ := by
    intro z; unfold V; rw [← pow_mul, ← pow_mul]
  have hnorm : ∀ s ∈ Set.Icc (-1 : ℝ) 1, |‖d + s • h‖ - ‖d‖| ≤ 2e-6 := by
    intro s hs
    refine (abs_norm_sub_norm_le _ _).trans ?_
    rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs]
    calc |s| * ‖h‖ ≤ 1 * ‖h‖ := mul_le_mul_of_nonneg_right (abs_le.mpr hs) (norm_nonneg _)
      _ ≤ _ := by rw [one_mul]; exact hh
  have hpos : ∀ s ∈ Set.Icc (-1 : ℝ) 1, 0 < ‖d + s • h‖ := by
    intro s hs
    have := (abs_le.mp (hnorm s hs)).1
    norm_num at this hd ⊢
    exact norm_pos_iff.mp (by linarith)
  have hq0 : ∀ s ∈ Set.Icc (-1 : ℝ) 1, 0 < q s := by
    intro s hs; rw [hqn]; exact pow_pos (hpos s hs) 2
  set g : ℝ → ℝ := fun s => (q s ^ 6)⁻¹ - 2 * (q s ^ 3)⁻¹ - M * H * s ^ 2 / 2 with hg
  set q' : ℝ → ℝ := fun s => 2 * inner ℝ d h + H * (2 * s) with hq'
  have dq : ∀ s, HasDerivAt q (q' s) s := by
    intro s
    have h1 := ((hasDerivAt_id s).const_mul (2 * inner ℝ d h)).const_add (‖d‖ ^ 2)
    have h2 := (hasDerivAt_pow 2 s).const_mul H
    refine (h1.add h2).congr_deriv ?_
    simp only [hq']; norm_num
  have dq' : ∀ s, HasDerivAt q' (2 * H) s := by
    intro s
    have h1 := (((hasDerivAt_id s).const_mul 2).const_mul H).const_add (2 * inner ℝ d h)
    refine h1.congr_deriv ?_
    ring
  set g' : ℝ → ℝ := fun s =>
    (6 * (q s ^ 4)⁻¹ - 6 * (q s ^ 7)⁻¹) * q' s - M * H * s with hg'
  set g'' : ℝ → ℝ := fun s =>
    (42 * (q s ^ 8)⁻¹ - 24 * (q s ^ 5)⁻¹) * q' s * q' s +
      (6 * (q s ^ 4)⁻¹ - 6 * (q s ^ 7)⁻¹) * (2 * H) - M * H with hg''
  have dg : ∀ s ∈ Set.Icc (-1 : ℝ) 1, HasDerivAt g (g' s) s := by
    intro s hs
    have h0 := (hq0 s hs).ne'
    have h1 := ((dq s).fun_pow 6).fun_inv (pow_ne_zero 6 h0)
    have h2 := (((dq s).fun_pow 3).fun_inv (pow_ne_zero 3 h0)).const_mul 2
    have h3 := ((hasDerivAt_pow 2 s).const_mul (M * H)).div_const 2
    refine ((h1.sub h2).sub h3).congr_deriv ?_
    simp only [hg']
    field_simp
    ring
  have dg' : ∀ s ∈ Set.Icc (-1 : ℝ) 1, HasDerivAt g' (g'' s) s := by
    intro s hs
    have h0 := (hq0 s hs).ne'
    have h1 := (((dq s).fun_pow 4).fun_inv (pow_ne_zero 4 h0)).const_mul 6
    have h2 := (((dq s).fun_pow 7).fun_inv (pow_ne_zero 7 h0)).const_mul 6
    have h3 := (hasDerivAt_id s).const_mul (M * H)
    refine (((h1.sub h2).mul (dq' s)).sub h3).congr_deriv ?_
    simp only [hg'', Pi.sub_apply]
    field_simp
    ring
  have hneg : ∀ s ∈ Set.Icc (-1 : ℝ) 1, g'' s ≤ 0 := by
    intro s hs
    have h0 := hq0 s hs
    set w := d + s • h with hw
    set r := ‖w‖ with hr
    have hr0 : 0 < r := hpos s hs
    have hqr : q s = r ^ 2 := hqn s
    have hcm : curv r ≤ M := by
      have h1 := abs_le.mp (hnorm s hs)
      refine curv_le_M2 ?_ (by linarith [h1.1]) (by linarith [h1.2])
      norm_num at hd ⊢; linarith
    have hX : q' s = 2 * inner ℝ w h := by
      rw [hw, inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq]
      simp only [hq', hH]; ring
    set X := inner ℝ w h with hXd
    have hXle : X ^ 2 ≤ r ^ 2 * H := by
      have h1 := abs_real_inner_le_norm w h
      have h2 := pow_le_pow_left₀ (abs_nonneg _) h1 2
      rwa [sq_abs, mul_pow] at h2
    set θ := X ^ 2 / r ^ 2 with hθ
    have hθ0 : 0 ≤ θ := by positivity
    have hθ1 : θ ≤ H := by rw [hθ, div_le_iff₀ (by positivity)]; linarith
    set c1 := 156 * (r ^ 14)⁻¹ - 84 * (r ^ 8)⁻¹ with hc1
    set c2 := 12 * (r ^ 8)⁻¹ - 12 * (r ^ 14)⁻¹ with hc2
    have h1 : c1 ≤ M := (le_abs_self _).trans ((le_max_left _ _).trans hcm)
    have h2 : c2 ≤ M := (le_abs_self _).trans ((le_max_right _ _).trans hcm)
    have e : g'' s = θ * c1 + (H - θ) * c2 - M * H := by
      simp only [hg'']
      rw [hX, hqr, hθ, hc1, hc2]
      have := hr0.ne'
      field_simp
      ring
    rw [e]
    have h3 := mul_le_mul_of_nonneg_left h1 hθ0
    have h4 := mul_le_mul_of_nonneg_left h2 (sub_nonneg.mpr hθ1)
    linarith
  have hsub : interior (Set.Icc (-1 : ℝ) 1) ⊆ Set.Icc (-1) 1 := interior_subset
  have hconc : ConcaveOn ℝ (Set.Icc (-1 : ℝ) 1) g :=
    concaveOn_of_hasDerivWithinAt2_nonpos (convex_Icc _ _)
      (fun s hs => (dg s hs).continuousAt.continuousWithinAt)
      (fun s hs => (dg s (hsub hs)).hasDerivWithinAt)
      (fun s hs => (dg' s (hsub hs)).hasDerivWithinAt) (fun s hs => hneg s (hsub hs))
  have h1 := hconc.2 (Set.left_mem_Icc.mpr (by norm_num)) (Set.right_mem_Icc.mpr (by norm_num))
    (show (0 : ℝ) ≤ 1 / 2 by norm_num) (show (0 : ℝ) ≤ 1 / 2 by norm_num) (by norm_num)
  have e0 : (1 / 2 : ℝ) • (-1 : ℝ) + (1 / 2 : ℝ) • (1 : ℝ) = 0 := by norm_num
  rw [e0] at h1
  have g0 : g 0 = V ‖d‖ := by
    simp only [hg]; rw [hqn, zero_smul, add_zero, hVq]; ring
  have g1 : g 1 = V ‖d + h‖ - M * H / 2 := by
    simp only [hg]; rw [hqn, one_smul, hVq]; ring
  have g2 : g (-1) = V ‖d - h‖ - M * H / 2 := by
    simp only [hg]; rw [hqn, neg_one_smul, ← sub_eq_add_neg, hVq]; ring
  rw [g0, g1, g2, smul_eq_mul, smul_eq_mul] at h1
  linarith

end LJ.Local
