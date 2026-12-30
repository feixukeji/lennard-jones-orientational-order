import LJLocal.Main
import LJ.Unconditional

/-!
# The unconditional theorems on local order and positive temperature

The numerical certificate `LJ.certificate` of `LJ/Unconditional.lean` discharges the premise
`Certificate`.  The quadratic contact premise is derived here from the same checker run: the
node cell at `s = 1` certifies a positive second Taylor coefficient.

These theorems use `native_decide` through the imported numerical files.
-/

open Set

namespace LJ.Local

open LJ LJCheck
open OAI.SharpPlanar (X Node h)

attribute [local irreducible] mkA6 kappaR zetaR memo mkCtx mkEnv

/-- A positive second coefficient at a double zero gives a quadratic lower bound nearby. -/
lemma quadratic_of_jet {F : ℕ → ℝ → ℝ} (hF : IsJet F) {c : ℝ} (hc : 0 < c) (h0 : F 0 c = 0)
    (h1 : F 1 c = 0) (h2 : 0 < F 2 c) :
    ∃ τ : ℝ, 0 < τ ∧ τ < c ∧ ∀ s, |s - c| ≤ τ → F 2 c / 2 * (s - c) ^ 2 ≤ F 0 s := by
  set m := F 2 c / 2 with hm
  have hcont : ContinuousAt (F 2) c := (hF 2 c hc).continuousAt
  have hev : ∀ᶠ y in nhds c, m < F 2 y ∧ 0 < y := by
    refine (hcont.eventually (eventually_gt_nhds (show m < F 2 c by rw [hm]; linarith))).and ?_
    exact eventually_gt_nhds hc
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.mp hev
  set τ := min (r / 2) (c / 2) with hτ
  have hτ0 : 0 < τ := lt_min (by positivity) (by positivity)
  have hτc : τ < c := lt_of_le_of_lt (min_le_right _ _) (by linarith)
  refine ⟨τ, hτ0, hτc, fun s hs => ?_⟩
  set I : Set ℝ := Icc (c - τ) (c + τ) with hI
  have hin : ∀ y ∈ I, m < F 2 y ∧ 0 < y := by
    intro y hy
    refine hball ?_
    have : |y - c| ≤ τ := by
      rw [abs_le]; constructor <;> linarith [hy.1, hy.2]
    rw [Real.dist_eq]
    exact lt_of_le_of_lt (this.trans (min_le_left _ _)) (by linarith)
  have hcI : c ∈ I := ⟨by linarith, by linarith⟩
  have hsI : s ∈ I := by
    have := abs_le.mp hs
    exact ⟨by linarith, by linarith⟩
  set g : ℝ → ℝ := fun y => F 0 y - m * (y - c) ^ 2 with hg
  set g' : ℝ → ℝ := fun y => F 1 y - 2 * m * (y - c) with hg'
  have dg : ∀ y ∈ I, HasDerivAt g (g' y) y := by
    intro y hy
    have a := hF 0 y (hin y hy).2
    have b := (((hasDerivAt_id y).sub_const c).pow 2).const_mul m
    refine (a.sub b).congr_deriv ?_
    simp only [hg', id_eq, Nat.cast_zero, zero_add, one_mul]
    push_cast
    ring
  have dg' : ∀ y ∈ I, HasDerivAt g' (2 * F 2 y - 2 * m) y := by
    intro y hy
    have a := hF 1 y (hin y hy).2
    have b := ((hasDerivAt_id y).sub_const c).const_mul (2 * m)
    refine (a.sub b).congr_deriv ?_
    push_cast
    ring
  have mono : MonotoneOn g' I := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (f' := fun y => 2 * F 2 y - 2 * m)
      (convex_Icc _ _) (fun y hy => (dg' y hy).continuousAt.continuousWithinAt)
      (fun y hy => (dg' y (interior_subset hy)).hasDerivWithinAt) (fun y hy => ?_)
    have := (hin y (interior_subset hy)).1
    linarith
  have g'c : g' c = 0 := by simp [hg', h1]
  have gc : g c = 0 := by simp [hg, h0]
  have key : 0 ≤ g s := by
    rcases le_total c s with hcs | hcs
    · have hsub : Icc c s ⊆ I := fun y hy => ⟨le_trans hcI.1 hy.1, le_trans hy.2 hsI.2⟩
      have m1 : MonotoneOn g (Icc c s) := by
        refine monotoneOn_of_hasDerivWithinAt_nonneg (f' := g') (convex_Icc _ _)
          (fun y hy => (dg y (hsub hy)).continuousAt.continuousWithinAt)
          (fun y hy => (dg y (hsub (interior_subset hy))).hasDerivWithinAt) (fun y hy => ?_)
        have hy' := interior_subset hy
        have := mono hcI (hsub hy') hy'.1
        rwa [g'c] at this
      have := m1 (left_mem_Icc.mpr hcs) (right_mem_Icc.mpr hcs) hcs
      rwa [gc] at this
    · have hsub : Icc s c ⊆ I := fun y hy => ⟨le_trans hsI.1 hy.1, le_trans hy.2 hcI.2⟩
      have m1 : AntitoneOn g (Icc s c) := by
        refine antitoneOn_of_hasDerivWithinAt_nonpos (f' := g') (convex_Icc _ _)
          (fun y hy => (dg y (hsub hy)).continuousAt.continuousWithinAt)
          (fun y hy => (dg y (hsub (interior_subset hy))).hasDerivWithinAt) (fun y hy => ?_)
        have hy' := interior_subset hy
        have := mono (hsub hy') hcI hy'.2
        rwa [g'c] at this
      have := m1 (left_mem_Icc.mpr hcs) (right_mem_Icc.mpr hcs) hcs
      rwa [gc] at this
  simp only [hg] at key
  linarith

/-- The node cell at `s = 1` of the certificate: `F₁''(1) > 0`. -/
lemma second_coeff_pos {x1 x2 : X} (hsys : sys (x1, x2) = rhs) : 0 < Fs 0 x1 x2 2 1 := by
  have hquad := LJCert.quad_ok
  have hres := LJCert.res_ok
  unfold checkRes at hres
  dsimp only at hres
  simp only [Bool.and_eq_true, decide_eq_true_iff] at hres
  obtain ⟨⟨⟨⟨hctx, href⟩, hqr⟩, hr0⟩, hr1⟩ := hres
  have ok := envOk_of_check LJCert.quadS LJCert.refS hquad hctx href
  have hqr' : ∀ k < 12, (qR k).pos = true := allUpto_spec hqr
  obtain ⟨Ap, Am, hA⟩ := blockOk_of_check LJCert.quadS LJCert.invS hquad LJCert.block_ok
  have hx : Close (parseRef LJCert.refS) x1 x2 := close_of_checks ok hqr' hr0 hr1 hA hsys
  have hc := LJCert.cells0A
  unfold cellChunk at hc
  dsimp only at hc
  simp only [Bool.and_eq_true] at hc
  have hcov := hc.2
  have hhead : (List.range 15).map nodeNat = 1 :: ((List.range 15).map nodeNat).tail := by
    decide
  rw [hhead, checkCover] at hcov
  simp only [Bool.and_eq_true, decide_eq_true_iff] at hcov
  obtain ⟨_, hsec⟩ := nodeRad_spec hcov.1.1
  set ρ := nodeRad (mkEnv (parseQuad LJCert.quadS) (parseRef LJCert.refS)) 0 1 with hρ
  unfold secondCheck at hsec
  rw [Bool.and_eq_true] at hsec
  obtain ⟨hcell, hsec⟩ := hsec
  split at hsec
  swap
  · exact absurd hsec (by simp)
  rename_i a B ha hB
  rw [decide_eq_true_iff] at hsec
  have hdata := cellData ok hcell ha hB hx
  have ec : ((8192 * 1 : ℕ) : ℝ) / 8192 = 1 := by norm_num
  rw [ec] at hdata
  have hρ0 : (0 : ℝ) < (ρ : ℝ) / 8192 := by
    have : 0 < ρ := (cellOk_spec hcell).1
    have : (0 : ℝ) < ρ := by exact_mod_cast this
    positivity
  have hK : KT = 20 := rfl
  -- all other terms of `lbSecond` are nonnegative
  have hB0 : 0 ≤ B := by
    have h1 := hdata.rem 1 ⟨by linarith, by linarith⟩
    have h2 : (0 : ℝ) ≤ (B : ℝ) :=
      le_trans (mul_nonneg (mul_nonneg (abs_nonneg _) (pow_nonneg hρ0.le _))
        (by positivity)) h1
    exact_mod_cast h2
  have hterm : ∀ i < KT - 3, 0 ≤ (((i + 3) * (i + 2) : ℕ) : ℤ) *
      ((aget a (i + 3)).absHi + aget (hErr (8192 * 1) ρ KT) (i + 3)) := by
    intro i hi
    have h1 := hdata.abs_coeff_le (k := i + 3) (by omega)
    have h2 : (0 : ℝ) ≤ (((aget a (i + 3)).absHi + aget (hErr (8192 * 1) ρ KT) (i + 3) : ℤ) : ℝ) :=
      le_trans (mul_nonneg (abs_nonneg _) (by positivity)) h1
    exact mul_nonneg (Int.natCast_nonneg _) (by exact_mod_cast h2)
  have hsum : 0 ≤ sumInt (fun i => (((i + 3) * (i + 2) : ℕ) : ℤ) *
      ((aget a (i + 3)).absHi + aget (hErr (8192 * 1) ρ KT) (i + 3))) (KT - 3) := by
    rw [sumInt_eq]
    exact Finset.sum_nonneg fun i hi => hterm i (Finset.mem_range.mp hi)
  have hlo : 0 < (aget a 2).lo - aget (hErr (8192 * 1) ρ KT) 2 := by
    unfold lbSecond at hsec
    have : 0 ≤ ((KT * (KT - 1) : ℕ) : ℤ) * B := mul_nonneg (Int.natCast_nonneg _) hB0
    omega
  have h3 := hdata.lo_coeff (k := 2) (by omega)
  have h4 : (0 : ℝ) < Fs 0 x1 x2 2 1 * ((ρ : ℝ) / 8192) ^ 2 * 2 ^ 80 :=
    lt_of_lt_of_le (by exact_mod_cast hlo) h3
  have h5 : (0 : ℝ) < ((ρ : ℝ) / 8192) ^ 2 * 2 ^ 80 := by positivity
  rw [mul_assoc] at h4
  exact pos_of_mul_pos_left h4 h5.le

/-- The quadratic contact premise holds. -/
theorem certificateQuad : CertificateQuad := by
  intro x1 x2 hsys
  have h2 := second_coeff_pos hsys
  have hnode := Fs_node hsys 0 ⟨1, by norm_num, by decide⟩
  simp only [Nat.cast_one] at hnode
  obtain ⟨τ, hτ, hτ1, hq⟩ := quadratic_of_jet (isJet_Fs 0 x1 x2) one_pos hnode.1 hnode.2 h2
  have hπh : 0 < Real.pi * h := pi_h_pos
  set e := Real.exp (-(Real.pi * h) * (1 + τ)) with he
  refine ⟨e * (Fs 0 x1 x2 2 1 / 2), τ, mul_pos (Real.exp_pos _) (by linarith), hτ,
    fun s hs => ?_⟩
  have hs' := abs_le.mp hs
  have hs0 : 0 < s := by linarith
  have hF := hq s hs
  rw [Fs_zero_direct x1 x2 hs0] at hF
  have hw : W s - prof 1 (data1 x1) (data2 x2) s =
      Real.exp (-(Real.pi * h) * s) * (T1 s - Hf (data1 x1) (data2 x2) s) := by
    have e1 : Real.exp (-(Real.pi * h) * s) * Real.exp (Real.pi * h * s) = 1 := by
      rw [← Real.exp_add, show -(Real.pi * h) * s + Real.pi * h * s = 0 by ring, Real.exp_zero]
    change W s - (1 * VL s + Real.exp (-(Real.pi * h) * s) * Hf (data1 x1) (data2 x2) s) = _
    rw [mul_sub]
    unfold T1 VS
    rw [← mul_assoc, e1]
    ring
  rw [hw]
  have he1 : e ≤ Real.exp (-(Real.pi * h) * s) := by
    rw [he]
    refine Real.exp_le_exp.mpr ?_
    rw [neg_mul, neg_mul, neg_le_neg_iff]
    exact mul_le_mul_of_nonneg_left (by linarith [hs'.2]) hπh.le
  have hsq : 0 ≤ Fs 0 x1 x2 2 1 / 2 * (s - 1) ^ 2 := mul_nonneg (by linarith) (sq_nonneg _)
  rw [mul_assoc]
  exact mul_le_mul he1 hF hsq (Real.exp_pos _).le

/-! ### The unconditional statements -/

theorem localOrder : LocalOrder := localOrder_of_certificate LJ.certificate
theorem smallExcess : SmallExcess := smallExcess_of_certificate LJ.certificate
theorem groundStates : GroundStates := groundStates_of_certificate LJ.certificate
theorem surfaceEnergy : SurfaceEnergy := surfaceEnergy_of_certificate LJ.certificate
theorem hardWallGibbs : HardWallGibbs := hardWallGibbs_of_certificate LJ.certificate certificateQuad
theorem infiniteConfigurations : InfiniteConfigurations := infiniteConfigurations_of_certificate LJ.certificate
theorem localOrderPeriodic : LocalOrderPeriodic := localOrderPeriodic_of_certificate LJ.certificate
theorem periodicGibbs : PeriodicGibbs := periodicGibbs_of_certificate LJ.certificate certificateQuad

end LJ.Local
