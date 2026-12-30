import LJ.Mix.Phi

/-!
# Minorants for the one-parameter family of potentials

`phi τ s = ∂_τ (e^{-τs} / M(τ))`, `M(τ) = τ ∑_{v ≠ 0} |v|² e^{-τ|v|²}`.  For every `τ > 0` there is a
radial pair `(f, g)` with `f ≤ phi τ`, `g ≥ 0`, `g(0) = 0` and `f(0) = -∑_{v ≠ 0} phi τ (|v|²)`.
-/

open MeasureTheory Set
open scoped Real FourierTransform

namespace LJ

open OAI.SharpPlanar (b b_pos b_sq hexNat h Node CardinalData hexNode)
open LJCheck (tgJ dirA dirB dualA dualN dualN' HJ Sol dirFree dualFree)

/-! ### The normalisation -/

/-- `M(τ) = τ ∑_{v ≠ 0} |v|² e^{-τ|v|²}`. -/
noncomputable def Mt (τ : ℝ) : ℝ := τ * Th 1 τ
noncomputable def Mt' (τ : ℝ) : ℝ := Th 1 τ - τ * Th 2 τ

lemma Mt_pos {τ : ℝ} (hτ : 0 < τ) : 0 < Mt τ := mul_pos hτ (Th_pos 1 hτ)

lemma hasDerivAt_Mt {τ : ℝ} (hτ : 0 < τ) : HasDerivAt Mt (Mt' τ) τ := by
  refine ((hasDerivAt_id' τ).mul (hasDerivAt_Th 1 hτ)).congr_deriv ?_
  unfold Mt'; ring

/-- The potential `∂_τ (e^{-τs} / M(τ))`. -/
noncomputable def phi (τ s : ℝ) : ℝ := ef τ (-(Mt' τ / Mt τ ^ 2)) (-(1 / Mt τ)) s
noncomputable def phi' (τ s : ℝ) : ℝ := ef' τ (-(Mt' τ / Mt τ ^ 2)) (-(1 / Mt τ)) s

lemma phi_eq {τ : ℝ} (hτ : 0 < τ) (s : ℝ) :
    phi τ s = -(s * Mt τ + Mt' τ) / Mt τ ^ 2 * Real.exp (-τ * s) := by
  have := (Mt_pos hτ).ne'
  unfold phi ef; field_simp; ring

lemma hasDerivAt_phi (τ s : ℝ) : HasDerivAt (phi τ) (phi' τ s) s := hasDerivAt_ef _ _ _ s

lemma hasDerivAt_ratio {τ : ℝ} (hτ : 0 < τ) (s : ℝ) :
    HasDerivAt (fun τ => Real.exp (-τ * s) / Mt τ) (phi τ s) τ := by
  have h1 := ((hasDerivAt_id' τ).fun_neg.mul_const s).exp
  refine (h1.div (hasDerivAt_Mt hτ) (Mt_pos hτ).ne').congr_deriv ?_
  rw [phi_eq hτ]
  have := (Mt_pos hτ).ne'
  field_simp; ring

lemma summable_phi {τ : ℝ} (hτ : 0 < τ) : Summable (fun p : NZ => phi τ (hexNat p.1)) := by
  have h1 := ((summable_Th 0 hτ).mul_left (-(Mt' τ / Mt τ ^ 2))).add
    ((summable_Th 1 hτ).mul_left (-(1 / Mt τ)))
  refine h1.congr fun p => ?_
  unfold phi ef; ring

lemma tsum_phi {τ : ℝ} (hτ : 0 < τ) : ∑' p : NZ, phi τ (hexNat p.1) =
    -(Mt' τ / Mt τ ^ 2) * Th 0 τ + -(1 / Mt τ) * Th 1 τ := by
  unfold Th
  rw [← tsum_mul_left, ← tsum_mul_left,
    ← ((summable_Th 0 hτ).mul_left _).tsum_add ((summable_Th 1 hτ).mul_left _)]
  refine tsum_congr fun p => ?_
  unfold phi ef; ring

/-- The lattice is stationary for every `phi τ`. -/
lemma tsum_mul_phi' {τ : ℝ} (hτ : 0 < τ) :
    ∑' p : NZ, (hexNat p.1 : ℝ) * phi' τ (hexNat p.1) = 0 := by
  have h1 : ∑' p : NZ, (hexNat p.1 : ℝ) * phi' τ (hexNat p.1) =
      (-(1 / Mt τ) - τ * -(Mt' τ / Mt τ ^ 2)) * Th 1 τ + -(τ * -(1 / Mt τ)) * Th 2 τ := by
    unfold Th
    rw [← tsum_mul_left, ← tsum_mul_left,
      ← ((summable_Th 1 hτ).mul_left _).tsum_add ((summable_Th 2 hτ).mul_left _)]
    refine tsum_congr fun p => ?_
    unfold phi' ef'; ring
  rw [h1]
  have h2 := (Th_pos 1 hτ).ne'
  have h3 := hτ.ne'
  unfold Mt' Mt
  field_simp
  ring

/-! ### Functional equations -/

/-- `N(t) = ∑_v (1 - t|v|²) e^{-t|v|²}`. -/
noncomputable def Nt (t : ℝ) : ℝ := 1 + Th 0 t - t * Th 1 t
noncomputable def Nt' (t : ℝ) : ℝ := t * Th 2 t - 2 * Th 1 t

lemma poisson_exp (α β : ℝ) {τ : ℝ} (hτ : 0 < τ) :
    (β - τ * α) * Th 1 τ + -(τ * β) * Th 2 τ =
      -(kappa / τ * (α + β / τ) * (1 + Th 0 (kappa ^ 2 / τ)) +
        -(kappa / τ * (β / τ) * (kappa ^ 2 / τ)) * Th 1 (kappa ^ 2 / τ)) -
      ((-(kappa / τ * (β / τ) * (kappa ^ 2 / τ)) - kappa ^ 2 / τ * (kappa / τ * (α + β / τ))) *
          Th 1 (kappa ^ 2 / τ) +
        -(kappa ^ 2 / τ * -(kappa / τ * (β / τ) * (kappa ^ 2 / τ))) * Th 2 (kappa ^ 2 / τ)) := by
  have ht : 0 < kappa ^ 2 / τ := div_pos (pow_pos kappa_pos 2) hτ
  have h := (expPair α β hτ).poisson_deriv
  have h00 : hexNat (0 : ℤ × ℤ) = 0 := by decide
  rw [tsum_split (expPair α β hτ).summable_mf', tsum_split (expPair α β hτ).summable_g_hex,
    tsum_split (expPair α β hτ).summable_mg'] at h
  have key : ∀ {σ : ℝ} (_ : 0 < σ) (α β : ℝ), ∑' p : NZ, ef σ α β (hexNat p.1) =
      α * Th 0 σ + β * Th 1 σ := fun {σ} hσ α β => by
    unfold Th
    rw [← tsum_mul_left, ← tsum_mul_left,
      ← ((summable_Th 0 hσ).mul_left _).tsum_add ((summable_Th 1 hσ).mul_left _)]
    refine tsum_congr fun p => ?_
    unfold ef; ring
  have key' : ∀ {σ : ℝ} (_ : 0 < σ) (α β : ℝ), ∑' p : NZ, (hexNat p.1 : ℝ) * ef' σ α β (hexNat p.1) =
      (β - σ * α) * Th 1 σ + -(σ * β) * Th 2 σ := fun {σ} hσ α β => by
    unfold Th
    rw [← tsum_mul_left, ← tsum_mul_left,
      ← ((summable_Th 1 hσ).mul_left _).tsum_add ((summable_Th 2 hσ).mul_left _)]
    refine tsum_congr fun p => ?_
    unfold ef'; ring
  have e1 := key' hτ α β
  have e2 := key ht (kappa / τ * (α + β / τ)) (-(kappa / τ * (β / τ) * (kappa ^ 2 / τ)))
  have e3 := key' ht (kappa / τ * (α + β / τ)) (-(kappa / τ * (β / τ) * (kappa ^ 2 / τ)))
  simp only [h00, Nat.cast_zero, zero_mul, zero_add] at h
  have e4 : (expPair α β hτ).g 0 = kappa / τ * (α + β / τ) := by
    change eg τ α β 0 = _
    unfold eg; simp
  rw [e4] at h
  change ∑' p : NZ, (hexNat p.1 : ℝ) * ef' τ α β (hexNat p.1) =
    -(kappa / τ * (α + β / τ) + ∑' p : NZ, ef (kappa ^ 2 / τ) (kappa / τ * (α + β / τ))
      (-(kappa / τ * (β / τ) * (kappa ^ 2 / τ))) (hexNat p.1)) -
      ∑' p : NZ, (hexNat p.1 : ℝ) * ef' (kappa ^ 2 / τ) (kappa / τ * (α + β / τ))
        (-(kappa / τ * (β / τ) * (kappa ^ 2 / τ))) (hexNat p.1) at h
  rw [e1, e2, e3] at h
  linarith

lemma Mt_dual {τ : ℝ} (hτ : 0 < τ) : Mt τ = kappa / τ * Nt (kappa ^ 2 / τ) := by
  have h := poisson_exp 1 0 hτ
  unfold Mt Nt
  simp only [zero_div, mul_zero, zero_mul, neg_zero, add_zero, zero_sub, mul_one] at h
  linear_combination -h

lemma Mt'_dual {τ : ℝ} (hτ : 0 < τ) :
    Mt' τ = -(kappa / τ ^ 2) * (Nt (kappa ^ 2 / τ) + kappa ^ 2 / τ * Nt' (kappa ^ 2 / τ)) := by
  have h := poisson_exp 0 1 hτ
  have h3 := hτ.ne'
  unfold Mt' Nt Nt'
  generalize Th 0 (kappa ^ 2 / τ) = x0 at *
  generalize Th 1 (kappa ^ 2 / τ) = x1 at *
  generalize Th 2 (kappa ^ 2 / τ) = x2 at *
  field_simp at h ⊢
  linear_combination h

lemma Nt_eq {t : ℝ} (ht : 18 / 5 ≤ t) : Nt t = dualN t ∧ Nt' t = dualN' t := by
  unfold Nt Nt' dualN dualN'
  rw [Th_eq_th (by norm_num) ht, Th_eq_th (by norm_num) ht, Th_eq_th le_rfl ht,
    LJCheck.th_zero_eq, LJCheck.th_zero_eq, LJCheck.th_zero_eq]
  constructor <;> ring

lemma kappa_ge : 3714 / 1024 ≤ kappa := by
  unfold kappa
  rw [le_div_iff₀ b_pos]
  have h1 := Real.pi_gt_d6
  have h2 : b ≤ 86603 / 100000 := by nlinarith [b_sq, b_pos]
  nlinarith

/-! ### The pairs -/

/-- The properties of the minorant of `phi τ`. -/
structure IsTauPair (τ : ℝ) (P : RadialPair) : Prop where
  le : ∀ s, 0 < s → P.f s ≤ phi τ s
  eq : ∀ s, 0 < s → P.f s = phi τ s → ∃ n : Node, s = (n.val : ℝ)
  at_zero : P.f 0 < phi τ 0
  touch : ∀ n : Node, P.f n.val = phi τ n.val
  g_nonneg : ∀ y, 0 ≤ y → 0 ≤ P.g y
  g_eq : ∀ y, 0 < y → P.g y = 0 → ∃ n : Node, y = (n.val : ℝ)
  g_node : ∀ n : Node, P.g n.val = 0
  g_zero : P.g 0 = 0
  f_zero : P.f 0 = -∑' p : NZ, phi τ (hexNat p.1)

lemma exp_ah (s : ℝ) : Real.exp (-(π * h) * s) * Real.exp (π * h * s) = 1 := by
  rw [← Real.exp_add, show -(π * h) * s + π * h * s = 0 by ring, Real.exp_zero]

/-- `e^{-as} T(s)` for the targets of the checkers. -/
lemma damp_tgJ (t A B s : ℝ) : Real.exp (-(π * h) * s) * tgJ t A B 0 0 s =
    Real.exp t * ((A + (s - 1) * B) * Real.exp (-t * s)) := by
  rw [LJCheck.tgJ_zero, mul_zero, add_zero, ← mul_assoc, ← Real.exp_add, mul_left_comm (Real.exp t),
    ← Real.exp_add, mul_comm]
  congr 2; ring

lemma mkPair_f (p q : CardinalData) (s : ℝ) :
    (mkPair 0 p q).f s = Real.exp (-(π * h) * s) * HJ p q 0 s := by
  change 0 * VL s + _ = _
  rw [zero_mul, zero_add, LJCheck.HJ_zero]

lemma mkPair_g (p q : CardinalData) (s : ℝ) :
    (mkPair 0 p q).g s = Real.exp (-(π * h) * s) * HJ q p 0 s := by
  change 0 * VLhat s + _ = _
  rw [zero_mul, zero_add, LJCheck.HJ_zero]

lemma mkPair_f' (p q : CardinalData) (s : ℝ) :
    (mkPair 0 p q).f' s = Real.exp (-(π * h) * s) * (-(π * h)) * HJ p q 0 s +
      Real.exp (-(π * h) * s) * HJ p q 1 s := by
  change 0 * VL' s + _ = _
  rw [zero_mul, zero_add, LJCheck.HJ_zero, LJCheck.HJ_one]

lemma mkPair_g' (p q : CardinalData) (s : ℝ) :
    (mkPair 0 p q).g' s = Real.exp (-(π * h) * s) * (-(π * h)) * HJ q p 0 s +
      Real.exp (-(π * h) * s) * HJ q p 1 s := by
  change 0 * VLhat' s + _ = _
  rw [zero_mul, zero_add, LJCheck.HJ_zero, LJCheck.HJ_one]

/-- The derivative of `e^{-as} U(s)`. -/
lemma damp_deriv {U : ℕ → ℝ → ℝ} (hU : LJCheck.IsJetA U) {F : ℝ → ℝ} {F' s : ℝ}
    (hF : HasDerivAt F F' s) (h0 : ∀ s, F s = Real.exp (-(π * h) * s) * U 0 s) :
    F' = Real.exp (-(π * h) * s) * (-(π * h)) * U 0 s + Real.exp (-(π * h) * s) * U 1 s := by
  have h1 := (hasDerivAt_exp_lin (-(π * h)) s).mul (hU 0 s)
  have h2 : HasDerivAt F _ s := h1.congr_of_eventuallyEq (Filter.Eventually.of_forall h0)
  rw [hF.unique h2]
  norm_num

/-- The factor of the direct profiles. -/
noncomputable def cDir (τ : ℝ) : ℝ := 6 * Real.exp (-τ) * Real.exp (-τ) / Mt τ ^ 2

/-- The factor of the dual profiles. -/
noncomputable def cDual (τ : ℝ) : ℝ :=
  kappa ^ 2 * (kappa ^ 2 / τ) * Real.exp (-(kappa ^ 2 / τ)) / (τ ^ 3 * Mt τ ^ 2)

/-- The direct profiles, `τ ≥ κ`, with their data. -/
theorem tauPair_dir_full {τ : ℝ} (hτ : kappa ≤ τ) : ∃ p q P,
    LJCheck.Sol (fun k s => cDir τ * tgJ τ (dirA τ) (dirB τ) 0 k s)
      (fun i => cDir τ * LJCheck.dirFree τ i) 0 1 p q ∧
    (∀ s, P.f s = Real.exp (-(π * h) * s) * HJ p q 0 s) ∧
    (∀ y, P.g y = Real.exp (-(π * h) * y) * HJ q p 0 y) ∧ IsTauPair τ P ∧
    ∃ c ρ : ℝ, 0 < c ∧ 0 < ρ ∧ ∀ s : ℝ, |s - 1| ≤ ρ → c * (s - 1) ^ 2 ≤ phi τ s - P.f s := by
  have hk := kappa_ge
  have ht : 3714 / 1024 ≤ τ := hk.trans hτ
  have ht' : 18 / 5 ≤ τ := le_trans (by norm_num) ht
  have τ0 : 0 < τ := by linarith
  have hM := Mt_pos τ0
  obtain ⟨p, q, H⟩ := LJCert.sol_dir ht
  set c : ℝ := 6 * Real.exp (-τ) * Real.exp (-τ) / Mt τ ^ 2 with hc
  have c0 : 0 < c := by positivity
  obtain ⟨p, q, H⟩ := H.smul c0
  have hj : LJCheck.IsJetA fun k s => c * tgJ τ (dirA τ) (dirB τ) 0 k s := by
    simp only [LJCheck.tgJ_smul]; exact LJCheck.isJet_tgJ _ _ _ _
  have hphi : ∀ s, phi τ s = Real.exp (-(π * h) * s) * (c * tgJ τ (dirA τ) (dirB τ) 0 0 s) := by
    intro s
    rw [mul_left_comm, damp_tgJ, phi_eq τ0, hc]
    have e : Real.exp (-τ) * Real.exp τ = 1 := by rw [← Real.exp_add]; simp
    have e1 : Mt' τ + s * Mt τ =
        -(6 * Real.exp (-τ) * (dirA τ + (s - 1) * dirB τ)) := by
      unfold Mt' Mt dirB dirA
      rw [Th_eq_th (by norm_num) ht', Th_eq_th le_rfl ht']
      unfold dirB; ring
    rw [show s * Mt τ + Mt' τ = Mt' τ + s * Mt τ by ring, e1]
    have hM' := hM.ne'
    field_simp
    linear_combination -(dirA τ + (s - 1) * dirB τ) * e
  set P := mkPair 0 p q with hP
  have cf : ∀ n : Node, P.f n.val = phi τ n.val := fun n => by
    rw [mkPair_f, H.node1 n 0 (by norm_num), hphi]
  have cf' : ∀ n : Node, P.f' n.val = phi' τ n.val := fun n => by
    rw [mkPair_f', H.node1 n 0 (by norm_num), H.node1 n 1 (by norm_num)]
    exact (damp_deriv hj (hasDerivAt_phi τ n.val) hphi).symm
  have cg : ∀ n : Node, P.g n.val = 0 := fun n => by
    rw [mkPair_g, H.node2 n 0 (by norm_num), mul_zero]
  have cg' : ∀ n : Node, P.g' n.val = 0 := fun n => by
    rw [mkPair_g', H.node2 n 0 (by norm_num), H.node2 n 1 (by norm_num), mul_zero, mul_zero,
      add_zero]
  obtain ⟨g0, f0⟩ := P.origin_of_nodes cf cf' cg cg'
  rw [tsum_mul_phi' τ0, neg_zero] at g0
  rw [g0, zero_sub] at f0
  have q0 : HJ q p 0 0 = 0 := by
    rw [mkPair_g] at g0
    exact (mul_eq_zero.mp g0).resolve_left (Real.exp_pos _).ne'
  have lt1 := H.pos1 (fun h => absurd rfl h)
  have lt2 := H.pos2 (fun _ => q0)
  have flt : ∀ s, 0 < s → (∀ n : Node, s ≠ (n.val : ℝ)) → P.f s < phi τ s := fun s hs hn => by
    rw [mkPair_f, hphi]; exact mul_lt_mul_of_pos_left (lt1 s hs hn) (Real.exp_pos _)
  have glt : ∀ s, 0 < s → (∀ n : Node, s ≠ (n.val : ℝ)) → 0 < P.g s := fun s hs hn => by
    rw [mkPair_g]; exact mul_pos (Real.exp_pos _) (lt2 s hs hn)
  refine ⟨p, q, P, H, mkPair_f p q, mkPair_g p q, ⟨fun s hs => ?_, fun s hs he => ?_, ?_, cf,
    fun y hy => ?_, fun y hy he => ?_, cg, g0, f0⟩, ?_⟩
  · by_cases hn : ∃ n : Node, s = (n.val : ℝ)
    · obtain ⟨n, rfl⟩ := hn; exact (cf n).le
    · exact (flt s hs (not_exists.mp hn)).le
  · by_contra hn; exact absurd he (flt s hs (not_exists.mp hn)).ne
  · rw [mkPair_f, hphi]; exact mul_lt_mul_of_pos_left (H.zero1 rfl) (Real.exp_pos _)
  · rcases hy.eq_or_lt with rfl | hy
    · exact g0.ge
    by_cases hn : ∃ n : Node, y = (n.val : ℝ)
    · obtain ⟨n, rfl⟩ := hn; exact (cg n).ge
    · exact (glt y hy (not_exists.mp hn)).le
  · by_contra hn; exact absurd he (glt y hy (not_exists.mp hn)).ne'
  · obtain ⟨c', ρ, hc', hρ, hq⟩ := H.quad1
    have ha : 0 < π * h := mul_pos Real.pi_pos (by norm_num [OAI.SharpPlanar.h])
    refine ⟨Real.exp (-(π * h) * (1 + ρ)) * c', ρ, by positivity, hρ, fun s hs => ?_⟩
    rw [mkPair_f, hphi, ← mul_sub, mul_assoc]
    refine mul_le_mul (Real.exp_le_exp.mpr ?_) (hq s hs) (by positivity) (Real.exp_pos _).le
    have := (abs_le.mp hs).2
    nlinarith

/-- The direct profiles, `τ ≥ κ`, with quadratic growth at the first shell. -/
theorem exists_tauPair_dir {τ : ℝ} (hτ : kappa ≤ τ) : ∃ P, IsTauPair τ P ∧
    ∃ c ρ : ℝ, 0 < c ∧ 0 < ρ ∧ ∀ s : ℝ, |s - 1| ≤ ρ → c * (s - 1) ^ 2 ≤ phi τ s - P.f s :=
  let ⟨_, _, P, _, _, _, h, h'⟩ := tauPair_dir_full hτ
  ⟨P, h, h'⟩

/-- For `τ ≥ 3.6269` the potential is attractive from the first shell on. -/
lemma phi_neg {τ s : ℝ} (hτ' : 36269 / 10000 ≤ τ) (hs : 1 ≤ s) : phi τ s < 0 := by
  have hτ : 18 / 5 ≤ τ := by linarith
  have τ0 : 0 < τ := by linarith
  have hM := Mt_pos τ0
  rw [phi_eq τ0]
  refine mul_neg_of_neg_of_pos (div_neg_of_neg_of_pos ?_ (by positivity)) (Real.exp_pos _)
  have h1 : 0 < Mt τ + Mt' τ := by
    have e : Mt τ + Mt' τ = 6 * Real.exp (-τ) *
        (LJCheck.th 1 1 τ - τ * (LJCheck.th 2 1 τ - LJCheck.th 1 1 τ)) := by
      unfold Mt' Mt
      rw [Th_eq_th (by norm_num) hτ, Th_eq_th le_rfl hτ]; ring
    rw [e]
    refine mul_pos (by positivity) ?_
    have a0 := LJCheck.rj_nonneg (j := 1) (by norm_num) hτ
    have b0 := (LJCheck.rj_small hτ' (j := 2) le_rfl).2.1
    unfold LJCheck.rj at a0 b0
    nlinarith
  nlinarith

/-- The dual profiles, `τ ≤ κ`, with their data. -/
theorem tauPair_dual_full {τ : ℝ} (τ0 : 0 < τ) (hτ : τ ≤ kappa) : ∃ o p q P,
    LJCheck.Sol (fun k s => cDual τ *
        tgJ (kappa ^ 2 / τ) (dualA (kappa ^ 2 / τ)) (dualN (kappa ^ 2 / τ)) 0 k s)
      (fun i => cDual τ * LJCheck.dualFree (kappa ^ 2 / τ) i) o 0 p q ∧
    (∀ s, P.f s = phi τ s - Real.exp (-(π * h) * s) * HJ q p 0 s) ∧
    (∀ y, P.g y = eg τ (-(Mt' τ / Mt τ ^ 2)) (-(1 / Mt τ)) y -
      Real.exp (-(π * h) * y) * HJ p q 0 y) ∧ IsTauPair τ P := by
  have hk := kappa_ge
  have k0 := kappa_pos
  set t := kappa ^ 2 / τ with htd
  have ht : 3714 / 1024 ≤ t := by
    refine hk.trans ?_
    rw [htd, le_div_iff₀ τ0, pow_two]
    exact mul_le_mul_of_nonneg_left hτ k0.le
  have ht' : 18 / 5 ≤ t := le_trans (by norm_num) ht
  have t0 : 0 < t := by linarith
  have hM := Mt_pos τ0
  obtain ⟨o, -, p, q, H⟩ := LJCert.sol_dual ht
  set c : ℝ := kappa ^ 2 * t * Real.exp (-t) / (τ ^ 3 * Mt τ ^ 2) with hc
  have c0 : 0 < c := by positivity
  obtain ⟨p, q, H⟩ := H.smul c0
  have hj : LJCheck.IsJetA fun k s => c * tgJ t (dualA t) (dualN t) 0 k s := by
    simp only [LJCheck.tgJ_smul]; exact LJCheck.isJet_tgJ _ _ _ _
  set P₀ := expPair (-(Mt' τ / Mt τ ^ 2)) (-(1 / Mt τ)) τ0 with hP0
  have hg0 : ∀ y, P₀.g y = Real.exp (-(π * h) * y) * (c * tgJ t (dualA t) (dualN t) 0 0 y) := by
    intro y
    rw [mul_left_comm, damp_tgJ, hc]
    change eg τ (-(Mt' τ / Mt τ ^ 2)) (-(1 / Mt τ)) y = _
    unfold eg
    rw [← htd]
    have e : Real.exp (-t) * Real.exp t = 1 := by rw [← Real.exp_add]; simp
    have e1 := Mt_dual τ0
    have e2 := Mt'_dual τ0
    rw [← htd, (Nt_eq ht').1] at e1
    rw [← htd, (Nt_eq ht').1, (Nt_eq ht').2] at e2
    have hM' := hM.ne'
    have hτ' := τ0.ne'
    have e3 : dualA t = dualN t + dualN' t := rfl
    have e4 : (kappa / τ * (-(Mt' τ / Mt τ ^ 2) + -(1 / Mt τ) / τ) +
        -(kappa / τ * (-(1 / Mt τ) / τ) * t) * y) =
        kappa ^ 2 * t / (τ ^ 3 * Mt τ ^ 2) * (dualA t + (y - 1) * dualN t) := by
      have e5 : (kappa / τ * (-(Mt' τ / Mt τ ^ 2) + -(1 / Mt τ) / τ) +
        -(kappa / τ * (-(1 / Mt τ) / τ) * t) * y) =
          kappa / (τ ^ 2 * Mt τ ^ 2) * (-τ * Mt' τ - Mt τ * (1 - t * y)) := by
        field_simp; ring
      rw [e5, e2, e3]
      have e6 : -τ * (-(kappa / τ ^ 2) * (dualN t + t * dualN' t)) - Mt τ * (1 - t * y) =
          kappa / τ * t * (dualN' t + y * dualN t) := by
        rw [e1]; field_simp; ring
      rw [e6]; field_simp; ring
    rw [e4]
    have e7 : kappa ^ 2 * t * Real.exp (-t) / (τ ^ 3 * Mt τ ^ 2) *
        (Real.exp t * ((dualA t + (y - 1) * dualN t) * Real.exp (-t * y))) =
        (Real.exp (-t) * Real.exp t) * (kappa ^ 2 * t / (τ ^ 3 * Mt τ ^ 2) *
          (dualA t + (y - 1) * dualN t) * Real.exp (-t * y)) := by ring
    rw [e7, e, one_mul]
  set P := P₀.addMul (mkPair 0 q p) (-1) with hP
  have Pf : ∀ s, P.f s = phi τ s - Real.exp (-(π * h) * s) * HJ q p 0 s := fun s => by
    change P₀.f s + -1 * (mkPair 0 q p).f s = _
    rw [mkPair_f]
    change phi τ s + _ = _
    ring
  have Pg : ∀ y, P.g y = Real.exp (-(π * h) * y) *
      (c * tgJ t (dualA t) (dualN t) 0 0 y - HJ p q 0 y) := fun y => by
    change P₀.g y + -1 * (mkPair 0 q p).g y = _
    rw [mkPair_g, hg0]; ring
  have cf : ∀ n : Node, P.f n.val = phi τ n.val := fun n => by
    rw [Pf, H.node2 n 0 (by norm_num), mul_zero, sub_zero]
  have cf' : ∀ n : Node, P.f' n.val = phi' τ n.val := fun n => by
    change phi' τ n.val + -1 * (mkPair 0 q p).f' n.val = _
    rw [mkPair_f', H.node2 n 0 (by norm_num), H.node2 n 1 (by norm_num)]; ring
  have cg : ∀ n : Node, P.g n.val = 0 := fun n => by
    rw [Pg, H.node1 n 0 (by norm_num), sub_self, mul_zero]
  have cg' : ∀ n : Node, P.g' n.val = 0 := fun n => by
    change P₀.g' n.val + -1 * (mkPair 0 q p).g' n.val = _
    rw [mkPair_g', H.node1 n 0 (by norm_num), H.node1 n 1 (by norm_num)]
    have h1 : P₀.g' n.val = _ := damp_deriv (F := P₀.g) hj
      (hasDerivAt_ef (kappa ^ 2 / τ) _ _ n.val : HasDerivAt P₀.g (P₀.g' n.val) _) hg0
    rw [h1]; ring
  obtain ⟨g0, f0⟩ := P.origin_of_nodes cf cf' cg cg'
  rw [tsum_mul_phi' τ0, neg_zero] at g0
  rw [g0, zero_sub] at f0
  have q0 : c * tgJ t (dualA t) (dualN t) 0 0 0 = HJ p q 0 0 := by
    rw [Pg] at g0
    exact sub_eq_zero.mp ((mul_eq_zero.mp g0).resolve_left (Real.exp_pos _).ne')
  have lt1 := H.pos1 (fun _ => q0)
  have lt2 := H.pos2 (fun h => absurd rfl h)
  have flt : ∀ s, 0 < s → (∀ n : Node, s ≠ (n.val : ℝ)) → P.f s < phi τ s := fun s hs hn => by
    rw [Pf]; exact sub_lt_self _ (mul_pos (Real.exp_pos _) (lt2 s hs hn))
  have glt : ∀ s, 0 < s → (∀ n : Node, s ≠ (n.val : ℝ)) → 0 < P.g s := fun s hs hn => by
    rw [Pg]; exact mul_pos (Real.exp_pos _) (sub_pos.mpr (lt1 s hs hn))
  refine ⟨o, p, q, P, H, Pf, fun y => ?_, fun s hs => ?_, fun s hs he => ?_, ?_, cf, fun y hy => ?_,
    fun y hy he => ?_, cg, g0, f0⟩
  · rw [Pg, mul_sub, ← hg0]; rfl
  · by_cases hn : ∃ n : Node, s = (n.val : ℝ)
    · obtain ⟨n, rfl⟩ := hn; exact (cf n).le
    · exact (flt s hs (not_exists.mp hn)).le
  · by_contra hn; exact absurd he (flt s hs (not_exists.mp hn)).ne
  · rw [Pf]; exact sub_lt_self _ (mul_pos (Real.exp_pos _) (H.zero2 rfl))
  · rcases hy.eq_or_lt with rfl | hy
    · exact g0.ge
    by_cases hn : ∃ n : Node, y = (n.val : ℝ)
    · obtain ⟨n, rfl⟩ := hn; exact (cg n).ge
    · exact (glt y hy (not_exists.mp hn)).le
  · by_contra hn; exact absurd he (glt y hy (not_exists.mp hn)).ne'

/-- The dual profiles, `τ ≤ κ`. -/
theorem exists_tauPair_dual {τ : ℝ} (τ0 : 0 < τ) (hτ : τ ≤ kappa) : ∃ P, IsTauPair τ P :=
  let ⟨_, _, _, P, _, _, _, h⟩ := tauPair_dual_full τ0 hτ
  ⟨P, h⟩

/-- Every potential of the family has a sharp minorant. -/
theorem exists_tauPair {τ : ℝ} (hτ : 0 < τ) : ∃ P, IsTauPair τ P := by
  rcases le_total kappa τ with h | h
  · obtain ⟨P, hP, _⟩ := exists_tauPair_dir h
    exact ⟨P, hP⟩
  · exact exists_tauPair_dual hτ h

end LJ
