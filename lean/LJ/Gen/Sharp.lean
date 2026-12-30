import LJ.Gen.Mixture

/-!
# The mixtures are sharp minorants

Values at the origin, sign, contact points and decay of the mixture `H` and of its transform `G`,
and the two weights that occur: `v(s) = A s^{-p} - B s^{-q}` with a stationary lattice, and the pure
power `s^{-q}`.
-/

open MeasureTheory Set Filter Topology
open scoped Real

namespace LJ

open OAI.SharpPlanar (b b_pos b_sq hexNat h Node hexNode)

lemma exp_le_rpow {c q : ℝ} (hc : 0 < c) (hq : 0 ≤ q) : ∃ E, 0 ≤ E ∧ ∀ s, 0 ≤ s →
    Real.exp (-c * s) ≤ E * (1 + s) ^ (-q) := by
  obtain ⟨E, hE, h⟩ := exp_le_decay hc ⌈q⌉₊
  refine ⟨E, hE, fun s hs => (h s hs).trans ?_⟩
  rw [div_eq_mul_inv]
  refine mul_le_mul_of_nonneg_left ?_ hE
  rw [← Real.rpow_natCast, ← Real.rpow_neg (by linarith)]
  exact Real.rpow_le_rpow_of_exponent_le (by linarith) (neg_le_neg (Nat.le_ceil q))

lemma hasDerivAt_Th0_div {τ : ℝ} (hτ : 0 < τ) :
    HasDerivAt (fun u => Th 0 u / Mt u) (∑' p : NZ, phi τ (hexNat p.1)) τ := by
  have hM := (Mt_pos hτ).ne'
  refine ((hasDerivAt_Th 0 hτ).div (hasDerivAt_Mt hτ) hM).congr_deriv ?_
  rw [tsum_phi hτ]; field_simp; ring

namespace Weight

variable (w : Weight)

/-- The potential `∫ ρ(u) e^{-us} du`. -/
noncomputable def pot (s : ℝ) : ℝ := ∫ u in Ioi 0, w.rho u * Real.exp (-u * s)

variable {P Q : ℝ → RadialPair} {C : ℝ} (F : IsFam P Q C)

include F

/-- The value at the origin. -/
theorem H_zero (hT : IntegrableOn (fun u => w.rho u * Th 0 u) (Ioi 0)) :
    w.H Q 0 = w.W 0 - ∫ u in Ioi 0, w.rho u * Th 0 u := by
  have hk := kappa_pos
  have hC := F.pos
  have q := w.fam_f_int F le_rfl
  have qb : ∀ σ, 0 < σ → |(Q σ).f 0| ≤ C := fun σ hσ => by
    have := F.f_le σ hσ 0 le_rfl
    rwa [mul_zero, Real.exp_zero, mul_one] at this
  -- the left part
  have d1 : ∀ σ : ℝ, 0 < σ → HasDerivAt (fun u => (1 + Th 0 u) / Mt u)
      (phi σ 0 + ∑' p : NZ, phi σ (hexNat p.1)) σ := by
    intro σ hσ
    refine ((hasDerivAt_ratio hσ 0).add (hasDerivAt_Th0_div hσ)).congr_of_eventuallyEq
      (Eventually.of_forall fun u => ?_)
    simp only [mul_zero, Real.exp_zero, Pi.add_apply]
    rw [add_div]
  have e1 : ∀ σ, 0 < σ → σ ≤ kappa →
      phi σ 0 + ∑' p : NZ, phi σ (hexNat p.1) = -(Q σ).f 0 := fun σ h0 h1 => by
    have a := F.f_small σ h0 h1 0
    have c := (F.pair σ h0).f_zero
    linarith
  have e2 : ∀ σ, kappa < σ → ∑' p : NZ, phi σ (hexNat p.1) = -(Q σ).f 0 := fun σ h0 => by
    have c := (F.pair σ (hk.trans h0)).f_zero
    rw [F.large σ h0]; linarith
  have dual : ∀ σ, 0 < σ → (1 + Th 0 σ) / Mt σ =
      (1 + Th 0 (kappa ^ 2 / σ)) / Nt (kappa ^ 2 / σ) := fun σ hσ => by
    rw [Th0_dual hσ]; exact dual_K hσ _
  have b1 : ∀ σ, 0 < σ → σ ≤ kappa → |(1 + Th 0 σ) / Mt σ| ≤ 24 + C ∧
      |phi σ 0 + ∑' p : NZ, phi σ (hexNat p.1)| ≤ 24 + C := by
    intro σ h0 h1
    refine ⟨?_, ?_⟩
    · have ht := dual_arg h0 h1
      have t0 : 0 < kappa ^ 2 / σ := by linarith
      have hN := Nt_ge ht
      have h2 := Th_le ht (j := 0) (by norm_num)
      have h3 := Th_pos 0 t0
      have h4 : Real.exp (-(kappa ^ 2 / σ)) ≤ 1 := by
        rw [Real.exp_le_one_iff]; linarith
      rw [dual σ h0, abs_of_pos (div_pos (by linarith) (by linarith)), div_le_iff₀ (by linarith)]
      nlinarith
    · rw [e1 σ h0 h1, abs_neg]; linarith [qb σ h0]
  have l1 : Tendsto (fun σ => (1 + Th 0 σ) / Mt σ) (𝓝[>] 0) (𝓝 1) := by
    have h2 : Tendsto (fun t => (1 + Th 0 t) / Nt t) atTop (𝓝 ((1 + 0) / 1)) := by
      refine Tendsto.div (Tendsto.const_add 1 ?_) tendsto_Nt one_ne_zero
      simpa using tendsto_Th (j := 0) (by norm_num) 0
    rw [add_zero, div_one] at h2
    refine (h2.comp tendsto_dual).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with σ hσ
    exact (dual σ hσ).symm
  obtain ⟨-, -, i1⟩ := w.ibp_left d1 l1 b1
  -- the right part
  have b2 : ∀ σ, kappa < σ → |Th 0 σ / Mt σ| ≤ (7 + C) * Real.exp ((1 - 1) * σ) ∧
      |∑' p : NZ, phi σ (hexNat p.1)| ≤ (7 + C) * Real.exp ((1 - 1) * σ) := by
    intro σ hσ
    have h0 : 0 < σ := hk.trans hσ
    have hl := kappa_large.trans hσ.le
    rw [sub_self, zero_mul, Real.exp_zero, mul_one]
    constructor
    · have h1 := Th_le hl (j := 0) (by norm_num)
      have h2 := inv_Mt_large hl
      have h3 := Th_pos 0 h0
      have h4 := Mt_pos h0
      have h5 : Real.exp (-σ) * Real.exp σ = 1 := by rw [← Real.exp_add]; simp
      rw [abs_of_pos (div_pos h3 h4), div_eq_mul_inv]
      refine (mul_le_mul h1 h2 (inv_pos.mpr h4).le (by positivity)).trans ?_
      rw [mul_assoc, h5]; linarith
    · rw [e2 σ hσ, abs_neg]; linarith [qb σ h0]
  obtain ⟨-, -, i2⟩ := w.ibp_right (fun σ hσ => hasDerivAt_Th0_div hσ) one_pos le_rfl b2
  have r1 : ∫ σ in Ioc 0 kappa, w.W σ * (phi σ 0 + ∑' p : NZ, phi σ (hexNat p.1)) =
      -∫ σ in Ioc 0 kappa, w.W σ * (Q σ).f 0 := by
    rw [← integral_neg]
    refine setIntegral_congr_fun measurableSet_Ioc fun σ hσ => ?_
    rw [e1 σ hσ.1 hσ.2]; ring
  have r2 : ∫ σ in Ioi kappa, w.W σ * ∑' p : NZ, phi σ (hexNat p.1) =
      -∫ σ in Ioi kappa, w.W σ * (Q σ).f 0 := by
    rw [← integral_neg]
    refine setIntegral_congr_fun measurableSet_Ioi fun σ hσ => ?_
    rw [e2 σ hσ]; ring
  have r3 : ∫ σ in Ioc 0 kappa, w.rho σ * Mt σ * ((1 + Th 0 σ) / Mt σ) =
      (∫ u in Ioc 0 kappa, w.rho u) + ∫ u in Ioc 0 kappa, w.rho u * Th 0 u := by
    rw [← integral_add w.int_rho (hT.mono_set Ioc_subset_Ioi_self)]
    refine setIntegral_congr_fun measurableSet_Ioc fun σ hσ => ?_
    have := (Mt_pos hσ.1).ne'
    field_simp
  have r4 : ∫ σ in Ioi kappa, w.rho σ * Mt σ * (Th 0 σ / Mt σ) =
      ∫ u in Ioi kappa, w.rho u * Th 0 u := by
    refine setIntegral_congr_fun measurableSet_Ioi fun σ hσ => ?_
    have hσ0 : 0 < σ := kappa_pos.trans hσ
    have := (Mt_pos hσ0).ne'
    field_simp
  rw [r1, r3, mul_one, add_div] at i1
  rw [r2, r4] at i2
  unfold H Vl Rf
  rw [split_int q, split_int hT]
  simp only [mul_zero, Real.exp_zero, mul_one]
  have r5 : w.W kappa * (1 / Mt kappa + Th 0 kappa / Mt kappa) =
      w.W kappa / Mt kappa + w.W kappa * (Th 0 kappa / Mt kappa) := by ring
  rw [r5] at i1
  linarith

theorem H_le {s : ℝ} (hs : 0 < s) : w.H Q s ≤ w.pot s := by
  have h1 := (w.gap F hs).2
  have h2 : 0 ≤ ∫ σ in Ioi 0, w.W σ * (phi σ s - (P σ).f s) :=
    setIntegral_nonneg measurableSet_Ioi fun σ hσ =>
      mul_nonneg (w.pos σ hσ).le (sub_nonneg.mpr ((F.pair σ hσ).le s hs))
  unfold pot; linarith

theorem H_eq {s : ℝ} (hs : 0 < s) (he : w.H Q s = w.pot s) : ∃ n : Node, s = (n.val : ℝ) := by
  by_contra hn
  obtain ⟨h1, h2⟩ := w.gap F hs
  have h3 := setIntegral_pos_of_pos measurableSet_Ioi h1 (fun σ hσ =>
    mul_pos (w.pos σ hσ) (sub_pos.mpr (lt_of_le_of_ne ((F.pair σ hσ).le s hs) fun h =>
      hn ((F.pair σ hσ).eq s hs h)))) (by simp)
  unfold pot at he
  linarith

theorem H_node (n : Node) : w.H Q n.val = w.pot n.val := by
  have hs : (0 : ℝ) < n.val := by exact_mod_cast n.2.1
  have h1 := (w.gap F hs).2
  have e : EqOn (fun σ => w.W σ * (phi σ n.val - (P σ).f n.val)) (fun _ => 0) (Ioi 0) :=
    fun σ hσ => by dsimp only; rw [(F.pair σ hσ).touch, sub_self, mul_zero]
  rw [setIntegral_congr_fun measurableSet_Ioi e, integral_zero] at h1
  unfold pot; linarith

theorem G_nonneg {y : ℝ} (hy : 0 ≤ y) : 0 ≤ w.G Q y := by
  rcases hy.eq_or_lt with h | h
  · rw [← h, w.G_zero F]; exact w.W_nonneg
  · rw [(w.G_eq F h).2]
    exact setIntegral_nonneg measurableSet_Ioi fun σ hσ =>
      mul_nonneg (w.pos σ hσ).le ((F.pair σ hσ).g_nonneg y hy)

theorem G_eq_zero {y : ℝ} (hy : 0 < y) (he : w.G Q y = 0) : ∃ n : Node, y = (n.val : ℝ) := by
  by_contra hn
  obtain ⟨h1, h2⟩ := w.G_eq F hy
  have h3 := setIntegral_pos_of_pos measurableSet_Ioi h1 (fun σ hσ =>
    mul_pos (w.pos σ hσ) (lt_of_le_of_ne ((F.pair σ hσ).g_nonneg y hy.le) fun h =>
      hn ((F.pair σ hσ).g_eq y hy h.symm))) (by simp)
  linarith

theorem G_node (n : Node) : w.G Q n.val = 0 := by
  have hs : (0 : ℝ) < n.val := by exact_mod_cast n.2.1
  rw [(w.G_eq F hs).2]
  have e : EqOn (fun σ => w.W σ * (P σ).g n.val) (fun _ => 0) (Ioi 0) :=
    fun σ hσ => by dsimp only; rw [(F.pair σ hσ).g_node, mul_zero]
  rw [setIntegral_congr_fun measurableSet_Ioi e, integral_zero]

lemma Rf_le {s : ℝ} (hs : 0 ≤ s) :
    |w.Rf Q s| ≤ (∫ σ in Ioi 0, |w.W σ|) * C * Real.exp (-(π * h) * s) := by
  refine (norm_integral_le_integral_norm (fun σ => w.W σ * (Q σ).f s)).trans ?_
  rw [mul_assoc, ← integral_mul_const]
  refine setIntegral_mono_on (w.fam_f_int F hs).norm (w.int_W.norm.mul_const _)
    measurableSet_Ioi fun σ hσ => ?_
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left (F.f_le σ hσ s hs) (norm_nonneg _)

omit F in
lemma Vl_le {s : ℝ} (hs : 0 ≤ s) : |w.Vl s| ≤
    Real.exp kappa * (∫ u in Ioi 0, |w.rho u| * Real.exp (-u * (1 + s))) +
      |w.W kappa / Mt kappa| * Real.exp (-kappa * s) := by
  unfold Vl
  refine (abs_add_le _ _).trans (add_le_add ?_ (le_of_eq ?_))
  · refine (norm_integral_le_integral_norm (fun u => w.rho u * Real.exp (-u * s))).trans ?_
    have hi : IntegrableOn (fun u => |w.rho u| * Real.exp (-u * (1 + s))) (Ioi 0) := by
      refine (w.int_exp (1 + s) (by linarith)).norm.congr (Eventually.of_forall fun u => ?_)
      dsimp only
      rw [norm_mul, Real.norm_of_nonneg (Real.exp_pos _).le, Real.norm_eq_abs]
    have hi' : IntegrableOn (fun u => ‖w.rho u * Real.exp (-u * s)‖) (Ioc 0 kappa) := by
      refine Integrable.mono' w.int_rho.norm (w.aesm_rho.mul (by fun_prop)).norm ?_
      refine (ae_restrict_iff' measurableSet_Ioc).mpr (Eventually.of_forall fun u hu => ?_)
      have hu0 := hu.1
      rw [norm_norm, norm_mul, Real.norm_of_nonneg (Real.exp_pos _).le]
      refine mul_le_of_le_one_right (norm_nonneg _) ?_
      rw [Real.exp_le_one_iff]; nlinarith
    calc ∫ u in Ioc 0 kappa, ‖w.rho u * Real.exp (-u * s)‖
        ≤ ∫ u in Ioc 0 kappa, Real.exp kappa * (|w.rho u| * Real.exp (-u * (1 + s))) := by
          refine setIntegral_mono_on hi' ((hi.mono_set Ioc_subset_Ioi_self).const_mul _)
            measurableSet_Ioc fun u hu => ?_
          rw [norm_mul, Real.norm_of_nonneg (Real.exp_pos _).le, Real.norm_eq_abs, mul_left_comm,
            ← Real.exp_add]
          refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (abs_nonneg _)
          linarith [hu.2]
      _ = Real.exp kappa * ∫ u in Ioc 0 kappa, |w.rho u| * Real.exp (-u * (1 + s)) :=
          integral_const_mul _ _
      _ ≤ _ := by
          refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
          exact setIntegral_mono_set hi (Eventually.of_forall fun u => by positivity)
            (Eventually.of_forall Ioc_subset_Ioi_self)
  · rw [abs_mul, abs_of_pos (Real.exp_pos _)]

/-- Decay of the minorant. -/
theorem H_decay {q D : ℝ} (hq : 0 ≤ q) (hD : ∀ t, 1 ≤ t →
    ∫ u in Ioi 0, |w.rho u| * Real.exp (-u * t) ≤ D * t ^ (-q)) :
    ∃ D', 0 ≤ D' ∧ ∀ s, 0 ≤ s → |w.H Q s| ≤ D' * (1 + s) ^ (-q) := by
  obtain ⟨E1, hE1, h1⟩ := exp_le_rpow kappa_pos hq
  obtain ⟨E2, hE2, h2⟩ := exp_le_rpow ah_pos hq
  have hC := F.pos
  have hD0 : 0 ≤ D := by
    have h3 := hD 1 le_rfl
    rw [Real.one_rpow, mul_one] at h3
    exact (integral_nonneg fun u => by positivity).trans h3
  have hW : 0 ≤ ∫ σ in Ioi 0, |w.W σ| := integral_nonneg fun _ => abs_nonneg _
  refine ⟨Real.exp kappa * D + |w.W kappa / Mt kappa| * E1 + (∫ σ in Ioi 0, |w.W σ|) * C * E2,
    by positivity, fun s hs => ?_⟩
  unfold H
  refine (abs_add_le _ _).trans ?_
  rw [add_mul, add_mul]
  refine add_le_add ((w.Vl_le hs).trans (add_le_add ?_ ?_)) ((w.Rf_le F hs).trans ?_)
  · rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (hD (1 + s) (by linarith)) (Real.exp_pos _).le
  · rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (h1 s hs) (abs_nonneg _)
  · rw [mul_assoc _ E2]
    exact mul_le_mul_of_nonneg_left (h2 s hs) (by positivity)

end Weight

/-! ### The two weights -/

lemma abs_rho_bound (p : ℝ) (hp : 0 < p) {c t : ℝ} (ht : 0 < t) :
    IntegrableOn (fun u => |c * u ^ (p - 1)| * Real.exp (-u * t)) (Ioi 0) ∧
    ∫ u in Ioi 0, |c * u ^ (p - 1)| * Real.exp (-u * t) = |c| * (Real.Gamma p * t ^ (-p)) := by
  obtain ⟨a, e⟩ := mellin_exp hp ht
  have h1 : EqOn (fun u => |c| * (u ^ (p - 1) * Real.exp (-u * t)))
      (fun u => |c * u ^ (p - 1)| * Real.exp (-u * t)) (Ioi 0) := fun u hu => by
    have hu0 : 0 < u := hu
    dsimp only
    rw [abs_mul, abs_of_nonneg (Real.rpow_nonneg hu0.le (p - 1))]; ring
  refine ⟨IntegrableOn.congr_fun (a.const_mul _) h1 measurableSet_Ioi, ?_⟩
  rw [← setIntegral_congr_fun measurableSet_Ioi h1, integral_const_mul, e]

namespace PowPair

variable (L : PowPair)

lemma tail_pos {σ : ℝ} (hσ : 0 < σ) : 0 < ∫ u in Ioi σ, L.om u := by
  obtain ⟨u₀, hu₀, hneg, hpos⟩ := L.rho_sign
  obtain ⟨hi, h0⟩ := L.integral_om
  have hs : Ioi σ ⊆ Ioi 0 := Ioi_subset_Ioi hσ.le
  rcases le_or_gt u₀ σ with h | h
  · refine setIntegral_pos_of_pos measurableSet_Ioi (hi.mono_set hs) (fun u hu => ?_) (by simp)
    exact mul_pos (hpos u (h.trans_lt hu)) (Mt_pos (hs hu))
  · have h1 : 0 < ∫ u in Ioc 0 σ, -L.om u := by
      refine setIntegral_pos_of_pos measurableSet_Ioc (hi.mono_set Ioc_subset_Ioi_self).neg
        (fun u hu => ?_) (by simpa using hσ)
      exact neg_pos.mpr (mul_neg_of_neg_of_pos (hneg u hu.1 (hu.2.trans_lt h)) (Mt_pos hu.1))
    rw [integral_neg] at h1
    rw [← Ioc_union_Ioi_eq_Ioi hσ.le, setIntegral_union (Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi
      (hi.mono_set Ioc_subset_Ioi_self) (hi.mono_set hs)] at h0
    linarith

lemma continuousOn_rho : ContinuousOn L.rho (Ioi 0) := by
  have h : ∀ r : ℝ, ContinuousOn (fun u : ℝ => u ^ r) (Ioi 0) := fun r u hu =>
    (Real.continuousAt_rpow_const u r (Or.inl (ne_of_gt hu))).continuousWithinAt
  exact ((h _).const_smul (L.A / Real.Gamma L.p)).sub ((h _).const_smul (L.B / Real.Gamma L.q))

/-- The weight of `A s^{-p} - B s^{-q}`. -/
noncomputable def weight : Weight where
  rho := L.rho
  cont := L.continuousOn_rho
  int_exp _ hs := (L.rho_exp hs).1
  int_M := L.integral_om.1
  pos _ hσ := L.tail_pos hσ

lemma weight_W : L.weight.W 0 = 0 := L.integral_om.2

lemma weight_pot {s : ℝ} (hs : 0 < s) : L.weight.pot s = L.v s := (L.rho_exp hs).2

lemma weight_decay : ∃ D, ∀ t, 1 ≤ t →
    ∫ u in Ioi 0, |L.weight.rho u| * Real.exp (-u * t) ≤ D * t ^ (-L.q) := by
  refine ⟨|L.A / Real.Gamma L.p| * Real.Gamma L.p + |L.B / Real.Gamma L.q| * Real.Gamma L.q,
    fun t ht => ?_⟩
  have t0 : 0 < t := by linarith
  obtain ⟨a1, a2⟩ := abs_rho_bound L.p L.p0 (c := L.A / Real.Gamma L.p) t0
  obtain ⟨b1, b2⟩ := abs_rho_bound L.q L.q0 (c := L.B / Real.Gamma L.q) t0
  have hi : IntegrableOn (fun u => |L.rho u| * Real.exp (-u * t)) (Ioi 0) := by
    refine (L.rho_exp t0).1.norm.congr (Eventually.of_forall fun u => ?_)
    dsimp only
    rw [norm_mul, Real.norm_of_nonneg (Real.exp_pos _).le, Real.norm_eq_abs]
  change ∫ u in Ioi 0, |L.rho u| * Real.exp (-u * t) ≤ _
  calc ∫ u in Ioi 0, |L.rho u| * Real.exp (-u * t)
      ≤ ∫ u in Ioi 0, (|L.A / Real.Gamma L.p * u ^ (L.p - 1)| * Real.exp (-u * t) +
          |L.B / Real.Gamma L.q * u ^ (L.q - 1)| * Real.exp (-u * t)) := by
        refine setIntegral_mono_on hi (a1.add b1) measurableSet_Ioi fun u _ => ?_
        rw [← add_mul]
        exact mul_le_mul_of_nonneg_right (abs_sub _ _) (Real.exp_pos _).le
    _ = |L.A / Real.Gamma L.p| * (Real.Gamma L.p * t ^ (-L.p)) +
          |L.B / Real.Gamma L.q| * (Real.Gamma L.q * t ^ (-L.q)) := by
        rw [integral_add a1 b1, a2, b2]
    _ ≤ _ := by
        have h1 : t ^ (-L.p) ≤ t ^ (-L.q) :=
          Real.rpow_le_rpow_of_exponent_le ht (by linarith [L.hpq])
        have h2 := (Real.Gamma_pos_of_pos L.p0).le
        have h3 := mul_le_mul_of_nonneg_left h1 (mul_nonneg (abs_nonneg (L.A / Real.Gamma L.p)) h2)
        linarith

end PowPair

/-- The weight of the pure power `s^{-q}`. -/
noncomputable def pureWeight (q : ℝ) (hq : 1 < q) : Weight where
  rho u := 1 / Real.Gamma q * u ^ (q - 1)
  cont := fun u hu =>
    ((Real.continuousAt_rpow_const u (q - 1) (Or.inl (ne_of_gt hu))).const_mul _).continuousWithinAt
  int_exp s hs := by
    refine ((mellin_exp (by linarith : 0 < q) hs).1.const_mul (1 / Real.Gamma q)).congr
      (Eventually.of_forall fun u => ?_)
    dsimp only; ring
  int_M := by
    obtain ⟨a1, -⟩ := mellin_Th 1 (σ := q + 1) (by simpa using hq)
    refine IntegrableOn.congr_fun (a1.const_mul (1 / Real.Gamma q)) (fun u hu => ?_) measurableSet_Ioi
    have hu0 : u ≠ 0 := ne_of_gt hu
    rw [show q + 1 - 1 = q - 1 + 1 by ring, Real.rpow_add_one hu0]
    unfold Mt; ring
  pos σ hσ := by
    have hs : Ioi σ ⊆ Ioi 0 := Ioi_subset_Ioi hσ.le
    obtain ⟨a1, -⟩ := mellin_Th 1 (σ := q + 1) (by simpa using hq)
    have hi : IntegrableOn (fun u => 1 / Real.Gamma q * u ^ (q - 1) * Mt u) (Ioi 0) := by
      refine IntegrableOn.congr_fun (a1.const_mul (1 / Real.Gamma q)) (fun u hu => ?_)
        measurableSet_Ioi
      have hu0 : u ≠ 0 := ne_of_gt hu
      rw [show q + 1 - 1 = q - 1 + 1 by ring, Real.rpow_add_one hu0]
      unfold Mt; ring
    refine setIntegral_pos_of_pos measurableSet_Ioi (hi.mono_set hs) (fun u hu => ?_) (by simp)
    have hu0 : 0 < u := hs hu
    have h1 := Mt_pos hu0
    have h2 := Real.Gamma_pos_of_pos (by linarith : 0 < q)
    have h3 := Real.rpow_pos_of_pos hu0 (q - 1)
    positivity

section pure

variable {q : ℝ} (hq : 1 < q)

lemma pure_W : (pureWeight q hq).W 0 = q * Zs q := by
  obtain ⟨-, a2⟩ := mellin_Th 1 (σ := q + 1) (by simpa using hq)
  have h1 := (Real.Gamma_pos_of_pos (by linarith : 0 < q)).ne'
  have e : EqOn (fun u => 1 / Real.Gamma q * (u ^ (q + 1 - 1) * Th 1 u))
      (fun u => (pureWeight q hq).rho u * Mt u) (Ioi 0) := fun u hu => by
    have hu0 : u ≠ 0 := ne_of_gt hu
    change _ = 1 / Real.Gamma q * u ^ (q - 1) * Mt u
    dsimp only
    rw [show q + 1 - 1 = q - 1 + 1 by ring, Real.rpow_add_one hu0]
    unfold Mt; ring
  unfold Weight.W
  rw [← setIntegral_congr_fun measurableSet_Ioi e, integral_const_mul, a2,
    Real.Gamma_add_one (by linarith)]
  simp only [Nat.cast_one, add_sub_cancel_right]
  field_simp

lemma pure_pot {s : ℝ} (hs : 0 < s) : (pureWeight q hq).pot s = s ^ (-q) := by
  have h1 := (Real.Gamma_pos_of_pos (by linarith : 0 < q)).ne'
  have e : ∀ u, (pureWeight q hq).rho u * Real.exp (-u * s) =
      1 / Real.Gamma q * (u ^ (q - 1) * Real.exp (-u * s)) := fun u => by
    change 1 / Real.Gamma q * u ^ (q - 1) * _ = _
    ring
  unfold Weight.pot
  simp_rw [e]
  rw [integral_const_mul, (mellin_exp (by linarith) hs).2]
  field_simp

lemma pure_Th0 : IntegrableOn (fun u => (pureWeight q hq).rho u * Th 0 u) (Ioi 0) ∧
    ∫ u in Ioi 0, (pureWeight q hq).rho u * Th 0 u = Zs q := by
  have h1 := (Real.Gamma_pos_of_pos (by linarith : 0 < q)).ne'
  obtain ⟨a1, a2⟩ := mellin_Th 0 (σ := q) (by simpa using hq)
  have e : ∀ u, (pureWeight q hq).rho u * Th 0 u =
      1 / Real.Gamma q * (u ^ (q - 1) * Th 0 u) := fun u => by
    change 1 / Real.Gamma q * u ^ (q - 1) * _ = _
    ring
  simp_rw [e]
  refine ⟨a1.const_mul _, ?_⟩
  rw [integral_const_mul, a2]
  simp only [Nat.cast_zero, sub_zero]
  field_simp

lemma pure_decay : ∃ D, ∀ t, 1 ≤ t →
    ∫ u in Ioi 0, |(pureWeight q hq).rho u| * Real.exp (-u * t) ≤ D * t ^ (-q) := by
  refine ⟨|1 / Real.Gamma q| * Real.Gamma q, fun t ht => ?_⟩
  have := (abs_rho_bound q (by linarith) (c := 1 / Real.Gamma q) (by linarith : 0 < t)).2
  change ∫ u in Ioi 0, |1 / Real.Gamma q * u ^ (q - 1)| * Real.exp (-u * t) ≤ _
  rw [this, mul_assoc]

end pure

end LJ
