import LJLocal.GenLocal
import LJLocal.GenMin

/-!
# Profiles of sharp pairs

A profile for a potential `U`, in the variable `s = |x|² / ℓ²`, is a radial function `f ≤ U` with a
nonnegative transform `g`, such that `f = U` and `g = 0` at the squared lengths of the triangular
lattice.  We record the decay of `g` and of `U - f`, and the behaviour of `U - f` near the origin and
at the first shell.  Profiles exist for the two potentials that are needed: `A s^{-p} - B s^{-q}` with
stationary lattice, and `s^{-q}`.
-/

open MeasureTheory Set Filter Topology
open scoped Real FourierTransform

namespace LJ.Low

open LJ
open OAI.SharpPlanar (b b_pos b_sq hexNat h Node)
open LJCheck (tgJ dirA dirB HJ Sol dirFree)

structure Prof (U : ℝ → ℝ) where
  f : ℝ → ℝ
  g : ℝ → ℝ
  rad : IsRad f g
  g_nonneg : ∀ y, 0 ≤ y → 0 ≤ g y
  g_decay : ∃ C c : ℝ, 0 < c ∧ ∀ y, 0 ≤ y → g y ≤ C * Real.exp (-c * y)
  g_node : ∀ n : Node, g n.val = 0
  le : ∀ s, 0 < s → f s ≤ U s
  touch : ∀ n : Node, f n.val = U n.val
  gap : ∃ C c : ℝ, 0 < c ∧ ∀ s, 1 / 4 ≤ s → U s - f s ≤ C * Real.exp (-c * s)

/-- Strict positivity of the gap below the first shell, and quadratic growth at the first shell. -/
structure Prof.Strict {U : ℝ → ℝ} (P : Prof U) : Prop where
  low : ∃ w₀ : ℝ, 0 < w₀ ∧ ∀ s, 0 < s → s ≤ 81 / 100 → w₀ ≤ U s - P.f s
  quad : ∃ c : ℝ, 0 < c ∧ ∀ s, |s - 1| ≤ 1 / 50 → c * (s - 1) ^ 2 ≤ U s - P.f s

/-! ### Constants which are not uniform in the parameter -/

/-- Integration of a family of lower bounds with positive constants, which need not be measurable in
the parameter. -/
lemma exists_const {α β : ℝ} (hαβ : α < β) (K : ℝ → ℝ) (hK : ∀ σ ∈ Ioc α β, 0 < K σ) :
    ∃ c : ℝ, 0 < c ∧ ∀ (F : ℝ → ℝ) (t : ℝ), IntegrableOn F (Ioc α β) → 0 ≤ t →
      (∀ σ ∈ Ioc α β, t * K σ ≤ F σ) → c * t ≤ ∫ σ in Ioc α β, F σ := by
  set T : ℕ → Set ℝ := fun k => {τ | τ ∈ Ioc α β ∧ 1 / ((k : ℝ) + 1) ≤ K τ} with hT
  have hcover : Ioc α β ⊆ ⋃ k, T k := fun τ hτ => by
    obtain ⟨k, hk⟩ := exists_nat_one_div_lt (hK τ hτ)
    exact mem_iUnion.mpr ⟨k, hτ, hk.le⟩
  obtain ⟨k, hk⟩ : ∃ k, volume (T k) ≠ 0 := by
    by_contra h
    push Not at h
    have h1 := measure_mono_null hcover (measure_iUnion_null h)
    rw [Real.volume_Ioc, ENNReal.ofReal_eq_zero] at h1
    linarith
  have hfin : volume (T k) ≠ ⊤ := by
    refine ne_top_of_le_ne_top ?_ (measure_mono fun τ hτ => hτ.1)
    rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top
  set v := (volume (T k)).toReal with hv
  have hv0 : 0 < v := ENNReal.toReal_pos hk hfin
  have hk1 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  refine ⟨1 / ((k : ℝ) + 1) * v, by positivity, fun F t hF ht h => ?_⟩
  set l : ℝ := t * (1 / ((k : ℝ) + 1)) with hl
  have hl0 : 0 ≤ l := by positivity
  have hF0 : ∀ σ ∈ Ioc α β, 0 ≤ F σ := fun σ hσ => (mul_nonneg ht (hK σ hσ).le).trans (h σ hσ)
  have hTl : T k ⊆ {τ | l ≤ F τ} ∩ Ioc α β := fun τ hτ =>
    ⟨(mul_le_mul_of_nonneg_left hτ.2 ht).trans (h τ hτ.1), hτ.1⟩
  have h5 := mul_meas_ge_le_integral_of_nonneg (μ := volume.restrict (Ioc α β))
    ((ae_restrict_iff' measurableSet_Ioc).mpr (Eventually.of_forall hF0)) hF l
  have h6 : v ≤ (volume.restrict (Ioc α β)).real {τ | l ≤ F τ} := by
    rw [Measure.real, Measure.restrict_apply' measurableSet_Ioc, hv]
    refine ENNReal.toReal_mono (ne_top_of_le_ne_top ?_ (measure_mono inter_subset_right))
      (measure_mono hTl)
    rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top
  calc 1 / ((k : ℝ) + 1) * v * t = l * v := by rw [hl]; ring
    _ ≤ _ := (mul_le_mul_of_nonneg_left h6 hl0).trans h5

/-! ### Quadratic growth for the members of the family -/

section family

variable {P Q : ℝ → RadialPair} {C : ℝ} (F : IsFam P Q C)

include F

lemma fam_quad {σ : ℝ} (hσ : kappa < σ) : ∃ c : ℝ, 0 < c ∧ ∀ s : ℝ, |s - 1| ≤ 1 / 50 →
    c * (s - 1) ^ 2 ≤ phi σ s - (P σ).f s := by
  have hk := kappa_ge
  have ht : 3714 / 1024 ≤ σ := hk.trans hσ.le
  have ht' : 18 / 5 ≤ σ := le_trans (by norm_num) ht
  have τ0 : 0 < σ := by linarith
  have hM := Mt_pos τ0
  obtain ⟨p, q, H, hf, -⟩ := F.sol σ hσ
  have hphi : ∀ s, phi σ s =
      Real.exp (-(π * h) * s) * (cDir σ * tgJ σ (dirA σ) (dirB σ) 0 0 s) := by
    intro s
    rw [mul_left_comm, damp_tgJ, phi_eq τ0]
    unfold cDir
    have e : Real.exp (-σ) * Real.exp σ = 1 := by rw [← Real.exp_add]; simp
    have e1 : Mt' σ + s * Mt σ =
        -(6 * Real.exp (-σ) * (dirA σ + (s - 1) * dirB σ)) := by
      unfold Mt' Mt dirB dirA
      rw [Th_eq_th (by norm_num) ht', Th_eq_th le_rfl ht']
      unfold dirB; ring
    rw [show s * Mt σ + Mt' σ = Mt' σ + s * Mt σ by ring, e1]
    have hM' := hM.ne'
    field_simp
    linear_combination -(dirA σ + (s - 1) * dirB σ) * e
  obtain ⟨c', ρ, hc', hρ, hq⟩ := H.quad1
  have ha : 0 < π * h := ah_pos
  set c1 : ℝ := Real.exp (-(π * h) * (1 + ρ)) * c' with hc1
  have hc10 : 0 < c1 := by positivity
  have hq1 : ∀ s : ℝ, |s - 1| ≤ ρ → c1 * (s - 1) ^ 2 ≤ phi σ s - (P σ).f s := fun s hs => by
    rw [hf, hphi, ← mul_sub, hc1, mul_assoc]
    refine mul_le_mul (Real.exp_le_exp.mpr ?_) (hq s hs) (by positivity) (Real.exp_pos _).le
    have := (abs_le.mp hs).2
    nlinarith
  -- the rest of the interval is compact
  set K : Set ℝ := Icc (49 / 50) (51 / 50) ∩ {s | ρ ≤ |s - 1|} with hKd
  have hKc : IsCompact K := isCompact_Icc.inter_right
    (isClosed_le continuous_const (by fun_prop))
  have hcont : Continuous fun s => phi σ s - (P σ).f s :=
    (continuous_iff_continuousAt.mpr fun s => (hasDerivAt_phi σ s).continuousAt).sub
      (P σ).continuous_f
  have hpos : ∀ s ∈ K, 0 < phi σ s - (P σ).f s := by
    rintro s ⟨hs, hs1⟩
    have hs0 : 0 < s := by linarith [hs.1]
    refine sub_pos.mpr (lt_of_le_of_ne ((F.pair σ τ0).le s hs0) fun he => ?_)
    obtain ⟨n, hn⟩ := (F.pair σ τ0).eq s hs0 he
    have h1 : n.val = 1 := by
      have h2 : (n.val : ℝ) < 2 := by rw [← hn]; linarith [hs.2]
      have h3 : n.val < 2 := by exact_mod_cast h2
      have h4 := n.2.1
      omega
    rw [hn, h1] at hs1
    simp at hs1
    linarith
  obtain ⟨m, hm, hmK⟩ : ∃ m : ℝ, 0 < m ∧ ∀ s ∈ K, m ≤ phi σ s - (P σ).f s := by
    rcases K.eq_empty_or_nonempty with he | hne
    · exact ⟨1, one_pos, fun s hs => by rw [he] at hs; exact absurd hs (notMem_empty s)⟩
    · obtain ⟨s0, hs0, hmin⟩ := hKc.exists_isMinOn hne hcont.continuousOn
      exact ⟨_, hpos s0 hs0, fun s hs => hmin hs⟩
  refine ⟨min c1 m, lt_min hc10 hm, fun s hs => ?_⟩
  by_cases hs1 : |s - 1| ≤ ρ
  · exact (mul_le_mul_of_nonneg_right (min_le_left _ _) (sq_nonneg _)).trans (hq1 s hs1)
  · obtain ⟨g1, g2⟩ := abs_le.mp hs
    refine le_trans ?_ (hmK s ⟨⟨by linarith, by linarith⟩, (not_le.mp hs1).le⟩)
    have h1 : (s - 1) ^ 2 ≤ 1 := by nlinarith
    calc min c1 m * (s - 1) ^ 2 ≤ m * 1 :=
          mul_le_mul (min_le_right _ _) h1 (sq_nonneg _) hm.le
      _ = m := mul_one m

/-- Quadratic growth of the mixture. -/
lemma mix_quad (w : Weight) : ∃ c : ℝ, 0 < c ∧ ∀ s : ℝ, |s - 1| ≤ 1 / 50 →
    c * (s - 1) ^ 2 ≤ w.pot s - w.H Q s := by
  have hk := kappa_pos
  have h1 : ∀ σ : ℝ, ∃ c : ℝ, kappa < σ → 0 < c ∧ ∀ s : ℝ, |s - 1| ≤ 1 / 50 →
      c * (s - 1) ^ 2 ≤ phi σ s - (P σ).f s := fun σ => by
    by_cases hσ : kappa < σ
    · obtain ⟨c, hc, h⟩ := fam_quad F hσ; exact ⟨c, fun _ => ⟨hc, h⟩⟩
    · exact ⟨1, fun h => absurd h hσ⟩
  choose K hK using h1
  obtain ⟨c, hc, h2⟩ := exists_const (lt_add_one kappa) (fun σ => w.W σ * K σ) fun σ hσ =>
    mul_pos (w.pos σ (hk.trans hσ.1)) (hK σ hσ.1).1
  refine ⟨c, hc, fun s hs => ?_⟩
  have hs0 : 0 < s := by linarith [(abs_le.mp hs).1]
  obtain ⟨g1, g2⟩ := w.gap F hs0
  have hsub : Ioc kappa (kappa + 1) ⊆ Ioi 0 := fun σ hσ => hk.trans hσ.1
  refine (h2 (fun σ => w.W σ * (phi σ s - (P σ).f s)) ((s - 1) ^ 2) (g1.mono_set hsub)
    (sq_nonneg _) fun σ hσ => ?_).trans ?_
  · have h3 := (hK σ hσ.1).2 s hs
    have h4 := (w.pos σ (hsub hσ)).le
    calc (s - 1) ^ 2 * (w.W σ * K σ) = w.W σ * (K σ * (s - 1) ^ 2) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left h3 h4
  · refine (setIntegral_mono_set g1 ?_ (Eventually.of_forall hsub)).trans (le_of_eq g2)
    exact (ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun σ hσ =>
      mul_nonneg (w.pos σ hσ).le (sub_nonneg.mpr ((F.pair σ hσ).le s hs0)))

/-- Decay of the transform. -/
lemma mix_g_decay (w : Weight) : ∃ C' c : ℝ, 0 < c ∧ ∀ y, 0 ≤ y →
    w.G Q y ≤ C' * Real.exp (-c * y) := by
  have hk := kappa_pos
  have ha := ah_pos
  set c := min kappa (π * h) with hc
  have hc0 : 0 < c := lt_min hk ha
  set A := (∫ u in Ioc 0 kappa, ‖w.rho u / u‖ * kappa) with hA
  have hA0 : 0 ≤ A := setIntegral_nonneg measurableSet_Ioc fun u _ => by positivity
  set D := (∫ σ in Ioi 0, |w.W σ|) * C with hD
  have hD0 : 0 ≤ D := mul_nonneg (integral_nonneg fun _ => abs_nonneg _) F.pos.le
  refine ⟨A + |w.W kappa / Mt kappa| + D, c, hc0, fun y hy => ?_⟩
  have e1 : Real.exp (-kappa * y) ≤ Real.exp (-c * y) :=
    Real.exp_le_exp.mpr (by nlinarith [min_le_left kappa (π * h)])
  have e2 : Real.exp (-(π * h) * y) ≤ Real.exp (-c * y) :=
    Real.exp_le_exp.mpr (by nlinarith [min_le_right kappa (π * h)])
  have hE := Real.exp_pos (-c * y)
  have b1 : ∫ u in Ioc 0 kappa, w.rho u * (kappa / u * Real.exp (-(kappa ^ 2 / u) * y)) ≤
      A * Real.exp (-kappa * y) := by
    refine (le_abs_self _).trans ((norm_integral_le_integral_norm (μ := volume.restrict (Ioc 0 kappa))
      (fun u => w.rho u * (kappa / u * Real.exp (-(kappa ^ 2 / u) * y)))).trans ?_)
    rw [hA, ← integral_mul_const]
    have hi := (w.int_div.norm.mul_const kappa).mul_const (Real.exp (-kappa * y))
    refine integral_mono_of_nonneg (Eventually.of_forall fun u => norm_nonneg _) hi
      ((ae_restrict_iff' measurableSet_Ioc).mpr (Eventually.of_forall fun u hu => ?_))
    have hu0 := hu.1
    dsimp only
    rw [norm_mul, norm_mul, norm_div, norm_div, Real.norm_of_nonneg (Real.exp_pos _).le,
      Real.norm_of_nonneg hk.le, Real.norm_of_nonneg hu0.le]
    have h3 : Real.exp (-(kappa ^ 2 / u) * y) ≤ Real.exp (-kappa * y) := by
      refine Real.exp_le_exp.mpr ?_
      have h4 : kappa ≤ kappa ^ 2 / u := by
        rw [le_div_iff₀ hu0, pow_two]; exact mul_le_mul_of_nonneg_left hu.2 hk.le
      nlinarith
    calc ‖w.rho u‖ * (kappa / u * Real.exp (-(kappa ^ 2 / u) * y)) =
        ‖w.rho u‖ / u * kappa * Real.exp (-(kappa ^ 2 / u) * y) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left h3 (by positivity)
  have b2 : w.W kappa / Mt kappa * Real.exp (-kappa * y) ≤
      |w.W kappa / Mt kappa| * Real.exp (-kappa * y) :=
    mul_le_mul_of_nonneg_right (le_abs_self _) (Real.exp_pos _).le
  have b3 : w.Rg Q y ≤ D * Real.exp (-(π * h) * y) := by
    refine (le_abs_self _).trans ((norm_integral_le_integral_norm
      (fun σ => w.W σ * (Q σ).g y)).trans ?_)
    rw [hD, mul_assoc, ← integral_mul_const]
    refine setIntegral_mono_on (w.fam_g_int F hy).norm (w.int_W.norm.mul_const _)
      measurableSet_Ioi fun σ hσ => ?_
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (F.g_le σ hσ y hy) (norm_nonneg _)
  unfold Weight.G Weight.Vh
  have c1 := mul_le_mul_of_nonneg_left e1 hA0
  have c2 := mul_le_mul_of_nonneg_left e1 (abs_nonneg (w.W kappa / Mt kappa))
  have c3 := mul_le_mul_of_nonneg_left e2 hD0
  rw [add_mul, add_mul]
  linarith

/-- Decay of the gap. -/
lemma mix_gap_decay (w : Weight) : ∃ C' c : ℝ, 0 < c ∧ ∀ s, 1 / 4 ≤ s →
    w.pot s - w.H Q s ≤ C' * Real.exp (-c * s) := by
  have hk := kappa_pos
  have ha := ah_pos
  set c := min (kappa / 2) (π * h) with hc
  have hc0 : 0 < c := lt_min (by linarith) ha
  set A := ∫ u in Ioi (0 : ℝ), ‖w.rho u * Real.exp (-u * (1 / 8))‖ with hA
  have hA0 : 0 ≤ A := integral_nonneg fun _ => norm_nonneg _
  set D := (∫ σ in Ioi 0, |w.W σ|) * C with hD
  have hD0 : 0 ≤ D := mul_nonneg (integral_nonneg fun _ => abs_nonneg _) F.pos.le
  refine ⟨A + |w.W kappa / Mt kappa| + D, c, hc0, fun s hs => ?_⟩
  have hs0 : 0 < s := by linarith
  have e1 : Real.exp (-(kappa / 2) * s) ≤ Real.exp (-c * s) :=
    Real.exp_le_exp.mpr (by nlinarith [min_le_left (kappa / 2) (π * h)])
  have e2 : Real.exp (-(π * h) * s) ≤ Real.exp (-c * s) :=
    Real.exp_le_exp.mpr (by nlinarith [min_le_right (kappa / 2) (π * h)])
  have e3 : Real.exp (-kappa * s) ≤ Real.exp (-c * s) :=
    Real.exp_le_exp.mpr (by nlinarith [min_le_left (kappa / 2) (π * h)])
  have hi := w.int_exp s hs0
  have hi8 : IntegrableOn (fun u => ‖w.rho u * Real.exp (-u * (1 / 8))‖) (Ioi 0) :=
    (w.int_exp (1 / 8) (by norm_num)).norm
  have b1 : ∫ u in Ioi kappa, w.rho u * Real.exp (-u * s) ≤ A * Real.exp (-(kappa / 2) * s) := by
    refine (le_abs_self _).trans ((norm_integral_le_integral_norm (μ := volume.restrict (Ioi kappa))
      (fun u => w.rho u * Real.exp (-u * s))).trans ?_)
    have hsub : Ioi kappa ⊆ Ioi (0 : ℝ) := Ioi_subset_Ioi hk.le
    calc ∫ u in Ioi kappa, ‖w.rho u * Real.exp (-u * s)‖
        ≤ ∫ u in Ioi kappa, ‖w.rho u * Real.exp (-u * (1 / 8))‖ * Real.exp (-(kappa / 2) * s) := by
          refine setIntegral_mono_on (hi.mono_set hsub).norm ((hi8.mono_set hsub).mul_const _)
            measurableSet_Ioi fun u hu => ?_
          have hu0 : kappa < u := hu
          rw [norm_mul, norm_mul, mul_assoc, Real.norm_of_nonneg (Real.exp_pos _).le,
            Real.norm_of_nonneg (Real.exp_pos _).le, ← Real.exp_add]
          refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (norm_nonneg _)
          nlinarith
      _ = (∫ u in Ioi kappa, ‖w.rho u * Real.exp (-u * (1 / 8))‖) * Real.exp (-(kappa / 2) * s) :=
          integral_mul_const _ _
      _ ≤ _ := mul_le_mul_of_nonneg_right (setIntegral_mono_set hi8
          (Eventually.of_forall fun u => norm_nonneg _) (Eventually.of_forall hsub))
            (Real.exp_pos _).le
  have b2 : -(w.W kappa / Mt kappa * Real.exp (-kappa * s)) ≤
      |w.W kappa / Mt kappa| * Real.exp (-kappa * s) := by
    rw [← neg_mul]
    exact mul_le_mul_of_nonneg_right (neg_le_abs _) (Real.exp_pos _).le
  have b3 := (neg_le_abs _).trans (w.Rf_le F hs0.le)
  have c1 := mul_le_mul_of_nonneg_left e1 hA0
  have c2 := mul_le_mul_of_nonneg_left e3 (abs_nonneg (w.W kappa / Mt kappa))
  have c3 := mul_le_mul_of_nonneg_left e2 hD0
  have h1 : w.pot s = (∫ u in Ioc 0 kappa, w.rho u * Real.exp (-u * s)) +
      ∫ u in Ioi kappa, w.rho u * Real.exp (-u * s) := Weight.split_int hi
  rw [h1]
  unfold Weight.H Weight.Vl
  rw [add_mul, add_mul]
  linarith

/-- The profile of a mixture. -/
noncomputable def mixProf (w : Weight) {U : ℝ → ℝ} (hU : ∀ s, 0 < s → w.pot s = U s) : Prof U where
  f := w.H Q
  g := w.G Q
  rad := w.isRad_H F
  g_nonneg _ hy := w.G_nonneg F hy
  g_decay := mix_g_decay F w
  g_node n := w.G_node F n
  le s hs := by rw [← hU s hs]; exact w.H_le F hs
  touch n := by
    rw [← hU _ (by exact_mod_cast n.2.1)]; exact w.H_node F n
  gap := by
    obtain ⟨C', c, hc, h⟩ := mix_gap_decay F w
    exact ⟨C', c, hc, fun s hs => by rw [← hU s (by linarith)]; exact h s hs⟩

lemma continuous_H (w : Weight) : ContinuousOn (w.H Q) (Ici 0) := by
  have h1 := (w.isRad_H F).cont
  have hb := b_pos
  have h2 : Continuous fun s : ℝ => (EuclideanSpace.single (0 : Fin 2) (Real.sqrt (s / b)) : Plane) := by
    have : Continuous fun s : ℝ => (Real.sqrt (s / b)) • (EuclideanSpace.single (0 : Fin 2) (1 : ℝ) : Plane) := by
      fun_prop
    refine this.congr fun s => ?_
    ext i; fin_cases i <;> simp
  refine (h1.comp h2).continuousOn.congr fun s hs => ?_
  have hs0 : (0 : ℝ) ≤ s := hs
  simp only [Function.comp_apply]
  congr 1
  rw [EuclideanSpace.norm_single, Real.norm_of_nonneg (Real.sqrt_nonneg _),
    Real.sq_sqrt (by positivity)]
  field_simp

/-- The gap is bounded below under the first shell if the potential is singular at the origin. -/
lemma mix_low (w : Weight) {U : ℝ → ℝ} (hU : ∀ s, 0 < s → w.pot s = U s)
    (hc : ContinuousOn U (Ioi 0)) (h0 : Tendsto U (𝓝[>] 0) atTop) :
    ∃ w₀ : ℝ, 0 < w₀ ∧ ∀ s, 0 < s → s ≤ 81 / 100 → w₀ ≤ U s - w.H Q s := by
  have hH := continuous_H F w
  obtain ⟨B, hB⟩ : ∃ B : ℝ, ∀ s ∈ Icc (0 : ℝ) 1, w.H Q s ≤ B := by
    obtain ⟨B, hB⟩ := isCompact_Icc.bddAbove_image
      (hH.mono (fun s (hs : s ∈ Icc (0 : ℝ) 1) => hs.1))
    exact ⟨B, fun s hs => hB (mem_image_of_mem _ hs)⟩
  have h1 := h0.eventually_ge_atTop (B + 1)
  rw [eventually_iff, mem_nhdsGT_iff_exists_Ioo_subset] at h1
  obtain ⟨ε, hε, h1⟩ := h1
  have hε0 : (0 : ℝ) < ε := hε
  set K := Icc (min (ε / 2) (81 / 100)) (81 / 100 : ℝ) with hK
  have hl : 0 < min (ε / 2) (81 / 100 : ℝ) := lt_min (by linarith) (by norm_num)
  have hKne : K.Nonempty := ⟨81 / 100, min_le_right _ _, le_rfl⟩
  have hKs : K ⊆ Ioi 0 := fun s hs => hl.trans_le hs.1
  obtain ⟨s0, hs0, hmin⟩ := (isCompact_Icc : IsCompact K).exists_isMinOn hKne
    ((hc.mono hKs).sub (hH.mono fun s hs => le_of_lt (mem_Ioi.mp (hKs hs))))
  have hp0 : 0 < s0 := hKs hs0
  have hpos : 0 < U s0 - w.H Q s0 := by
    rw [← hU s0 hp0]
    refine sub_pos.mpr (lt_of_le_of_ne (w.H_le F hp0) fun he => ?_)
    obtain ⟨n, hn⟩ := w.H_eq F hp0 he
    have h3 : (1 : ℝ) ≤ n.val := by exact_mod_cast n.2.1
    linarith [hs0.2]
  refine ⟨min 1 (U s0 - w.H Q s0), lt_min one_pos hpos, fun s hs hs1 => ?_⟩
  by_cases h3 : s < ε
  · have h4 : B + 1 ≤ U s := h1 ⟨hs, h3⟩
    have h5 := hB s ⟨hs.le, by linarith⟩
    exact (min_le_left _ _).trans (by linarith)
  · refine (min_le_right _ _).trans (hmin ⟨?_, hs1⟩)
    exact (min_le_left _ _).trans (by linarith [not_lt.mp h3])

end family

/-! ### Operations -/

namespace Prof

variable {U U₁ : ℝ → ℝ}

/-- Positive multiples. -/
noncomputable def smul (P : Prof U) (t : ℝ) (ht : 0 < t) : Prof (fun s => t * U s) where
  f s := t * P.f s
  g y := t * P.g y
  rad := P.rad.smul t
  g_nonneg y hy := mul_nonneg ht.le (P.g_nonneg y hy)
  g_decay := by
    obtain ⟨C, c, hc, h⟩ := P.g_decay
    exact ⟨t * C, c, hc, fun y hy => by
      rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (h y hy) ht.le⟩
  g_node n := by rw [P.g_node, mul_zero]
  le s hs := mul_le_mul_of_nonneg_left (P.le s hs) ht.le
  touch n := by rw [P.touch]
  gap := by
    obtain ⟨C, c, hc, h⟩ := P.gap
    exact ⟨t * C, c, hc, fun s hs => by
      rw [mul_assoc, ← mul_sub]; exact mul_le_mul_of_nonneg_left (h s hs) ht.le⟩

lemma exp_two {C₁ c₁ C₂ c₂ : ℝ} (h₁ : 0 < c₁) (h₂ : 0 < c₂) : ∃ C c : ℝ, 0 < c ∧
    ∀ s : ℝ, 0 ≤ s → C₁ * Real.exp (-c₁ * s) + C₂ * Real.exp (-c₂ * s) ≤ C * Real.exp (-c * s) := by
  refine ⟨|C₁| + |C₂|, min c₁ c₂, lt_min h₁ h₂, fun s hs => ?_⟩
  have e1 : Real.exp (-c₁ * s) ≤ Real.exp (-min c₁ c₂ * s) :=
    Real.exp_le_exp.mpr (by nlinarith [min_le_left c₁ c₂])
  have e2 : Real.exp (-c₂ * s) ≤ Real.exp (-min c₁ c₂ * s) :=
    Real.exp_le_exp.mpr (by nlinarith [min_le_right c₁ c₂])
  rw [add_mul]
  exact add_le_add (mul_le_mul (le_abs_self _) e1 (Real.exp_pos _).le (abs_nonneg _))
    (mul_le_mul (le_abs_self _) e2 (Real.exp_pos _).le (abs_nonneg _))

/-- Sums. -/
noncomputable def add (P : Prof U) (P₁ : Prof U₁) : Prof (fun s => U s + U₁ s) where
  f s := P.f s + P₁.f s
  g y := P.g y + P₁.g y
  rad := P.rad.add P₁.rad
  g_nonneg y hy := add_nonneg (P.g_nonneg y hy) (P₁.g_nonneg y hy)
  g_decay := by
    obtain ⟨C, c, hc, h⟩ := P.g_decay
    obtain ⟨C₁, c₁, hc₁, h₁⟩ := P₁.g_decay
    obtain ⟨C₂, c₂, hc₂, h₂⟩ := exp_two (C₁ := C) (C₂ := C₁) hc hc₁
    exact ⟨C₂, c₂, hc₂, fun y hy => (add_le_add (h y hy) (h₁ y hy)).trans (h₂ y hy)⟩
  g_node n := by rw [P.g_node, P₁.g_node, add_zero]
  le s hs := add_le_add (P.le s hs) (P₁.le s hs)
  touch n := by rw [P.touch, P₁.touch]
  gap := by
    obtain ⟨C, c, hc, h⟩ := P.gap
    obtain ⟨C₁, c₁, hc₁, h₁⟩ := P₁.gap
    obtain ⟨C₂, c₂, hc₂, h₂⟩ := exp_two (C₁ := C) (C₂ := C₁) hc hc₁
    refine ⟨C₂, c₂, hc₂, fun s hs => le_trans (le_of_eq ?_)
      ((add_le_add (h s hs) (h₁ s hs)).trans (h₂ s (by linarith)))⟩
    ring

lemma Strict.smul {P : Prof U} (h : P.Strict) (t : ℝ) (ht : 0 < t) : (P.smul t ht).Strict where
  low := by
    obtain ⟨w, hw, h1⟩ := h.low
    exact ⟨t * w, by positivity, fun s hs hs1 => by
      change _ ≤ t * U s - t * P.f s
      rw [← mul_sub]; exact mul_le_mul_of_nonneg_left (h1 s hs hs1) ht.le⟩
  quad := by
    obtain ⟨c, hc, h1⟩ := h.quad
    exact ⟨t * c, by positivity, fun s hs => by
      change _ ≤ t * U s - t * P.f s
      rw [← mul_sub, mul_assoc]; exact mul_le_mul_of_nonneg_left (h1 s hs) ht.le⟩

lemma Strict.add {P : Prof U} (h : P.Strict) (P₁ : Prof U₁) : (P.add P₁).Strict where
  low := by
    obtain ⟨w, hw, h1⟩ := h.low
    refine ⟨w, hw, fun s hs hs1 => ?_⟩
    change _ ≤ U s + U₁ s - (P.f s + P₁.f s)
    linarith [h1 s hs hs1, P₁.le s hs]
  quad := by
    obtain ⟨c, hc, h1⟩ := h.quad
    refine ⟨c, hc, fun s hs => ?_⟩
    change _ ≤ U s + U₁ s - (P.f s + P₁.f s)
    linarith [h1 s hs, P₁.le s (by linarith [(abs_le.mp hs).1])]

end Prof

/-! ### Existence -/

lemma PowPair.continuousOn_v (L : PowPair) : ContinuousOn L.v (Ioi 0) := by
  have h : ∀ r : ℝ, ContinuousOn (fun u : ℝ => u ^ r) (Ioi 0) := fun r u hu =>
    (Real.continuousAt_rpow_const u r (Or.inl (ne_of_gt hu))).continuousWithinAt
  exact (continuousOn_const.mul (h _)).sub (continuousOn_const.mul (h _))

lemma PowPair.tendsto_v (L : PowPair) : Tendsto L.v (𝓝[>] 0) atTop := by
  have h1 : Tendsto (fun s : ℝ => s ^ (-L.q)) (𝓝[>] 0) atTop :=
    tendsto_rpow_neg_nhdsGT_zero (by linarith [L.q0])
  have h2 : Tendsto (fun s : ℝ => L.A * s ^ (-(L.p - L.q)) - L.B) (𝓝[>] 0) atTop :=
    tendsto_atTop_add_const_right _ _
      ((tendsto_rpow_neg_nhdsGT_zero (by linarith [L.hpq])).const_mul_atTop L.hA)
  refine (h2.atTop_mul_atTop₀ h1).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s hs
  have hs0 : 0 < s := hs
  have e : s ^ (-L.p) = s ^ (-(L.p - L.q)) * s ^ (-L.q) := by
    rw [← Real.rpow_add hs0]; congr 1; ring
  unfold PowPair.v
  rw [e]; ring

/-- The profile for `A s^{-p} - B s^{-q}` with a stationary lattice; its transform vanishes at the
origin. -/
theorem exists_prof (L : PowPair) : ∃ P : Prof L.v, P.Strict ∧ P.g 0 = 0 := by
  obtain ⟨P, Q, C, F⟩ := exists_isFam
  refine ⟨mixProf F L.weight fun s hs => L.weight_pot hs, ⟨?_, ?_⟩, ?_⟩
  · exact mix_low F L.weight (fun s hs => L.weight_pot hs) (PowPair.continuousOn_v L)
      (PowPair.tendsto_v L)
  · obtain ⟨c, hc, h⟩ := mix_quad F L.weight
    refine ⟨c, hc, fun s hs => ?_⟩
    have := h s hs
    rwa [L.weight_pot (by linarith [(abs_le.mp hs).1])] at this
  · exact (L.weight.G_zero F).trans L.weight_W

/-- The profile for a pure power. -/
theorem exists_pureProf {q : ℝ} (hq : 1 < q) : Nonempty (Prof fun s => s ^ (-q)) := by
  obtain ⟨P, Q, C, F⟩ := exists_isFam
  exact ⟨mixProf F (pureWeight q hq) fun s hs => pure_pot hq hs⟩

end LJ.Low
