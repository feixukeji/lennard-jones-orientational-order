import LJ.Split
import LJ.AuxData
import OAI.Analysis.PlanarPacking.ExactPair
import OAI.Analysis.PlanarPacking.KernelDerivative

/-!
# The interpolation construction and the numerical certificate

The cardinal family, its Fourier kernel `K` and the jet operator `S` on `ℓ¹` are those of
`OAI/Analysis/PlanarPacking`.  Here they are applied to the Lennard-Jones targets.

`Certificate` consists of the two statements that require numerical verification: invertibility
of the interpolation operator, and the sign conditions for the exact solution.
`auxData_explicit` derives everything else.
-/

open MeasureTheory Set
open scoped Real FourierTransform

namespace LJ

open OAI.SharpPlanar (b b_pos b_sq h h_pos B B_pos Node X residues CardinalData cardinal cardinalSeries
  K S Scoords positiveData Q Q_pos D)

section Generic

variable [Pot]

/-! ### The two columns -/

/-- Column 1: `C = -1/2`; for `(12,6)`, `c₀ = 19/10`, `d₀ = 8`. -/
noncomputable def data1 (x : X) : CardinalData := ⟨-1/2, Pot.c₁, Pot.d₁, x⟩
/-- Column 2: `C = 1/2`; for `(12,6)`, `c₀ = 4`, `d₀ = -39/10`. -/
noncomputable def data2 (x : X) : CardinalData := ⟨1/2, Pot.c₂, Pot.d₂, x⟩

/-- The extra coordinates alone. -/
noncomputable def extras (p : CardinalData) : CardinalData := ⟨p.C, p.c₀, p.d₀, 0⟩

/-- `H = p_{a} + K p_{a'}`. -/
noncomputable def Hf (p q : CardinalData) (s : ℝ) : ℝ := cardinal p s + K q 0 s

noncomputable def Hf' (p q : CardinalData) (s : ℝ) : ℝ := cardinalSeries p 1 s + K q 1 s

omit [Pot] in
lemma hasDerivAt_Hf (p q : CardinalData) (s : ℝ) : HasDerivAt (Hf p q) (Hf' p q s) s :=
  (OAI.SharpPlanar.cardinal_hasDerivAt p s).add (OAI.SharpPlanar.K_hasDerivAt q 0 s)

/-! ### Targets -/

/-- `T₁(s) = e^{πθs} V_S(s)`. -/
noncomputable def T1 (s : ℝ) : ℝ := Real.exp (π * h * s) * VS s

noncomputable def T1' (s : ℝ) : ℝ :=
  Real.exp (π * h * s) * (π * h) * VS s + Real.exp (π * h * s) * (W' s - VL' s)

/-- `T₂(y) = -e^{πθy} V̂_L(y)`. -/
noncomputable def T2 (y : ℝ) : ℝ := -(Real.exp (π * h * y) * VLhat y)

noncomputable def T2' (y : ℝ) : ℝ :=
  -(Real.exp (π * h * y) * (π * h) * VLhat y + Real.exp (π * h * y) * VLhat' y)

/-! ### Jets and the interpolation system -/

/-- The jet projection `J` at the positive nodes. -/
noncomputable def jet (u0 u1 : ℝ → ℝ) (ni : Node × Bool) : ℝ :=
  if ni.2 then (u1 ni.1.val - D ni.1.val * u0 ni.1.val) / Q ni.1.val
  else u0 ni.1.val / Q ni.1.val

omit [Pot] in
lemma node_exp_summable {c : ℝ} (hc : 0 < c) :
    Summable (fun ni : Node × Bool => Real.exp (-c * (ni.1.val : ℝ))) := by
  have hn : Summable (fun n : ℕ => Real.exp (-c * (n : ℝ))) := by
    have he : Real.exp (-c) < 1 := by rw [Real.exp_lt_one_iff]; linarith
    have h := summable_geometric_of_lt_one (Real.exp_pos (-c)).le he
    simpa only [← Real.exp_nat_mul, mul_comm] using h
  have h1 : Summable (fun n : Node => Real.exp (-c * (n.val : ℝ))) :=
    hn.comp_injective (i := fun n : Node => n.val) Subtype.val_injective
  refine (summable_prod_of_nonneg (fun _ => (Real.exp_pos _).le)).mpr ⟨fun _ => Summable.of_finite, ?_⟩
  simpa only [tsum_bool] using h1.add h1

lemma memℓp_jet {u0 u1 : ℝ → ℝ} {A c : ℝ} (hc : 0 < c) (hA : 0 ≤ A)
    (h0 : ∀ n : Node, |u0 n.val| ≤ A * Real.exp (-c * (n.val : ℝ)))
    (h1 : ∀ n : Node, |u1 n.val| ≤ A * Real.exp (-c * (n.val : ℝ))) :
    Memℓp (jet u0 u1) 1 := by
  apply memℓp_gen
  simp only [ENNReal.toReal_one, Real.rpow_one, Real.norm_eq_abs]
  refine Summable.of_nonneg_of_le (fun _ => abs_nonneg _) (fun ni => ?_)
    ((node_exp_summable hc).mul_left (OAI.SharpPlanar.allNodeWeight * (2 * A)))
  obtain ⟨n, i⟩ := ni
  have hq := Q_pos n.val
  have hw := OAI.SharpPlanar.nodeWeight_le n
  have hw0 := (OAI.SharpPlanar.nodeWeight_pos n.val).le
  have he := (Real.exp_pos (-c * (n.val : ℝ))).le
  have hkey : |jet u0 u1 (n, i)| ≤ OAI.SharpPlanar.nodeWeight n.val * (|u0 n.val| + |u1 n.val|) := by
    unfold jet OAI.SharpPlanar.nodeWeight
    have hD := abs_nonneg (D n.val)
    have a0 := abs_nonneg (u0 n.val)
    have a1 := abs_nonneg (u1 n.val)
    have hrw : (1 + |D n.val|) / Q n.val * (|u0 n.val| + |u1 n.val|) =
        ((1 + |D n.val|) * (|u0 n.val| + |u1 n.val|)) / Q n.val := by ring
    rw [hrw]
    cases i
    · simp only [Bool.false_eq_true, if_false]
      rw [abs_div, abs_of_pos hq]
      refine div_le_div_of_nonneg_right ?_ hq.le
      nlinarith [mul_nonneg hD a0, mul_nonneg hD a1]
    · simp only [if_true]
      rw [abs_div, abs_of_pos hq]
      refine div_le_div_of_nonneg_right ?_ hq.le
      refine (abs_sub _ _).trans ?_
      rw [abs_mul]
      nlinarith [mul_nonneg hD a1]
  refine hkey.trans ?_
  calc OAI.SharpPlanar.nodeWeight n.val * (|u0 n.val| + |u1 n.val|)
      ≤ OAI.SharpPlanar.allNodeWeight *
          (A * Real.exp (-c * (n.val : ℝ)) + A * Real.exp (-c * (n.val : ℝ))) :=
        mul_le_mul hw (add_le_add (h0 n) (h1 n)) (by positivity) OAI.SharpPlanar.allNodeWeight_nonneg
    _ = OAI.SharpPlanar.allNodeWeight * (2 * A) * Real.exp (-c * (n.val : ℝ)) := by ring

/-- The interpolation operator `L(x₁, x₂) = (x₁ - S x₂, x₂ - S x₁)`. -/
noncomputable def sys (x : X × X) : X × X := (x.1 - S x.2, x.2 - S x.1)

omit [Pot] in
lemma Q_D_split (p : CardinalData) (ell : ℕ) (s : ℝ) :
    K p ell s = K (positiveData p.x) ell s + K (extras p) ell s := by
  have hd : ∀ j t, OAI.SharpPlanar.density p j t =
      OAI.SharpPlanar.density (positiveData p.x) j t + OAI.SharpPlanar.density (extras p) j t := by
    intro j t
    simp only [OAI.SharpPlanar.density, positiveData, extras, lp.coeFn_zero, Pi.zero_apply,
      Complex.ofReal_zero, zero_mul, add_zero, tsum_zero, zero_add]
    ring
  have hi : ∀ j ∈ Finset.range 6,
      (∫ t in (j:ℝ)/6..((j:ℝ)+1)/6, OAI.SharpPlanar.density p j t * OAI.SharpPlanar.kernelMoment ell s t) =
      (∫ t in (j:ℝ)/6..((j:ℝ)+1)/6,
        OAI.SharpPlanar.density (positiveData p.x) j t * OAI.SharpPlanar.kernelMoment ell s t) +
      ∫ t in (j:ℝ)/6..((j:ℝ)+1)/6,
        OAI.SharpPlanar.density (extras p) j t * OAI.SharpPlanar.kernelMoment ell s t := by
    intro j hj
    rw [← intervalIntegral.integral_add
      (OAI.SharpPlanar.piece_integrable _ ell j (Finset.mem_range.mp hj) s)
      (OAI.SharpPlanar.piece_integrable _ ell j (Finset.mem_range.mp hj) s)]
    refine intervalIntegral.integral_congr (fun t _ => ?_)
    simp only [hd j t, add_mul]
  unfold K
  rw [← Complex.add_re, Finset.sum_congr rfl hi, Finset.sum_add_distrib]
  congr 1
  simp only [positiveData, extras, Complex.ofReal_zero, zero_mul, zero_add]
  ring

/-! ### Bounds -/

omit [Pot] in
lemma abs_Pmoment_le (ell : ℕ) (s : ℝ) : |OAI.SharpPlanar.Pmoment ell s| ≤ 25 * π ^ ell := by
  have hπ : (1 : ℝ) ≤ π ^ ell := one_le_pow₀ (by linarith [Real.pi_gt_three])
  unfold OAI.SharpPlanar.Pmoment
  refine (Complex.abs_re_le_norm _).trans ((norm_add_le _ _).trans ?_)
  have h0 : ‖OAI.SharpPlanar.Pcoeff 0 * (0 : ℂ) ^ ell‖ ≤ 5 * π ^ ell := by
    rw [norm_mul, OAI.SharpPlanar.Pcoeff_norm, norm_pow, norm_zero]
    have : (0 : ℝ) ^ ell ≤ π ^ ell := by
      exact pow_le_pow_left₀ le_rfl Real.pi_pos.le ell
    exact mul_le_mul_of_nonneg_left this (by norm_num [OAI.SharpPlanar.coeffMass])
  have h1 : ‖∑ j ∈ Finset.Icc (1 : ℕ) 6,
      2 * OAI.SharpPlanar.Pcoeff j * (Complex.I * π * ((j : ℝ) / 6 : ℝ)) ^ ell *
        Complex.exp (Complex.I * π * ((j : ℝ) / 6 : ℝ) * s)‖ ≤ 20 * π ^ ell := by
    refine (norm_sum_le _ _).trans ?_
    have hj : ∀ j ∈ Finset.Icc (1 : ℕ) 6,
        ‖2 * OAI.SharpPlanar.Pcoeff j * (Complex.I * π * ((j : ℝ) / 6 : ℝ)) ^ ell *
          Complex.exp (Complex.I * π * ((j : ℝ) / 6 : ℝ) * s)‖ ≤
          2 * ‖OAI.SharpPlanar.Pcoeff j‖ * π ^ ell := by
      intro j hj
      have ht : (j : ℝ) / 6 ∈ Icc (0 : ℝ) 1 := by
        have : (j : ℝ) ≤ 6 := by exact_mod_cast (Finset.mem_Icc.mp hj).2
        constructor
        · positivity
        · linarith
      have hr := OAI.SharpPlanar.realSpectral_norm ell ht s
      rw [mul_assoc, norm_mul, norm_mul, Complex.norm_ofNat]
      exact mul_le_mul_of_nonneg_left hr (by positivity)
    refine (Finset.sum_le_sum hj).trans (le_of_eq ?_)
    rw [← Finset.sum_mul, ← Finset.mul_sum, OAI.SharpPlanar.positive_coeff_mass]
    ring
  linarith

lemma bound_cardinalSeries (p : CardinalData) (ell : ℕ) :
    ∃ M, ∀ s, |cardinalSeries p ell s| ≤ M := by
  refine ⟨|p.C| * (25 * π ^ ell) + |p.c₀| * (OAI.SharpPlanar.densityBound * π ^ ell) +
    |p.d₀| * (OAI.SharpPlanar.densityBound * π ^ ell) +
    ∑' n : Node, (OAI.SharpPlanar.densityBound * π ^ ell) * (|p.x (n, false)| + |p.x (n, true)|),
    fun s => ?_⟩
  unfold cardinalSeries
  have hsum := OAI.SharpPlanar.cardinalSeries_summable p ell s
  have hmaj := (OAI.SharpPlanar.X_summable_pairs p.x).mul_left (OAI.SharpPlanar.densityBound * π ^ ell)
  have ht : |∑' n : Node, (p.x (n, false) * OAI.SharpPlanar.basisMoment false n.val ell s +
      p.x (n, true) * OAI.SharpPlanar.basisMoment true n.val ell s)| ≤
      ∑' n : Node, (OAI.SharpPlanar.densityBound * π ^ ell) * (|p.x (n, false)| + |p.x (n, true)|) := by
    rw [← Real.norm_eq_abs]
    exact (norm_tsum_le_tsum_norm hsum.norm).trans
      (hsum.norm.tsum_le_tsum (OAI.SharpPlanar.cardinalSeries_summand_bound p ell s) hmaj)
  refine (abs_add_le _ _).trans (add_le_add ?_ ht)
  refine (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add ?_ ?_)) ?_)
  · rw [abs_mul]; exact mul_le_mul_of_nonneg_left (abs_Pmoment_le ell s) (abs_nonneg _)
  · rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (OAI.SharpPlanar.basisMoment_bound _ _ _ _) (abs_nonneg _)
  · rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (OAI.SharpPlanar.basisMoment_bound _ _ _ _) (abs_nonneg _)

omit [Pot] in
lemma bound_K (p : CardinalData) (ell : ℕ) :
    ∃ M, 0 ≤ M ∧ ∀ s, 0 ≤ s → |K p ell s| ≤ M * Real.exp (-OAI.SharpPlanar.kappa * s) := by
  refine ⟨(25 * |p.C| + OAI.SharpPlanar.densityBound * (|p.c₀| + |p.d₀| + ‖p.x‖)) *
    ((1 / (b * h)) * (π * (B / h + h)) ^ ell), ?_, fun s hs => ?_⟩
  · have h1 := OAI.SharpPlanar.densityBound_nonneg
    have h2 := b_pos
    have h3 := h_pos
    have h4 := B_pos
    positivity
  · refine (OAI.SharpPlanar.K_bound p ell hs).trans (le_of_eq ?_)
    unfold OAI.SharpPlanar.kernelEnvelope
    ring

lemma bound_Hf (p q : CardinalData) :
    ∃ M, 0 ≤ M ∧ ∀ s, 0 ≤ s → |Hf p q s| ≤ M ∧ |Hf' p q s| ≤ M := by
  obtain ⟨A0, hA0⟩ := bound_cardinalSeries p 0
  obtain ⟨A1, hA1⟩ := bound_cardinalSeries p 1
  obtain ⟨B0, hB0p, hB0⟩ := bound_K q 0
  obtain ⟨B1, hB1p, hB1⟩ := bound_K q 1
  have hA0p : 0 ≤ A0 := (abs_nonneg _).trans (hA0 0)
  have hA1p : 0 ≤ A1 := (abs_nonneg _).trans (hA1 0)
  refine ⟨A0 + A1 + B0 + B1, by positivity, fun s hs => ?_⟩
  have he : Real.exp (-OAI.SharpPlanar.kappa * s) ≤ 1 := by
    rw [Real.exp_le_one_iff, neg_mul]
    exact neg_nonpos.mpr (mul_nonneg OAI.SharpPlanar.kappa_pos.le hs)
  have k0 := (hB0 s hs).trans (mul_le_of_le_one_right hB0p he)
  have k1 := (hB1 s hs).trans (mul_le_of_le_one_right hB1p he)
  constructor
  · unfold Hf
    rw [OAI.SharpPlanar.cardinal_eq_cardinalSeries]
    refine (abs_add_le _ _).trans ?_
    linarith [hA0 s]
  · unfold Hf'
    refine (abs_add_le _ _).trans ?_
    linarith [hA1 s]

omit [Pot] in
lemma exp_le_decay {c : ℝ} (hc : 0 < c) (k : ℕ) :
    ∃ C, 0 ≤ C ∧ ∀ s, 0 ≤ s → Real.exp (-c * s) ≤ C / (1 + s) ^ k := by
  refine ⟨(k.factorial : ℝ) * Real.exp c / c ^ k, by positivity, fun s hs => ?_⟩
  have h1 := Real.pow_div_factorial_le_exp (c * (1 + s)) (mul_nonneg hc.le (by linarith)) k
  rw [div_le_iff₀ (by positivity : (0 : ℝ) < (k.factorial : ℝ)), mul_pow] at h1
  have h2 : Real.exp (c * (1 + s)) = Real.exp c * Real.exp (c * s) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [h2] at h1
  rw [le_div_iff₀ (by positivity), le_div_iff₀ (by positivity)]
  have h3 : Real.exp (-c * s) * Real.exp (c * s) = 1 := by
    rw [← Real.exp_add, show -c * s + c * s = 0 by ring, Real.exp_zero]
  have h4 := mul_le_mul_of_nonneg_left h1 (Real.exp_pos (-c * s)).le
  have h5 : Real.exp (-c * s) * (Real.exp c * Real.exp (c * s) * (k.factorial : ℝ)) =
      (k.factorial : ℝ) * Real.exp c := by
    linear_combination (Real.exp c * (k.factorial : ℝ)) * h3
  rw [h5] at h4
  calc Real.exp (-c * s) * (1 + s) ^ k * c ^ k
      = Real.exp (-c * s) * (c ^ k * (1 + s) ^ k) := by ring
    _ ≤ (k.factorial : ℝ) * Real.exp c := h4

/-! ### Profiles and radial pairs -/

/-- `ε V_L + e^{-πθs} H`. -/
noncomputable def prof (ε : ℝ) (p q : CardinalData) (s : ℝ) : ℝ :=
  ε * VL s + Real.exp (-(π * h) * s) * Hf p q s

noncomputable def prof' (ε : ℝ) (p q : CardinalData) (s : ℝ) : ℝ :=
  ε * VL' s + (Real.exp (-(π * h) * s) * (-(π * h)) * Hf p q s +
    Real.exp (-(π * h) * s) * Hf' p q s)

noncomputable def dprof (ε : ℝ) (p q : CardinalData) (y : ℝ) : ℝ :=
  ε * VLhat y + Real.exp (-(π * h) * y) * Hf q p y

noncomputable def dprof' (ε : ℝ) (p q : CardinalData) (y : ℝ) : ℝ :=
  ε * VLhat' y + (Real.exp (-(π * h) * y) * (-(π * h)) * Hf q p y +
    Real.exp (-(π * h) * y) * Hf' q p y)

omit [Pot] in
lemma hasDerivAt_exp_lin (c s : ℝ) :
    HasDerivAt (fun s => Real.exp (c * s)) (Real.exp (c * s) * c) s := by
  have := ((hasDerivAt_id s).const_mul c).exp
  simpa using this

lemma hasDerivAt_prof (ε : ℝ) (p q : CardinalData) (s : ℝ) :
    HasDerivAt (prof ε p q) (prof' ε p q s) s :=
  ((hasDerivAt_VL s).const_mul ε).add ((hasDerivAt_exp_lin _ s).mul (hasDerivAt_Hf p q s))

lemma hasDerivAt_dprof (ε : ℝ) (p q : CardinalData) {y : ℝ} (hy : 0 < y) :
    HasDerivAt (dprof ε p q) (dprof' ε p q y) y :=
  ((hasDerivAt_VLhat hy).const_mul ε).add ((hasDerivAt_exp_lin _ y).mul (hasDerivAt_Hf q p y))

omit [Pot] in
lemma pi_h_pos : 0 < π * h := mul_pos Real.pi_pos h_pos

lemma bound_damped (p q : CardinalData) (k : ℕ) :
    ∃ C, 0 ≤ C ∧ ∀ s, 0 ≤ s →
      |Real.exp (-(π * h) * s) * Hf p q s| ≤ C / (1 + s) ^ k ∧
      |Real.exp (-(π * h) * s) * (-(π * h)) * Hf p q s +
        Real.exp (-(π * h) * s) * Hf' p q s| ≤ C / (1 + s) ^ k := by
  obtain ⟨M, hM, hH⟩ := bound_Hf p q
  obtain ⟨E, hE, he⟩ := exp_le_decay pi_h_pos k
  have hπh := pi_h_pos
  refine ⟨E * M * (π * h + 1), by positivity, fun s hs => ?_⟩
  have h1 := hH s hs
  have h2 := he s hs
  have hep := Real.exp_pos (-(π * h) * s)
  have hEk : 0 ≤ E / (1 + s) ^ k := hep.le.trans h2
  have heq : E * M * (π * h + 1) / (1 + s) ^ k = E / (1 + s) ^ k * (M * (π * h + 1)) := by ring
  rw [heq]
  constructor
  · rw [abs_mul, abs_of_pos hep]
    refine mul_le_mul h2 (h1.1.trans ?_) (abs_nonneg _) hEk
    exact le_mul_of_one_le_right hM (by linarith)
  · have h3 : Real.exp (-(π * h) * s) * (-(π * h)) * Hf p q s +
        Real.exp (-(π * h) * s) * Hf' p q s =
        Real.exp (-(π * h) * s) * (-(π * h) * Hf p q s + Hf' p q s) := by ring
    rw [h3, abs_mul, abs_of_pos hep]
    refine mul_le_mul h2 ?_ (abs_nonneg _) hEk
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_neg, abs_of_pos hπh]
    nlinarith [h1.1, h1.2]

lemma bound_of_exp {f : ℝ → ℝ} {A c : ℝ} (hc : 0 < c) (hA : 0 ≤ A) (k : ℕ)
    (hf : ∀ y, 0 ≤ y → |f y| ≤ A * Real.exp (-c * y)) :
    ∃ C, 0 ≤ C ∧ ∀ y, 0 ≤ y → |f y| ≤ C / (1 + y) ^ k := by
  obtain ⟨E, hE, he⟩ := exp_le_decay hc k
  refine ⟨A * E, mul_nonneg hA hE, fun y hy => (hf y hy).trans ?_⟩
  rw [mul_div_assoc]
  exact mul_le_mul_of_nonneg_left (he y hy) hA

lemma bound_VLhat :
    ∃ A, 0 ≤ A ∧ ∀ y, 0 ≤ y → |VLhat y| ≤ A * Real.exp (-kappa * y) ∧
      |VLhat' y| ≤ A * Real.exp (-kappa * y) := by
  have hk := kappa_pos
  have hK := Kw_nonneg
  have ht := tau0_pos
  refine ⟨kappa * Kw * tau0 * tau0 + kappa ^ 3 * Kw * tau0, by positivity, fun y hy => ?_⟩
  have he := (Real.exp_pos (-kappa * y)).le
  have hneg : -(kappa * y) = -kappa * y := by ring
  have a1 : 0 ≤ kappa * Kw * tau0 * tau0 := by positivity
  have a2 : 0 ≤ kappa ^ 3 * Kw * tau0 := by positivity
  constructor
  · refine (abs_VLhat_le hy).trans ?_
    rw [hneg]
    nlinarith [mul_nonneg a2 he]
  · refine (abs_VLhat'_le hy).trans ?_
    rw [hneg]
    nlinarith [mul_nonneg a1 he]

omit [Pot] in
lemma combine_bound {a c A C D s : ℝ} {k : ℕ} (hs : 0 ≤ s) (ha : |a| ≤ A / (1 + s) ^ k)
    (hc : |c| ≤ C / (1 + s) ^ k) (ε : ℝ) (hD : |ε| * A + C ≤ D) :
    |ε * a + c| ≤ D / (1 + s) ^ k := by
  have h1 : (0 : ℝ) < (1 + s) ^ k := by positivity
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul]
  have h2 : |ε| * |a| + |c| ≤ (|ε| * A + C) / (1 + s) ^ k := by
    rw [add_div, mul_div_assoc]
    exact add_le_add (mul_le_mul_of_nonneg_left ha (abs_nonneg _)) hc
  exact h2.trans (div_le_div_of_nonneg_right hD h1.le)

lemma prof_bounds (ε : ℝ) (p q : CardinalData) :
    ∃ C, (∀ s, 0 ≤ s → |prof ε p q s| ≤ C / (1 + s) ^ 3) ∧
      (∀ s, 0 ≤ s → |prof' ε p q s| ≤ C / (1 + s) ^ 4) ∧
      (∀ y, 0 ≤ y → |dprof ε p q y| ≤ C / (1 + y) ^ 3) ∧
      (∀ y, 0 < y → |dprof' ε p q y| ≤ C / (1 + y) ^ 4) := by
  obtain ⟨V0, hV0p, hV0⟩ := decay_VL
  obtain ⟨V1, hV1p, hV1⟩ := decay_VL'
  obtain ⟨A, hA, hVh⟩ := bound_VLhat
  obtain ⟨W0, hW0p, hW0⟩ := bound_of_exp (f := VLhat) kappa_pos hA 3 (fun y hy => (hVh y hy).1)
  obtain ⟨W1, hW1p, hW1⟩ := bound_of_exp (f := VLhat') kappa_pos hA 4 (fun y hy => (hVh y hy).2)
  obtain ⟨E0, hE0p, hE0⟩ := bound_damped p q 3
  obtain ⟨E1, hE1p, hE1⟩ := bound_damped p q 4
  obtain ⟨F0, hF0p, hF0⟩ := bound_damped q p 3
  obtain ⟨F1, hF1p, hF1⟩ := bound_damped q p 4
  have hε := abs_nonneg ε
  have n0 : 0 ≤ |ε| * V0 + E0 := by positivity
  have n1 : 0 ≤ |ε| * V1 + E1 := by positivity
  have n2 : 0 ≤ |ε| * W0 + F0 := by positivity
  have n3 : 0 ≤ |ε| * W1 + F1 := by positivity
  set D := (|ε| * V0 + E0) + (|ε| * V1 + E1) + (|ε| * W0 + F0) + (|ε| * W1 + F1) with hD
  refine ⟨D, fun s hs => ?_, fun s hs => ?_, fun y hy => ?_, fun y hy => ?_⟩
  · exact combine_bound hs (hV0 s hs) (hE0 s hs).1 ε (by rw [hD]; linarith)
  · exact combine_bound hs (hV1 s hs) (hE1 s hs).2 ε (by rw [hD]; linarith)
  · exact combine_bound hy (hW0 y hy) (hF0 y hy).1 ε (by rw [hD]; linarith)
  · exact combine_bound hy.le (hW1 y hy.le) (hF1 y hy.le).2 ε (by rw [hD]; linarith)

lemma integrable_VL_radial : Integrable (fun x : Plane => (VL (b * ‖x‖ ^ 2) : ℂ)) := by
  obtain ⟨D, hD, hb⟩ := decay_VL
  refine RadialPair.integrable_of_quadDecay ?_ (RadialPair.quad_of_bound hD hb)
  exact (Complex.continuous_ofReal.comp (continuous_VL.comp (by fun_prop))).aestronglyMeasurable

lemma prof_fourier (ε : ℝ) (p q : CardinalData) (ξ : Plane) :
    𝓕 (fun x : Plane => (prof ε p q (b * ‖x‖ ^ 2) : ℂ)) ξ = (dprof ε p q (b * ‖ξ‖ ^ 2) : ℂ) := by
  have he : ∀ (p q : CardinalData) (x : Plane),
      Real.exp (-(π * h) * (b * ‖x‖ ^ 2)) * Hf p q (b * ‖x‖ ^ 2) =
        OAI.SharpPlanar.pairLeft p q x := by
    intro p q x
    rw [OAI.SharpPlanar.pairLeft_apply]
    unfold Hf
    congr 2
    ring
  have hf : (fun x : Plane => (prof ε p q (b * ‖x‖ ^ 2) : ℂ)) =
      fun x : Plane => (ε : ℂ) * (VL (b * ‖x‖ ^ 2) : ℂ) + (OAI.SharpPlanar.pairLeft p q x : ℂ) := by
    funext x
    rw [prof, he p q x]
    push_cast
    ring
  have hi1 : Integrable (fun x : Plane => (ε : ℂ) * (VL (b * ‖x‖ ^ 2) : ℂ)) :=
    integrable_VL_radial.const_mul _
  have hi2 : Integrable (fun x : Plane => (OAI.SharpPlanar.pairLeft p q x : ℂ)) :=
    Complex.ofRealCLM.integrable_comp ((OAI.SharpPlanar.pairLeft p q).integrable (μ := volume))
  rw [hf, OAI.SharpPlanar.fourier_add_integrable hi1 hi2, OAI.SharpPlanar.pair_fourier]
  have h1 : 𝓕 (fun x : Plane => (ε : ℂ) * (VL (b * ‖x‖ ^ 2) : ℂ)) ξ =
      (ε : ℂ) * 𝓕 (fun x : Plane => (VL (b * ‖x‖ ^ 2) : ℂ)) ξ := by
    rw [Real.fourier_eq', Real.fourier_eq', ← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    simp only [smul_eq_mul]
    ring
  rw [h1, fourier_VL, dprof]
  have h2 : OAI.SharpPlanar.pairRight p q ξ = OAI.SharpPlanar.pairLeft q p ξ := rfl
  rw [h2, ← he q p ξ]
  push_cast
  ring

noncomputable def mkPair (ε : ℝ) (p q : CardinalData) : RadialPair where
  f := prof ε p q
  f' := prof' ε p q
  g := dprof ε p q
  g' := dprof' ε p q
  deriv_f := hasDerivAt_prof ε p q
  deriv_g := fun _ hy => hasDerivAt_dprof ε p q hy
  C := Classical.choose (prof_bounds ε p q)
  bound_f := (Classical.choose_spec (prof_bounds ε p q)).1
  bound_f' := (Classical.choose_spec (prof_bounds ε p q)).2.1
  bound_g := (Classical.choose_spec (prof_bounds ε p q)).2.2.1
  bound_g' := (Classical.choose_spec (prof_bounds ε p q)).2.2.2
  fourier := prof_fourier ε p q

/-! ### Right-hand sides -/

omit [Pot] in
lemma rate_pos : 0 < tau0 - π * h := by
  unfold tau0 kappa
  have hb : b < 1 := by nlinarith [b_sq, b_pos]
  have h1 : π ≤ π / b := by
    rw [le_div_iff₀ b_pos]
    exact mul_le_of_le_one_right Real.pi_pos.le hb.le
  have h2 : π * h < π := by
    have : h < 1 := by norm_num [OAI.SharpPlanar.h]
    calc π * h < π * 1 := mul_lt_mul_of_pos_left this Real.pi_pos
      _ = π := mul_one _
  linarith

omit [Pot] in
lemma expSum_div_le {n m : ℕ} (hnm : n ≤ m) {t s : ℝ} (ht : 0 ≤ t) (hs : 1 ≤ s) :
    |(s ^ m)⁻¹ * expSum n (t * s)| ≤ expSum n t := by
  have hs0 : 0 < s := by linarith
  have h0 : 0 ≤ (s ^ m)⁻¹ * expSum n (t * s) :=
    mul_nonneg (by positivity) (Finset.sum_nonneg fun j _ => by
      have : 0 ≤ t * s := mul_nonneg ht hs0.le
      positivity)
  rw [abs_of_nonneg h0, inv_mul_le_iff₀ (by positivity)]
  unfold expSum
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum (fun j hj => ?_)
  have hj' : j ≤ m := (Nat.le_of_lt_succ (Finset.mem_range.mp hj)).trans hnm
  rw [mul_pow, ← mul_div_assoc, mul_comm (s ^ m)]
  exact div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hs hj') (pow_nonneg ht j)) (by positivity)

/-- Explicit derivative of the short range part. -/
lemma deriv_VS_eq {s : ℝ} (hs : s ≠ 0) :
    W' s - VL' s = Real.exp (-tau0 * s) *
      (-6 * Pot.A * ((s ^ 7)⁻¹ * expSum 6 (tau0 * s)) +
        6 * Pot.B * ((s ^ 4)⁻¹ * expSum 3 (tau0 * s))) := by
  have h : ∀ τ : ℝ, wt τ * (-τ * Real.exp (-τ * s)) =
      -(Pot.A / 120) * (τ ^ 6 * Real.exp (-τ * s)) +
        Pot.B * (τ ^ 3 * Real.exp (-τ * s)) := by
    intro τ; unfold wt; ring
  unfold VL'
  simp_rw [h]
  rw [intervalIntegral.integral_add
    ((by fun_prop : Continuous fun τ : ℝ => -(Pot.A / 120) * (τ ^ 6 * Real.exp (-τ * s))).intervalIntegrable _ _)
    ((by fun_prop : Continuous fun τ : ℝ => Pot.B * (τ ^ 3 * Real.exp (-τ * s))).intervalIntegrable _ _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    integral_pow_mul_exp 6 hs, integral_pow_mul_exp 3 hs]
  unfold W'
  have h6 : ((Nat.factorial 6 : ℕ) : ℝ) = 720 := by norm_num [Nat.factorial]
  have h3 : ((Nat.factorial 3 : ℕ) : ℝ) = 6 := by norm_num [Nat.factorial]
  rw [h6, h3]
  field_simp
  ring

lemma bound_VS :
    ∃ A, 0 ≤ A ∧ ∀ s, 1 ≤ s → |VS s| ≤ A * Real.exp (-tau0 * s) ∧
      |W' s - VL' s| ≤ A * Real.exp (-tau0 * s) := by
  have ha := Pot.A_pos
  have hb := Pot.B_nonneg
  have ht := tau0_pos.le
  have hE : ∀ n, 0 ≤ expSum n tau0 := fun n => Finset.sum_nonneg fun j _ => by positivity
  set A := Pot.A * expSum 5 tau0 + 2 * Pot.B * expSum 2 tau0 +
    (6 * Pot.A * expSum 6 tau0 + 6 * Pot.B * expSum 3 tau0) with hA
  have p1 : 0 ≤ Pot.A * expSum 5 tau0 := mul_nonneg ha.le (hE 5)
  have p2 : 0 ≤ 2 * Pot.B * expSum 2 tau0 := mul_nonneg (by positivity) (hE 2)
  have p3 : 0 ≤ 6 * Pot.A * expSum 6 tau0 := mul_nonneg (by positivity) (hE 6)
  have p4 : 0 ≤ 6 * Pot.B * expSum 3 tau0 := mul_nonneg (by positivity) (hE 3)
  refine ⟨A, by rw [hA]; linarith, fun s hs => ?_⟩
  have hs0 : s ≠ 0 := by positivity
  have he := Real.exp_pos (-tau0 * s)
  constructor
  · rw [VS_eq hs0, abs_mul, abs_of_pos he, mul_comm]
    refine mul_le_mul_of_nonneg_right ?_ he.le
    have h1 := expSum_div_le (n := 5) (m := 6) (by norm_num) ht hs
    have h2 := expSum_div_le (n := 2) (m := 3) (by norm_num) ht hs
    unfold Lpoly
    refine (abs_sub _ _).trans ?_
    have e1 : |Pot.A * (s ^ 6)⁻¹ * expSum 5 (tau0 * s)| =
        Pot.A * |(s ^ 6)⁻¹ * expSum 5 (tau0 * s)| := by
      rw [mul_assoc, abs_mul, abs_of_pos ha]
    have e2 : |2 * Pot.B * (s ^ 3)⁻¹ * expSum 2 (tau0 * s)| =
        2 * Pot.B * |(s ^ 3)⁻¹ * expSum 2 (tau0 * s)| := by
      rw [mul_assoc (2 * Pot.B), abs_mul,
        abs_of_nonneg (by positivity : 0 ≤ 2 * Pot.B)]
    rw [e1, e2]
    have h3 := mul_le_mul_of_nonneg_left h1 ha.le
    have h4 := mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ 2 * Pot.B)
    rw [hA]; linarith
  · rw [deriv_VS_eq hs0, abs_mul, abs_of_pos he, mul_comm]
    refine mul_le_mul_of_nonneg_right ?_ he.le
    have h1 := expSum_div_le (n := 6) (m := 7) (by norm_num) ht hs
    have h2 := expSum_div_le (n := 3) (m := 4) (by norm_num) ht hs
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul (6 * Pot.B), abs_mul (-6), abs_neg,
      abs_of_pos (by norm_num : (0 : ℝ) < 6), abs_of_pos ha,
      abs_of_nonneg (by positivity : 0 ≤ 6 * Pot.B)]
    have h3 := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 6 * Pot.A)
    have h4 := mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ 6 * Pot.B)
    rw [hA]; linarith

omit [Pot] in
lemma one_le_node (n : Node) : (1 : ℝ) ≤ (n.val : ℝ) := by
  exact_mod_cast n.property.1

/-- `J (T₁ - K e₂) ∈ ℓ¹`. -/
lemma memℓp_rhs1 :
    Memℓp (jet (fun s => T1 s - K (extras (data2 0)) 0 s)
      (fun s => T1' s - K (extras (data2 0)) 1 s)) 1 := by
  obtain ⟨A, hA, hVS⟩ := bound_VS
  obtain ⟨M0, hM0, hK0⟩ := bound_K (extras (data2 0)) 0
  obtain ⟨M1, hM1, hK1⟩ := bound_K (extras (data2 0)) 1
  have hπh := pi_h_pos
  set c := min (tau0 - π * h) OAI.SharpPlanar.kappa with hc
  have hc0 : 0 < c := lt_min rate_pos OAI.SharpPlanar.kappa_pos
  have hexp : ∀ d : ℝ, c ≤ d → ∀ s : ℝ, 0 ≤ s → Real.exp (-d * s) ≤ Real.exp (-c * s) := by
    intro d hd s hs
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg hd) hs)
  have hmain : ∀ s : ℝ, 1 ≤ s → |T1 s| ≤ A * Real.exp (-c * s) ∧
      |T1' s| ≤ (π * h * A + A) * Real.exp (-c * s) := by
    intro s hs
    have hs0 : 0 ≤ s := by linarith
    have hv := hVS s hs
    have hsplit : Real.exp (π * h * s) * Real.exp (-tau0 * s) =
        Real.exp (-(tau0 - π * h) * s) := by
      rw [← Real.exp_add]; congr 1; ring
    have he := Real.exp_pos (π * h * s)
    have hmono := hexp (tau0 - π * h) (min_le_left _ _) s hs0
    have h1 : Real.exp (π * h * s) * |VS s| ≤ A * Real.exp (-c * s) := by
      refine (mul_le_mul_of_nonneg_left hv.1 he.le).trans ?_
      rw [mul_left_comm, hsplit]
      exact mul_le_mul_of_nonneg_left hmono hA
    have h2 : Real.exp (π * h * s) * |W' s - VL' s| ≤ A * Real.exp (-c * s) := by
      refine (mul_le_mul_of_nonneg_left hv.2 he.le).trans ?_
      rw [mul_left_comm, hsplit]
      exact mul_le_mul_of_nonneg_left hmono hA
    constructor
    · unfold T1
      rw [abs_mul, abs_of_pos he]
      exact h1
    · unfold T1'
      refine (abs_add_le _ _).trans ?_
      have e1 : |Real.exp (π * h * s) * (π * h) * VS s| =
          π * h * (Real.exp (π * h * s) * |VS s|) := by
        rw [abs_mul, abs_mul, abs_of_pos he, abs_of_pos hπh]; ring
      rw [e1, abs_mul (Real.exp (π * h * s)), abs_of_pos he]
      have h3 := mul_le_mul_of_nonneg_left h1 hπh.le
      nlinarith
  refine memℓp_jet (A := A + (π * h * A + A) + M0 + M1) hc0 (by positivity) (fun n => ?_)
    (fun n => ?_)
  all_goals
    have hn := one_le_node n
    have hn0 : (0 : ℝ) ≤ (n.val : ℝ) := by linarith
    have hm := hmain _ hn
    have hk0 := (hK0 _ hn0).trans (mul_le_mul_of_nonneg_left
      (hexp OAI.SharpPlanar.kappa (min_le_right _ _) _ hn0) hM0)
    have hk1 := (hK1 _ hn0).trans (mul_le_mul_of_nonneg_left
      (hexp OAI.SharpPlanar.kappa (min_le_right _ _) _ hn0) hM1)
    have hep := (Real.exp_pos (-c * (n.val : ℝ))).le
    refine (abs_sub _ _).trans ?_
  · have p : 0 ≤ (π * h * A + A + M1) * Real.exp (-c * (n.val : ℝ)) :=
      mul_nonneg (by positivity) hep
    nlinarith [hm.1, hk0, p]
  · have p : 0 ≤ (A + M0) * Real.exp (-c * (n.val : ℝ)) := mul_nonneg (by positivity) hep
    nlinarith [hm.2, hk1, p]

/-- `J (T₂ - K e₁) ∈ ℓ¹`. -/
lemma memℓp_rhs2 :
    Memℓp (jet (fun s => T2 s - K (extras (data1 0)) 0 s)
      (fun s => T2' s - K (extras (data1 0)) 1 s)) 1 := by
  obtain ⟨A, hA, hVh⟩ := bound_VLhat
  obtain ⟨M0, hM0, hK0⟩ := bound_K (extras (data1 0)) 0
  obtain ⟨M1, hM1, hK1⟩ := bound_K (extras (data1 0)) 1
  have hπh := pi_h_pos
  set c := min (tau0 - π * h) OAI.SharpPlanar.kappa with hc
  have hc0 : 0 < c := lt_min rate_pos OAI.SharpPlanar.kappa_pos
  have hexp : ∀ d : ℝ, c ≤ d → ∀ s : ℝ, 0 ≤ s → Real.exp (-d * s) ≤ Real.exp (-c * s) := by
    intro d hd s hs
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg hd) hs)
  have hmain : ∀ s : ℝ, 0 ≤ s → |T2 s| ≤ A * Real.exp (-c * s) ∧
      |T2' s| ≤ (π * h * A + A) * Real.exp (-c * s) := by
    intro s hs0
    have hv := hVh s hs0
    have hsplit : Real.exp (π * h * s) * Real.exp (-kappa * s) =
        Real.exp (-(tau0 - π * h) * s) := by
      rw [← Real.exp_add]; unfold tau0; congr 1; ring
    have he := Real.exp_pos (π * h * s)
    have hmono := hexp (tau0 - π * h) (min_le_left _ _) s hs0
    have h1 : Real.exp (π * h * s) * |VLhat s| ≤ A * Real.exp (-c * s) := by
      refine (mul_le_mul_of_nonneg_left hv.1 he.le).trans ?_
      rw [mul_left_comm, hsplit]
      exact mul_le_mul_of_nonneg_left hmono hA
    have h2 : Real.exp (π * h * s) * |VLhat' s| ≤ A * Real.exp (-c * s) := by
      refine (mul_le_mul_of_nonneg_left hv.2 he.le).trans ?_
      rw [mul_left_comm, hsplit]
      exact mul_le_mul_of_nonneg_left hmono hA
    constructor
    · unfold T2
      rw [abs_neg, abs_mul, abs_of_pos he]
      exact h1
    · unfold T2'
      rw [abs_neg]
      refine (abs_add_le _ _).trans ?_
      have e1 : |Real.exp (π * h * s) * (π * h) * VLhat s| =
          π * h * (Real.exp (π * h * s) * |VLhat s|) := by
        rw [abs_mul, abs_mul, abs_of_pos he, abs_of_pos hπh]; ring
      rw [e1, abs_mul (Real.exp (π * h * s)), abs_of_pos he]
      have h3 := mul_le_mul_of_nonneg_left h1 hπh.le
      nlinarith
  refine memℓp_jet (A := A + (π * h * A + A) + M0 + M1) hc0 (by positivity) (fun n => ?_)
    (fun n => ?_)
  all_goals
    have hn := one_le_node n
    have hn0 : (0 : ℝ) ≤ (n.val : ℝ) := by linarith
    have hm := hmain _ hn0
    have hk0 := (hK0 _ hn0).trans (mul_le_mul_of_nonneg_left
      (hexp OAI.SharpPlanar.kappa (min_le_right _ _) _ hn0) hM0)
    have hk1 := (hK1 _ hn0).trans (mul_le_mul_of_nonneg_left
      (hexp OAI.SharpPlanar.kappa (min_le_right _ _) _ hn0) hM1)
    have hep := (Real.exp_pos (-c * (n.val : ℝ))).le
    refine (abs_sub _ _).trans ?_
  · have p : 0 ≤ (π * h * A + A + M1) * Real.exp (-c * (n.val : ℝ)) :=
      mul_nonneg (by positivity) hep
    nlinarith [hm.1, hk0, p]
  · have p : 0 ≤ (A + M0) * Real.exp (-c * (n.val : ℝ)) := mul_nonneg (by positivity) hep
    nlinarith [hm.2, hk1, p]

noncomputable def rhs : X × X :=
  (⟨_, memℓp_rhs1⟩, ⟨_, memℓp_rhs2⟩)

/-! ### The certificate -/

/-- The two statements that require numerical verification.

* `bijective`: the interpolation operator is invertible on `ℓ¹ × ℓ¹` (Proposition 5);
* `sign_direct`, `sign_dual`: for the exact solution, `F₁ = T₁ - H₁ > 0` and
  `F₂ = H₂ - T₂ > 0` away from the interpolation nodes (Proposition 7). -/
structure Certificate : Prop where
  bijective : Function.Bijective sys
  sign_direct : ∀ x1 x2 : X, sys (x1, x2) = rhs → ∀ s : ℝ, 0 < s →
    (∀ n : Node, s ≠ (n.val : ℝ)) → Hf (data1 x1) (data2 x2) s < T1 s
  sign_dual : ∀ x1 x2 : X, sys (x1, x2) = rhs → ∀ y : ℝ, 0 < y →
    (∀ n : Node, y ≠ (n.val : ℝ)) → T2 y < Hf (data2 x2) (data1 x1) y

/-! ### Interpolation at the nodes -/

lemma Hf_node (p q : CardinalData) (n : Node) :
    Hf p q n.val = Q n.val * p.x (n, false) + K (positiveData q.x) 0 n.val +
        K (extras q) 0 n.val ∧
    Hf' p q n.val = Q n.val * (p.x (n, true) + D n.val * p.x (n, false)) +
        K (positiveData q.x) 1 n.val + K (extras q) 1 n.val := by
  obtain ⟨h0, h1⟩ := OAI.SharpPlanar.cardinal_jets p n
  rw [(OAI.SharpPlanar.cardinal_hasDerivAt p n.val).deriv] at h1
  unfold Hf Hf'
  rw [h0, h1, Q_D_split q 0, Q_D_split q 1]
  constructor <;> ring

/-- If `x - S y` equals the jet of `T - K e` then `H` interpolates `T` to first order. -/
lemma interpolation_of_eq (p q : CardinalData) (t t' : ℝ → ℝ)
    (heq : ∀ ni : Node × Bool, p.x ni - S q.x ni =
      jet (fun s => t s - K (extras q) 0 s) (fun s => t' s - K (extras q) 1 s) ni)
    (n : Node) : Hf p q n.val = t n.val ∧ Hf' p q n.val = t' n.val := by
  obtain ⟨h0, h1⟩ := Hf_node p q n
  have hq := (Q_pos n.val).ne'
  have e0 := heq (n, false)
  have e1 := heq (n, true)
  rw [OAI.SharpPlanar.S_apply] at e0 e1
  simp only [Scoords, jet, Bool.false_eq_true, if_false, if_true] at e0 e1
  have f0 : Q n.val * p.x (n, false) =
      t n.val - K (extras q) 0 n.val - K (positiveData q.x) 0 n.val := by
    have := congrArg (fun z => Q n.val * z) e0
    simp only [mul_sub] at this
    rw [mul_div_cancel₀ _ hq, mul_div_cancel₀ _ hq] at this
    linarith
  have f1 : Q n.val * p.x (n, true) =
      (t' n.val - K (extras q) 1 n.val - D n.val * (t n.val - K (extras q) 0 n.val)) +
        (D n.val * K (positiveData q.x) 0 n.val - K (positiveData q.x) 1 n.val) := by
    have := congrArg (fun z => Q n.val * z) e1
    simp only [mul_sub] at this
    rw [mul_div_cancel₀ _ hq, mul_div_cancel₀ _ hq] at this
    linarith
  constructor
  · rw [h0, f0]; ring
  · rw [h1, mul_add, f1,
      show Q n.val * (D n.val * p.x (n, false)) = D n.val * (Q n.val * p.x (n, false)) by ring, f0]
    ring

/-! ### The density pair -/

omit [Pot] in
lemma K_zero (ell : ℕ) (s : ℝ) : K ⟨0, 0, 0, 0⟩ ell s = 0 := by
  have h0 : ∀ j t, OAI.SharpPlanar.density ⟨0, 0, 0, 0⟩ j t = 0 := by
    intro j t
    simp [OAI.SharpPlanar.density]
  unfold K
  simp [h0]

/-- The data `δ_{n 1}` for the derivative. -/
noncomputable def delta1 (s : ℝ) : ℝ := if s = 1 then 1 else 0

lemma memℓp_delta : Memℓp (jet (fun _ => 0) delta1) 1 := by
  refine memℓp_jet (A := Real.exp 1) (c := 1) one_pos (Real.exp_pos _).le (fun n => ?_) (fun n => ?_)
  · rw [abs_zero]; positivity
  · unfold delta1
    split
    · rename_i h1
      rw [h1, abs_one, ← Real.exp_add]
      norm_num
    · rw [abs_zero]; positivity

/-- The node `n = 1`. -/
def node1 : Node := ⟨1, by norm_num, by decide⟩

end Generic

/-! ### Assembly for the Lennard-Jones potential -/

theorem auxData_explicit (cert : Certificate) : ∃ D : AuxData, ∃ x1 x2 : X,
    sys (x1, x2) = rhs ∧ D.main.f = prof 1 (data1 x1) (data2 x2) := by
  classical
  -- the main interpolation solution
  obtain ⟨⟨x1, x2⟩, hx⟩ := cert.bijective.2 rhs
  have hx' := hx
  unfold sys rhs at hx
  have eq1 : ∀ ni, (data1 x1).x ni - S (data2 x2).x ni =
      jet (fun s => T1 s - K (extras (data2 x2)) 0 s)
        (fun s => T1' s - K (extras (data2 x2)) 1 s) ni := by
    intro ni
    have h := congrArg (fun z : X × X => (z.1 : Node × Bool → ℝ) ni) hx
    exact h
  have eq2 : ∀ ni, (data2 x2).x ni - S (data1 x1).x ni =
      jet (fun s => T2 s - K (extras (data1 x1)) 0 s)
        (fun s => T2' s - K (extras (data1 x1)) 1 s) ni := by
    intro ni
    have h := congrArg (fun z : X × X => (z.2 : Node × Bool → ℝ) ni) hx
    exact h
  have I1 := interpolation_of_eq (data1 x1) (data2 x2) T1 T1' eq1
  have I2 := interpolation_of_eq (data2 x2) (data1 x1) T2 T2' eq2
  -- the density solution
  obtain ⟨⟨z1, z2⟩, hz⟩ := cert.bijective.2 (0, ⟨_, memℓp_delta⟩)
  unfold sys at hz
  set p1 := positiveData z1 with hp1
  set p2 := positiveData z2 with hp2
  have hK0 : ∀ ell s, K (extras p1) ell s = 0 ∧ K (extras p2) ell s = 0 := by
    intro ell s
    exact ⟨K_zero ell s, K_zero ell s⟩
  have eq3 : ∀ ni, p1.x ni - S p2.x ni =
      jet (fun s => (fun _ => (0 : ℝ)) s - K (extras p2) 0 s)
        (fun s => (fun _ => (0 : ℝ)) s - K (extras p2) 1 s) ni := by
    intro ni
    have h := congrArg (fun z : X × X => (z.1 : Node × Bool → ℝ) ni) hz
    have hj : jet (fun s => (0 : ℝ) - K (extras p2) 0 s) (fun s => (0 : ℝ) - K (extras p2) 1 s) ni
        = 0 := by
      simp only [(hK0 _ _).2, sub_zero]
      unfold jet
      split <;> simp
    rw [hj]
    exact h
  have eq4 : ∀ ni, p2.x ni - S p1.x ni =
      jet (fun s => (fun _ => (0 : ℝ)) s - K (extras p1) 0 s)
        (fun s => delta1 s - K (extras p1) 1 s) ni := by
    intro ni
    have h := congrArg (fun z : X × X => (z.2 : Node × Bool → ℝ) ni) hz
    have hj : jet (fun s => (0 : ℝ) - K (extras p1) 0 s) (fun s => delta1 s - K (extras p1) 1 s) ni
        = jet (fun _ => 0) delta1 ni := by
      simp only [(hK0 _ _).1, sub_zero]
    rw [hj]
    exact h
  have I3 := interpolation_of_eq p1 p2 (fun _ => 0) (fun _ => 0) eq3
  have I4 := interpolation_of_eq p2 p1 (fun _ => 0) delta1 eq4
  set P := mkPair 1 (data1 x1) (data2 x2) with hP
  set R := mkPair 0 p1 p2 with hR
  -- the profiles in terms of F₁, F₂
  have hfW : ∀ s, W s - P.f s = Real.exp (-(π * h) * s) * (T1 s - Hf (data1 x1) (data2 x2) s) := by
    intro s
    have he : Real.exp (-(π * h) * s) * Real.exp (π * h * s) = 1 := by
      rw [← Real.exp_add, show -(π * h) * s + π * h * s = 0 by ring, Real.exp_zero]
    change W s - (1 * VL s + Real.exp (-(π * h) * s) * Hf (data1 x1) (data2 x2) s) = _
    rw [mul_sub]
    unfold T1 VS
    rw [← mul_assoc, he]
    ring
  have hg : ∀ y, P.g y = Real.exp (-(π * h) * y) * (Hf (data2 x2) (data1 x1) y - T2 y) := by
    intro y
    have he : Real.exp (-(π * h) * y) * Real.exp (π * h * y) = 1 := by
      rw [← Real.exp_add, show -(π * h) * y + π * h * y = 0 by ring, Real.exp_zero]
    change 1 * VLhat y + Real.exp (-(π * h) * y) * Hf (data2 x2) (data1 x1) y = _
    rw [mul_sub]
    unfold T2
    rw [mul_neg, ← mul_assoc, he]
    ring
  -- contact conditions
  have cf : ∀ n : Node, P.f n.val = W n.val ∧ P.f' n.val = W' n.val := by
    intro n
    have h1 := I1 n
    have he : Real.exp (-(π * h) * (n.val : ℝ)) * Real.exp (π * h * (n.val : ℝ)) = 1 := by
      rw [← Real.exp_add, show -(π * h) * (n.val : ℝ) + π * h * n.val = 0 by ring, Real.exp_zero]
    constructor
    · have := hfW n.val
      rw [h1.1, sub_self, mul_zero] at this
      linarith
    · change 1 * VL' n.val + (Real.exp (-(π * h) * n.val) * (-(π * h)) * Hf (data1 x1) (data2 x2) n.val
        + Real.exp (-(π * h) * n.val) * Hf' (data1 x1) (data2 x2) n.val) = W' n.val
      rw [h1.1, h1.2]
      unfold T1 T1' VS
      linear_combination (W' (n.val : ℝ) - VL' (n.val : ℝ)) * he
  have cg : ∀ n : Node, P.g n.val = 0 ∧ P.g' n.val = 0 := by
    intro n
    have h2 := I2 n
    have he : Real.exp (-(π * h) * (n.val : ℝ)) * Real.exp (π * h * (n.val : ℝ)) = 1 := by
      rw [← Real.exp_add, show -(π * h) * (n.val : ℝ) + π * h * n.val = 0 by ring, Real.exp_zero]
    constructor
    · rw [hg, h2.1, sub_self, mul_zero]
    · change 1 * VLhat' n.val + (Real.exp (-(π * h) * n.val) * (-(π * h)) *
        Hf (data2 x2) (data1 x1) n.val + Real.exp (-(π * h) * n.val) *
        Hf' (data2 x2) (data1 x1) n.val) = 0
      rw [h2.1, h2.2]
      unfold T2 T2'
      linear_combination (-(VLhat' (n.val : ℝ))) * he
  -- every nonzero lattice norm is a node
  have hnode : ∀ p : ℤ × ℤ, p ≠ 0 → ∃ n : Node, (OAI.SharpPlanar.hexNat p : ℝ) = (n.val : ℝ) :=
    fun p hp => ⟨OAI.SharpPlanar.hexNode p hp, rfl⟩
  -- Lemma 6
  have hsplit : ∀ (F : ℤ × ℤ → ℝ), Summable F → ∑' p, F p = F 0 + ∑' p : NZ, F p.1 := by
    intro F hF
    have := hF.sum_add_tsum_subtype_compl {(0 : ℤ × ℤ)}
    rw [Finset.sum_singleton] at this
    rw [← this]
    congr 1
    exact (Equiv.subtypeEquivRight (fun p => by simp)).tsum_eq (fun p : NZ => F p.1)
  have h00 : OAI.SharpPlanar.hexNat (0 : ℤ × ℤ) = 0 := by decide
  have hval := P.poisson_value
  have hder := P.poisson_deriv
  rw [hsplit _ P.summable_f_hex, hsplit _ P.summable_g_hex] at hval
  rw [hsplit _ P.summable_mf', hsplit _ P.summable_g_hex, hsplit _ P.summable_mg'] at hder
  simp only [h00, Nat.cast_zero, zero_mul, zero_add] at hval hder
  have s1 : ∑' p : NZ, P.f (OAI.SharpPlanar.hexNat p.1) = 2 * eTri := by
    rw [eTri_eq]
    have : ∀ p : NZ, P.f (OAI.SharpPlanar.hexNat p.1) = W (OAI.SharpPlanar.hexNat p.1) := by
      intro p
      obtain ⟨n, hn⟩ := hnode p.1 p.2
      rw [hn]; exact (cf n).1
    rw [tsum_congr this]; ring
  have s2 : ∑' p : NZ, P.g (OAI.SharpPlanar.hexNat p.1) = 0 := by
    have : ∀ p : NZ, P.g (OAI.SharpPlanar.hexNat p.1) = 0 := by
      intro p
      obtain ⟨n, hn⟩ := hnode p.1 p.2
      rw [hn]; exact (cg n).1
    rw [tsum_congr this, tsum_zero]
  have s3 : ∑' p : NZ, (OAI.SharpPlanar.hexNat p.1 : ℝ) * P.f' (OAI.SharpPlanar.hexNat p.1) = 0 := by
    have : ∀ p : NZ, (OAI.SharpPlanar.hexNat p.1 : ℝ) * P.f' (OAI.SharpPlanar.hexNat p.1) =
        (OAI.SharpPlanar.hexNat p.1 : ℝ) * W' (OAI.SharpPlanar.hexNat p.1) := by
      intro p
      obtain ⟨n, hn⟩ := hnode p.1 p.2
      rw [hn, (cf n).2]
    rw [tsum_congr this, tsum_hexNat_W']
  have s4 : ∑' p : NZ, (OAI.SharpPlanar.hexNat p.1 : ℝ) * P.g' (OAI.SharpPlanar.hexNat p.1) = 0 := by
    have : ∀ p : NZ, (OAI.SharpPlanar.hexNat p.1 : ℝ) * P.g' (OAI.SharpPlanar.hexNat p.1) = 0 := by
      intro p
      obtain ⟨n, hn⟩ := hnode p.1 p.2
      rw [hn, (cg n).2, mul_zero]
    rw [tsum_congr this, tsum_zero]
  rw [s1, s2] at hval
  rw [s2, s3, s4] at hder
  have g0 : P.g 0 = 0 := by linarith
  have f0 : P.f 0 = -2 * eTri := by linarith
  -- the density pair
  have df : ∀ n : Node, R.f n.val = 0 ∧ R.f' n.val = 0 := by
    intro n
    have h3 := I3 n
    constructor
    · change 0 * VL n.val + Real.exp (-(π * h) * n.val) * Hf p1 p2 n.val = 0
      rw [h3.1]; ring
    · change 0 * VL' n.val + (Real.exp (-(π * h) * n.val) * (-(π * h)) * Hf p1 p2 n.val
        + Real.exp (-(π * h) * n.val) * Hf' p1 p2 n.val) = 0
      rw [h3.1, h3.2]; ring
  have dg : ∀ n : Node, R.g n.val = 0 ∧
      R.g' n.val = Real.exp (-(π * h) * n.val) * delta1 n.val := by
    intro n
    have h4 := I4 n
    constructor
    · change 0 * VLhat n.val + Real.exp (-(π * h) * n.val) * Hf p2 p1 n.val = 0
      rw [h4.1]; ring
    · change 0 * VLhat' n.val + (Real.exp (-(π * h) * n.val) * (-(π * h)) * Hf p2 p1 n.val
        + Real.exp (-(π * h) * n.val) * Hf' p2 p1 n.val) = _
      rw [h4.1, h4.2]; ring
  have rval := R.poisson_value
  have rder := R.poisson_deriv
  rw [hsplit _ R.summable_f_hex, hsplit _ R.summable_g_hex] at rval
  rw [hsplit _ R.summable_mf', hsplit _ R.summable_g_hex, hsplit _ R.summable_mg'] at rder
  simp only [h00, Nat.cast_zero, zero_mul, zero_add] at rval rder
  have r1 : ∑' p : NZ, R.f (OAI.SharpPlanar.hexNat p.1) = 0 := by
    have : ∀ p : NZ, R.f (OAI.SharpPlanar.hexNat p.1) = 0 := by
      intro p
      obtain ⟨n, hn⟩ := hnode p.1 p.2
      rw [hn]; exact (df n).1
    rw [tsum_congr this, tsum_zero]
  have r2 : ∑' p : NZ, R.g (OAI.SharpPlanar.hexNat p.1) = 0 := by
    have : ∀ p : NZ, R.g (OAI.SharpPlanar.hexNat p.1) = 0 := by
      intro p
      obtain ⟨n, hn⟩ := hnode p.1 p.2
      rw [hn]; exact (dg n).1
    rw [tsum_congr this, tsum_zero]
  have r3 : ∑' p : NZ, (OAI.SharpPlanar.hexNat p.1 : ℝ) * R.f' (OAI.SharpPlanar.hexNat p.1) = 0 := by
    have : ∀ p : NZ, (OAI.SharpPlanar.hexNat p.1 : ℝ) * R.f' (OAI.SharpPlanar.hexNat p.1) = 0 := by
      intro p
      obtain ⟨n, hn⟩ := hnode p.1 p.2
      rw [hn, (df n).2, mul_zero]
    rw [tsum_congr this, tsum_zero]
  have r4 : ∑' p : NZ, (OAI.SharpPlanar.hexNat p.1 : ℝ) * R.g' (OAI.SharpPlanar.hexNat p.1) =
      6 * Real.exp (-(π * h)) := by
    have hterm : ∀ p : NZ, (OAI.SharpPlanar.hexNat p.1 : ℝ) * R.g' (OAI.SharpPlanar.hexNat p.1) =
        if p ∈ shell1 then Real.exp (-(π * h)) else 0 := by
      intro p
      obtain ⟨n, hn⟩ := hnode p.1 p.2
      have hmem : p ∈ shell1 ↔ OAI.SharpPlanar.hexNat p.1 = 1 := by
        rw [shell1, Finset.mem_subtype]
        exact (OAI.SharpPlanar.firstShell_iff p.1).symm
      rw [hn, (dg n).2, ← hn]
      unfold delta1
      by_cases h1 : OAI.SharpPlanar.hexNat p.1 = 1
      · rw [if_pos (hmem.mpr h1), h1]; norm_num
      · rw [if_neg (mt hmem.mp h1), if_neg (by exact_mod_cast h1), mul_zero, mul_zero]
    rw [tsum_congr hterm, tsum_eq_sum (s := shell1) (fun p hp => if_neg hp),
      Finset.sum_congr rfl (fun p hp => if_pos hp), Finset.sum_const, shell1_card]
    simp
  rw [r1, r2] at rval
  rw [r2, r3, r4] at rder
  have rf0 : R.f 0 = R.g 0 := by linarith
  have rg0 : R.g 0 ≠ 0 := by
    have h1 : R.g 0 = -(6 * Real.exp (-(π * h))) := by linarith
    have h2 := Real.exp_pos (-(π * h))
    rw [h1]
    exact neg_ne_zero.mpr (by positivity)
  -- signs
  have s_direct : ∀ s, 0 < s → (∀ n : Node, s ≠ (n.val : ℝ)) → P.f s < W s := by
    intro s hs hn
    have h1 := cert.sign_direct x1 x2 hx' s hs hn
    have h2 := mul_pos (Real.exp_pos (-(π * h) * s)) (sub_pos.mpr h1)
    rw [← hfW s] at h2
    linarith
  have s_dual : ∀ y, 0 < y → (∀ n : Node, y ≠ (n.val : ℝ)) → 0 < P.g y := by
    intro y hy hn
    have h1 := cert.sign_dual x1 x2 hx' y hy hn
    rw [hg]
    exact mul_pos (Real.exp_pos _) (sub_pos.mpr h1)
  refine ⟨{
    main := P
    dens := R
    le_W := ?_
    eq_W := ?_
    g_nonneg := ?_
    g_zero := ?_
    g_pos_small := ?_
    f_zero := f0
    g_zero_zero := g0
    dens_f := fun n => (df n).1
    dens_g := fun n => (dg n).1
    dens_zero := rf0
    dens_ne := rg0 }, x1, x2, hx', rfl⟩
  · intro s hs
    by_cases hn : ∃ n : Node, s = (n.val : ℝ)
    · obtain ⟨n, rfl⟩ := hn
      exact (cf n).1.le
    · exact (s_direct s hs (not_exists.mp hn)).le
  · intro s hs heq
    by_contra hn
    exact absurd heq (s_direct s hs (not_exists.mp hn)).ne
  · intro y hy
    rcases hy.lt_or_eq with hy | hy
    · by_cases hn : ∃ n : Node, y = (n.val : ℝ)
      · obtain ⟨n, rfl⟩ := hn
        exact (cg n).1.ge
      · exact (s_dual y hy (not_exists.mp hn)).le
    · rw [← hy, g0]
  · intro y hy heq
    by_contra hn
    exact absurd heq (s_dual y hy (not_exists.mp hn)).ne'
  · intro y hy hy1
    refine s_dual y hy (fun n hn => ?_)
    have := one_le_node n
    linarith

theorem auxData_of_certificate (cert : Certificate) : Nonempty AuxData :=
  let ⟨D, _⟩ := auxData_explicit cert
  ⟨D⟩

end LJ
