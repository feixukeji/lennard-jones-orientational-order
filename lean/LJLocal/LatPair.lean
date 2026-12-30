import LJLocal.Excess

/-!
# Interpolating pairs and frozen boundary conditions

An `FPair` is a radial pair `(f, g)` with `g ≥ 0`, touching a potential `U` from below at the
nonzero vectors of the triangular lattice, and with `g = 0` at the nonzero dual vectors.  For such
a pair we prove Poisson summation `∑_v h(z - v) = g 0`, the excess identity for frozen boundary
conditions (Lemma 2.1, case (B)), and the large sieve for signed measures.
Everything is at an arbitrary spacing `ℓ`.
-/

open MeasureTheory Filter Topology
open scoped Real FourierTransform

namespace LJ.Local

open LJ
open OAI.SharpPlanar (b b_pos hexNat hexPoint)

lemma sqrt_b_smul_hexPoint (p : ℤ × ℤ) : Real.sqrt b • hexPoint p = triPoint 1 p := by
  have hs := sqrt_b_pos.ne'
  have h2 : Real.sqrt b * Real.sqrt b = Real.sqrt 3 / 2 := Real.mul_self_sqrt b_pos.le
  ext i
  fin_cases i
  · simp [hexPoint, triPoint]
    field_simp
  · simp only [hexPoint, triPoint, Fin.mk_one, PiLp.smul_apply, PiLp.toLp_apply,
      Matrix.cons_val_one, smul_eq_mul]
    simp only [Matrix.cons_val_fin_one, one_mul]
    rw [← mul_assoc, h2]

lemma triPoint_neg (ℓ : ℝ) (p : ℤ × ℤ) : triPoint ℓ (-p) = -triPoint ℓ p := by
  ext i
  fin_cases i <;> simp [triPoint] <;> ring

lemma triPoint_smul (ℓ : ℝ) (p : ℤ × ℤ) : triPoint ℓ p = ℓ • triPoint 1 p := by
  ext i
  fin_cases i <;> simp [triPoint]

/-- `ℤ²` in the two forms used for lattice sums. -/
def negPair : (Fin 2 → ℤ) ≃ ℤ × ℤ := (finTwoArrowEquiv ℤ).trans (Equiv.neg _)

lemma negPair_apply (n : Fin 2 → ℤ) : negPair n = -(n 0, n 1) := by
  simp [negPair, finTwoArrowEquiv]

/-- Sums over translates of the lattice converge for functions with quadratic decay. -/
lemma summable_shift {F : Plane → ℝ} {C : ℝ} (hF : ∀ z, |F z| ≤ C / (1 + ‖z‖ ^ 2) ^ 2)
    (z : Plane) : Summable fun p : ℤ × ℤ => F (z - triPoint 1 p) := by
  set B := tbasis (Real.sqrt b) sqrt_b_pos.ne' with hB
  have hd : QuadDecay fun z => (F z : ℂ) :=
    ⟨C, fun z => by rw [Complex.norm_real, Real.norm_eq_abs]; exact hF z⟩
  obtain ⟨C', hC'⟩ := prod_bound_of_decay B hd z
  rw [← negPair.summable_iff]
  refine Summable.of_norm_bounded (summable_prod_majorant.mul_left C') fun n => ?_
  have h := hC' (icast n)
  have e : WithLp.toLp 2 (Matrix.mulVec (bmat B) (icast n)) = -triPoint 1 (negPair n) := by
    rw [toLp_mulVec_bmat, negPair_apply, triPoint_neg, neg_neg, ← sqrt_b_smul_hexPoint]
    exact lvec_tbasis _ _ n
  rw [e, ← sub_eq_add_neg, Complex.norm_real] at h
  exact h

lemma finite_near (z : Plane) : ∀ᶠ p : ℤ × ℤ in cofinite, 1 ≤ ‖z - triPoint 1 p‖ ^ 2 := by
  have h := (summable_shift (F := fun z => ((1 + ‖z‖ ^ 2) ^ 2)⁻¹) (C := 1) (fun z => by
    rw [abs_of_nonneg (by positivity), one_div]) z).tendsto_cofinite_zero
  filter_upwards [h.eventually (gt_mem_nhds (show (0 : ℝ) < 1 / 4 by norm_num))] with p hp
  by_contra hc
  have hc := not_le.mp hc
  have h0 : 0 ≤ ‖z - triPoint 1 p‖ ^ 2 := sq_nonneg _
  have h1 : (1 + ‖z - triPoint 1 p‖ ^ 2) ^ 2 < 4 := by nlinarith
  rw [inv_lt_comm₀ (by positivity) (by norm_num)] at hp
  norm_num at hp
  linarith

/-- Poisson summation when the transform vanishes at the nonzero dual vectors. -/
lemma tsum_shift (P : RadialPair) (hP : ∀ p : ℤ × ℤ, p ≠ 0 → P.g (hexNat p) = 0) (z : Plane) :
    ∑' p : ℤ × ℤ, P.f (‖z - triPoint 1 p‖ ^ 2) = P.g 0 := by
  have hs := sqrt_b_pos.ne'
  have hsq : Real.sqrt b ^ 2 = b := Real.sq_sqrt b_pos.le
  have hb := b_pos.ne'
  have h := (poisson_lattice (tbasis 1 one_ne_zero) P.fx P.continuous_fx P.quadDecay_fx
    P.quadDecay_fourier_fx ((Real.sqrt b)⁻¹ • z)).2.2
  have e1 : ∀ n : Fin 2 → ℤ, P.fx ((Real.sqrt b)⁻¹ • z + lvec (tbasis 1 one_ne_zero) n) =
      ((P.f (‖z - triPoint 1 (negPair n)‖ ^ 2) : ℝ) : ℂ) := by
    intro n
    unfold RadialPair.fx
    congr 2
    have e : (Real.sqrt b)⁻¹ • z + lvec (tbasis 1 one_ne_zero) n =
        (Real.sqrt b)⁻¹ • (z - triPoint 1 (negPair n)) := by
      rw [lvec_tbasis, one_smul, negPair_apply, triPoint_neg, sub_neg_eq_add, smul_add,
        ← sqrt_b_smul_hexPoint, smul_smul, inv_mul_cancel₀ hs, one_smul]
    rw [e, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, inv_pow, hsq, ← mul_assoc,
      mul_inv_cancel₀ hb, one_mul]
  have e2 : ∀ k : Fin 2 → ℤ, k ≠ 0 →
      Complex.exp (2 * π * Complex.I * (inner ℝ ((Real.sqrt b)⁻¹ • z)
        (dvec (tbasis 1 one_ne_zero) k) : ℝ)) * 𝓕 P.fx (dvec (tbasis 1 one_ne_zero) k) = 0 := by
    intro k hk
    have h1 : dualIndex k ≠ 0 := by
      intro h0
      refine hk (dualIndex.injective ?_)
      rw [h0]; rfl
    rw [P.fourier_fx]
    dsimp only
    rw [norm_dvec_tbasis, one_pow, div_one, hP _ h1, Complex.ofReal_zero, mul_zero]
  have e3 : dvec (tbasis 1 one_ne_zero) 0 = 0 := by
    have : icast 0 = 0 := by funext i; simp [icast]
    rw [dvec, this, Matrix.mulVec_zero]; rfl
  rw [tsum_congr e1, tsum_eq_single 0 e2, e3, P.fourier_fx, covol_tbasis] at h
  simp only [inner_zero_right, Complex.ofReal_zero, mul_zero, Complex.exp_zero, one_mul, norm_zero,
    ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, one_pow, inv_one,
    Complex.ofReal_one] at h
  rw [← Complex.ofReal_tsum] at h
  have h' := Complex.ofReal_injective h
  rw [negPair.tsum_eq fun p => P.f (‖z - triPoint 1 p‖ ^ 2)] at h'
  exact h'

/-- Positive semidefiniteness in units of the spacing. -/
lemma psd_unit (P : RadialPair) (hg : ∀ y, 0 ≤ y → 0 ≤ P.g y) {ι : Type*} [Fintype ι]
    (c : ι → ℝ) (u : ι → Plane) : 0 ≤ ∑ i, ∑ j, c i * c j * P.f (‖u i - u j‖ ^ 2) := by
  have hsq : Real.sqrt b ^ 2 = b := Real.sq_sqrt b_pos.le
  have hb := b_pos.ne'
  set e := (Fintype.equivFin ι).symm with he
  have h := psd_pair P hg (fun i => c (e i)) fun i => (Real.sqrt b)⁻¹ • u (e i)
  refine h.trans_eq ?_
  rw [← e.sum_comp]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← e.sum_comp]
  refine Finset.sum_congr rfl fun j _ => ?_
  congr 2
  rw [← smul_sub, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, inv_pow, hsq, ← mul_assoc,
    mul_inv_cancel₀ hb, one_mul, norm_sub_rev]

/-! ### Interpolating pairs -/

/-- A potential `U` (as a function of the squared length in units of the spacing) with a minorant
that is sharp for the triangular lattice. -/
structure FPair where
  P : RadialPair
  U : ℝ → ℝ
  U_zero : U 0 = 0
  g_nonneg : ∀ y, 0 ≤ y → 0 ≤ P.g y
  le_U : ∀ s, 0 < s → P.f s ≤ U s
  touch : ∀ p : ℤ × ℤ, p ≠ 0 → P.f (hexNat p) = U (hexNat p)
  dual : ∀ p : ℤ × ℤ, p ≠ 0 → P.g (hexNat p) = 0
  K : ℝ
  decay : ∀ s, 1 ≤ s → |U s| ≤ K / (1 + s) ^ 2

/-- Labels of the frozen sites. -/
abbrev Fr (S : Finset (ℤ × ℤ)) := {p : ℤ × ℤ // p ∉ S}

/-- Energy of the points `x` with frozen points `L p`, `p ∉ S`, for a pair interaction `F` with
`F 0 = 0`. -/
noncomputable def HE (F : Plane → ℝ) (L : ℤ × ℤ → Plane) (S : Finset (ℤ × ℤ)) {ι : Type*}
    [Fintype ι] (x : ι → Plane) : ℝ :=
  (∑ i, ∑ j, F (x i - x j)) / 2 + ∑ i, ∑' p : Fr S, F (x i - L p.1)

namespace FPair

variable (A : FPair) {ℓ : ℝ}

/-- The minorant at spacing `ℓ`. -/
noncomputable def h (ℓ : ℝ) (z : Plane) : ℝ := A.P.f (‖z‖ ^ 2 / ℓ ^ 2)

/-- The potential at spacing `ℓ`. -/
noncomputable def v (ℓ : ℝ) (z : Plane) : ℝ := A.U (‖z‖ ^ 2 / ℓ ^ 2)

/-- `μ = g 0 - f 0 / 2`. -/
noncomputable def mu : ℝ := A.P.g 0 - A.P.f 0 / 2

lemma h_zero : A.h ℓ 0 = A.P.f 0 := by simp [h]

lemma v_zero : A.v ℓ 0 = 0 := by simp [v, A.U_zero]

lemma h_sub_comm (x y : Plane) : A.h ℓ (x - y) = A.h ℓ (y - x) := by
  unfold h; rw [norm_sub_rev]

lemma v_sub_comm (x y : Plane) : A.v ℓ (x - y) = A.v ℓ (y - x) := by
  unfold v; rw [norm_sub_rev]

lemma scale (hℓ : 0 < ℓ) (z w : Plane) : ‖z - ℓ • w‖ ^ 2 / ℓ ^ 2 = ‖ℓ⁻¹ • z - w‖ ^ 2 := by
  have e : z - ℓ • w = ℓ • (ℓ⁻¹ • z - w) := by
    rw [smul_sub, smul_smul, mul_inv_cancel₀ hℓ.ne', one_smul]
  rw [e, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, mul_div_assoc, mul_comm,
    div_mul_cancel₀ _ (pow_pos hℓ 2).ne']

lemma h_le_v (hℓ : 0 < ℓ) {z : Plane} (hz : z ≠ 0) : A.h ℓ z ≤ A.v ℓ z := by
  have := norm_pos_iff.mpr hz
  exact A.le_U _ (by positivity)

lemma summable_h (hℓ : 0 < ℓ) (z : Plane) : Summable fun p : ℤ × ℤ => A.h ℓ (z - triPoint ℓ p) := by
  have h1 : ∀ z : Plane, |A.P.f (‖z‖ ^ 2)| ≤ A.P.C / (1 + ‖z‖ ^ 2) ^ 2 := fun z =>
    (A.P.bound_f _ (sq_nonneg _)).trans (div_le_div_of_nonneg_left A.P.C_nonneg (by positivity)
      (pow_le_pow_right₀ (by linarith [sq_nonneg ‖z‖]) (by norm_num)))
  refine (summable_shift h1 (ℓ⁻¹ • z)).congr fun p => ?_
  unfold h
  rw [triPoint_smul ℓ, scale hℓ]

lemma tsum_h (hℓ : 0 < ℓ) (z : Plane) :
    ∑' p : ℤ × ℤ, A.h ℓ (z - triPoint ℓ p) = A.P.g 0 := by
  rw [← tsum_shift A.P A.dual (ℓ⁻¹ • z)]
  refine tsum_congr fun p => ?_
  unfold h
  rw [triPoint_smul ℓ, scale hℓ]

lemma K_nonneg : 0 ≤ A.K := by
  have := (abs_nonneg _).trans (A.decay 1 le_rfl)
  norm_num at this
  linarith

lemma summable_v (hℓ : 0 < ℓ) (z : Plane) : Summable fun p : ℤ × ℤ => A.v ℓ (z - triPoint ℓ p) := by
  classical
  set F : Plane → ℝ := fun z => if 1 ≤ ‖z‖ ^ 2 then A.U (‖z‖ ^ 2) else 0 with hF
  have h1 : ∀ z, |F z| ≤ A.K / (1 + ‖z‖ ^ 2) ^ 2 := by
    intro z
    simp only [hF]
    split
    · rename_i hz; exact A.decay _ hz
    · rw [abs_zero]; exact div_nonneg A.K_nonneg (by positivity)
  refine (summable_shift h1 (ℓ⁻¹ • z)).congr_cofinite ?_
  filter_upwards [finite_near (ℓ⁻¹ • z)] with p hp
  simp only [hF]
  unfold v
  rw [if_pos hp, triPoint_smul ℓ, scale hℓ]

lemma psd (hℓ : 0 < ℓ) {ι : Type*} [Fintype ι] (c : ι → ℝ) (x : ι → Plane) :
    0 ≤ ∑ i, ∑ j, c i * c j * A.h ℓ (x i - x j) := by
  refine (psd_unit A.P A.g_nonneg c fun i => ℓ⁻¹ • x i).trans_eq ?_
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  have e := scale hℓ (x i) (ℓ⁻¹ • x j)
  rw [smul_smul, mul_inv_cancel₀ hℓ.ne', one_smul] at e
  unfold h; rw [e]

lemma v_lattice (hℓ : 0 < ℓ) {p q : ℤ × ℤ} (hpq : p ≠ q) :
    A.v ℓ (triPoint ℓ p - triPoint ℓ q) = A.h ℓ (triPoint ℓ p - triPoint ℓ q) := by
  unfold v h
  rw [triPoint_sub, norm_triPoint_sq, mul_div_assoc, mul_comm,
    div_mul_cancel₀ _ (pow_pos hℓ 2).ne']
  exact (A.touch _ (sub_ne_zero.mpr hpq)).symm

/-- `w = V - h`, set to zero at the origin. -/
noncomputable def w (ℓ : ℝ) (z : Plane) : ℝ := A.v ℓ z - A.h ℓ z

/-- The quadratic form of `h` at the signed measure `δ_X - δ_S`. -/
noncomputable def Psi (ℓ : ℝ) (S : Finset (ℤ × ℤ)) {ι : Type*} [Fintype ι] (x : ι → Plane) : ℝ :=
  ∑ i, ∑ j, A.h ℓ (x i - x j) - 2 * ∑ i, ∑ s ∈ S, A.h ℓ (x i - triPoint ℓ s) +
    ∑ s ∈ S, ∑ s' ∈ S, A.h ℓ (triPoint ℓ s - triPoint ℓ s')

/-- The excess for frozen boundary conditions. -/
noncomputable def exc (ℓ : ℝ) (S : Finset (ℤ × ℤ)) {ι : Type*} [Fintype ι] (x : ι → Plane) : ℝ :=
  HE (A.v ℓ) (triPoint ℓ) S x - HE (A.v ℓ) (triPoint ℓ) S (fun s : S => triPoint ℓ s.1) -
    A.mu * ((Fintype.card ι : ℝ) - S.card)

lemma tsum_fr {F : ℤ × ℤ → ℝ} (hF : Summable F) (S : Finset (ℤ × ℤ)) :
    ∑' p : Fr S, F p.1 = ∑' p, F p - ∑ p ∈ S, F p := by
  rw [← hF.sum_add_tsum_subtype_compl S]; ring

open Classical in
/-- The excess identity for frozen boundary conditions. -/
theorem identity (hℓ : 0 < ℓ) (S : Finset (ℤ × ℤ)) {ι : Type*} [Fintype ι] (x : ι → Plane) :
    2 * A.exc ℓ S x = (∑ i, ∑ j, if j = i then 0 else A.w ℓ (x i - x j)) +
      2 * ∑ i, ∑' p : Fr S, A.w ℓ (x i - triPoint ℓ p.1) + A.Psi ℓ S x := by
  have a1 : ∑ i, ∑ j, A.v ℓ (x i - x j) = (∑ i, ∑ j, if j = i then 0 else A.w ℓ (x i - x j)) +
      ∑ i, ∑ j, A.h ℓ (x i - x j) - Fintype.card ι * A.P.f 0 := by
    have e : ∀ i j, A.v ℓ (x i - x j) = (if j = i then 0 else A.w ℓ (x i - x j)) +
        A.h ℓ (x i - x j) - if j = i then A.P.f 0 else 0 := by
      intro i j
      by_cases hij : j = i
      · subst hij; simp [v_zero, h_zero]
      · rw [if_neg hij, if_neg hij, w]; ring
    simp only [e, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_ite_eq',
      Finset.mem_univ, if_true, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have a2 : ∀ i, ∑' p : Fr S, A.v ℓ (x i - triPoint ℓ p.1) =
      ∑' p : Fr S, A.w ℓ (x i - triPoint ℓ p.1) +
        (A.P.g 0 - ∑ s ∈ S, A.h ℓ (x i - triPoint ℓ s)) := by
    intro i
    have h1 := A.summable_v hℓ (x i)
    have h2 := A.summable_h hℓ (x i)
    have h3 : Summable fun p : ℤ × ℤ => A.w ℓ (x i - triPoint ℓ p) := h1.sub h2
    have h4 : Summable fun p : Fr S => A.w ℓ (x i - triPoint ℓ p.1) := h3.subtype _
    have h5 : Summable fun p : Fr S => A.h ℓ (x i - triPoint ℓ p.1) := h2.subtype _
    rw [← A.tsum_h hℓ (x i), ← tsum_fr h2 S, ← h4.tsum_add h5]
    refine tsum_congr fun p => ?_
    rw [w, sub_add_cancel]
  have a3 : ∑ s : S, ∑ s' : S, A.v ℓ (triPoint ℓ s.1 - triPoint ℓ s'.1) =
      ∑ s ∈ S, ∑ s' ∈ S, A.h ℓ (triPoint ℓ s - triPoint ℓ s') - S.card * A.P.f 0 := by
    have e : ∀ p q : ℤ × ℤ, A.v ℓ (triPoint ℓ p - triPoint ℓ q) =
        A.h ℓ (triPoint ℓ p - triPoint ℓ q) - if q = p then A.P.f 0 else 0 := by
      intro p q
      by_cases hpq : q = p
      · subst hpq; simp [v_zero, h_zero]
      · rw [if_neg hpq, sub_zero, A.v_lattice hℓ (Ne.symm hpq)]
    have e2 : ∀ s : S, ∑ s' : S, A.v ℓ (triPoint ℓ s.1 - triPoint ℓ s'.1) =
        ∑ s' ∈ S, A.v ℓ (triPoint ℓ s.1 - triPoint ℓ s') := fun s =>
      Finset.sum_coe_sort S fun q => A.v ℓ (triPoint ℓ s.1 - triPoint ℓ q)
    simp only [e2]
    rw [Finset.sum_coe_sort S fun p => ∑ s' ∈ S, A.v ℓ (triPoint ℓ p - triPoint ℓ s')]
    simp only [e, Finset.sum_sub_distrib]
    congr 1
    rw [Finset.sum_congr rfl fun p hp => by rw [Finset.sum_ite_eq', if_pos hp], Finset.sum_const,
      nsmul_eq_mul]
  have a4 : ∑ s : S, ∑' p : Fr S, A.v ℓ (triPoint ℓ s.1 - triPoint ℓ p.1) =
      S.card * A.P.g 0 - ∑ s ∈ S, ∑ s' ∈ S, A.h ℓ (triPoint ℓ s - triPoint ℓ s') := by
    have e : ∀ s : S, ∑' p : Fr S, A.v ℓ (triPoint ℓ s.1 - triPoint ℓ p.1) =
        A.P.g 0 - ∑ s' ∈ S, A.h ℓ (triPoint ℓ s.1 - triPoint ℓ s') := by
      intro s
      have h2 := A.summable_h hℓ (triPoint ℓ s.1)
      rw [← A.tsum_h hℓ (triPoint ℓ s.1), ← tsum_fr h2 S]
      refine tsum_congr fun p => A.v_lattice hℓ fun h => p.2 ?_
      rw [← h]; exact s.2
    simp only [e]
    rw [Finset.sum_coe_sort S fun p => A.P.g 0 - ∑ s' ∈ S, A.h ℓ (triPoint ℓ p - triPoint ℓ s'),
      Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
  unfold exc HE Psi mu
  simp only [a2, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul]
  rw [a1, a3, a4]
  ring

lemma sum_split (S : Finset (ℤ × ℤ)) {ι : Type*} [Fintype ι] (x : ι → Plane) (F : Plane → ℝ) :
    ∑ k : ι ⊕ S, Sum.elim (fun _ => (1 : ℝ)) (fun _ => -1) k *
      F (Sum.elim x (fun s : S => triPoint ℓ s.1) k) =
    ∑ i, F (x i) - ∑ s ∈ S, F (triPoint ℓ s) := by
  rw [Fintype.sum_sum_type]
  simp only [Sum.elim_inl, Sum.elim_inr, one_mul, neg_one_mul, Finset.sum_neg_distrib]
  rw [Finset.sum_coe_sort S fun s => F (triPoint ℓ s)]
  ring

/-- `Ψ` is the quadratic form at the family with weights `±1`. -/
lemma Psi_eq (S : Finset (ℤ × ℤ)) {ι : Type*} [Fintype ι] (x : ι → Plane) :
    A.Psi ℓ S x = ∑ k : ι ⊕ S, ∑ l : ι ⊕ S,
      Sum.elim (fun _ => (1 : ℝ)) (fun _ => -1) k * Sum.elim (fun _ => (1 : ℝ)) (fun _ => -1) l *
        A.h ℓ (Sum.elim x (fun s : S => triPoint ℓ s.1) k -
          Sum.elim x (fun s : S => triPoint ℓ s.1) l) := by
  have inner := fun y : Plane => sum_split (ℓ := ℓ) S x fun z => A.h ℓ (y - z)
  simp only [mul_assoc, ← Finset.mul_sum]
  simp only [inner]
  rw [sum_split (ℓ := ℓ) S x fun y => ∑ i, A.h ℓ (y - x i) - ∑ s ∈ S, A.h ℓ (y - triPoint ℓ s)]
  unfold Psi
  simp only [Finset.sum_sub_distrib]
  have : ∑ s ∈ S, ∑ i, A.h ℓ (triPoint ℓ s - x i) = ∑ i, ∑ s ∈ S, A.h ℓ (x i - triPoint ℓ s) := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun s _ => A.h_sub_comm _ _
  rw [this]; ring

lemma Psi_nonneg (hℓ : 0 < ℓ) (S : Finset (ℤ × ℤ)) {ι : Type*} [Fintype ι] (x : ι → Plane) :
    0 ≤ A.Psi ℓ S x := by
  rw [Psi_eq]; exact A.psd hℓ _ _

/-- Pairs of distinct points contribute nonnegatively, so the excess is nonnegative. -/
lemma exc_nonneg (hℓ : 0 < ℓ) (S : Finset (ℤ × ℤ)) {ι : Type*} [Fintype ι] {x : ι → Plane}
    (hx : Function.Injective x) (hS : ∀ i, ∀ p, p ∉ S → x i ≠ triPoint ℓ p) :
    0 ≤ A.exc ℓ S x := by
  classical
  have h := A.identity hℓ S x
  have h1 : 0 ≤ ∑ i, ∑ j, if j = i then 0 else A.w ℓ (x i - x j) := by
    refine Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => ?_
    split
    · exact le_rfl
    · rename_i hij
      exact sub_nonneg.mpr (A.h_le_v hℓ (sub_ne_zero.mpr fun e => hij (hx e).symm))
  have h2 : 0 ≤ ∑ i, ∑' p : Fr S, A.w ℓ (x i - triPoint ℓ p.1) :=
    Finset.sum_nonneg fun i _ => tsum_nonneg fun p =>
      sub_nonneg.mpr (A.h_le_v hℓ (sub_ne_zero.mpr (hS i p.1 p.2)))
  linarith [A.Psi_nonneg hℓ S x]

/-- The large sieve for a signed family. -/
lemma sieve (hℓ : 0 < ℓ) {J T : Type*} [Fintype J] [Fintype T] (m : J → ℝ) (y : J → Plane)
    (t : T → Plane) {Λ : ℝ} (hΛ : 0 ≤ Λ) (hrow : ∀ i, ∑ k, |A.h ℓ (t i - t k)| ≤ Λ) :
    ∑ i, (∑ j, m j * A.h ℓ (t i - y j)) ^ 2 ≤
      Λ * ∑ j, ∑ k, m j * m k * A.h ℓ (y j - y k) := by
  set G : T → ℝ := fun i => ∑ j, m j * A.h ℓ (t i - y j) with hG
  set B : ℝ := ∑ i, G i ^ 2 with hB
  set Q : ℝ := ∑ j, ∑ k, m j * m k * A.h ℓ (y j - y k) with hQ
  have hB0 : 0 ≤ B := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hAA : ∑ i, ∑ k, G i * G k * A.h ℓ (t i - t k) ≤ Λ * B := by
    have h1 : ∀ i k, G i * G k * A.h ℓ (t i - t k) ≤
        G i ^ 2 * |A.h ℓ (t i - t k)| / 2 + G k ^ 2 * |A.h ℓ (t i - t k)| / 2 := by
      intro i k
      have h2 : G i * G k * A.h ℓ (t i - t k) ≤ |G i| * |G k| * |A.h ℓ (t i - t k)| := by
        rw [← abs_mul, ← abs_mul]; exact le_abs_self _
      have h3 := mul_le_mul_of_nonneg_right (two_mul_le_add_sq |G i| |G k|)
        (abs_nonneg (A.h ℓ (t i - t k)))
      rw [sq_abs, sq_abs] at h3
      linarith
    have h4 : ∑ i, ∑ k, G i ^ 2 * |A.h ℓ (t i - t k)| / 2 ≤ Λ * B / 2 := by
      rw [hB, Finset.mul_sum, Finset.sum_div]
      refine Finset.sum_le_sum fun i _ => ?_
      rw [← Finset.sum_div, ← Finset.mul_sum, mul_comm Λ]
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (hrow i) (sq_nonneg _))
        two_pos.le
    have h5 : ∑ i, ∑ k, G k ^ 2 * |A.h ℓ (t i - t k)| / 2 =
        ∑ i, ∑ k, G i ^ 2 * |A.h ℓ (t i - t k)| / 2 := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => by rw [A.h_sub_comm]
    refine (Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun k _ => h1 i k).trans ?_
    simp only [Finset.sum_add_distrib]
    rw [h5]; linarith
  have key : ∀ s : ℝ, 0 ≤ s ^ 2 * (Λ * B) - 2 * s * B + Q := by
    intro s
    have h := A.psd hℓ (Sum.elim (fun i => -s * G i) m) (Sum.elim t y)
    simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, Finset.sum_add_distrib] at h
    have c1 : ∑ i, ∑ k, -s * G i * (-s * G k) * A.h ℓ (t i - t k) =
        s ^ 2 * ∑ i, ∑ k, G i * G k * A.h ℓ (t i - t k) := by
      simp only [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => by ring
    have c2 : ∑ i, ∑ j, -s * G i * m j * A.h ℓ (t i - y j) = -s * B := by
      rw [hB, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      have e : ∑ j, m j * A.h ℓ (t i - y j) = G i := rfl
      simp only [mul_assoc (-s * G i)]
      rw [← Finset.mul_sum, e]; ring
    have c3 : ∑ j, ∑ i, m j * (-s * G i) * A.h ℓ (y j - t i) = -s * B := by
      rw [← c2, Finset.sum_comm]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
        rw [A.h_sub_comm]; ring
    rw [c1, c2, c3] at h
    have := mul_le_mul_of_nonneg_left hAA (sq_nonneg s)
    linarith
  rcases hΛ.eq_or_lt with h0 | h0
  · rw [← h0, zero_mul]
    by_contra hc
    have hc := not_le.mp hc
    have h1 := key ((|Q| + 1) / B)
    rw [← h0, zero_mul, mul_zero, zero_sub, mul_div_assoc', div_mul_cancel₀ _ hc.ne'] at h1
    linarith [le_abs_self Q, abs_nonneg Q]
  · have h1 := key Λ⁻¹
    have e : Λ⁻¹ ^ 2 * (Λ * B) = Λ⁻¹ * B := by field_simp
    rw [e] at h1
    have h2 := mul_nonneg h0.le (show 0 ≤ Q - Λ⁻¹ * B by linarith)
    rw [mul_sub, ← mul_assoc, mul_inv_cancel₀ h0.ne', one_mul] at h2
    linarith

end FPair

end LJ.Local
