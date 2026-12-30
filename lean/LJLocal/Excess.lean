import LJLocal.Gap
import LJLocal.Statement
import LJ.Energy

/-!
# The excess identity, the large sieve, and the hexagonal-point proposition
-/

open MeasureTheory Filter Topology
open scoped Real

namespace LJ.Local

open LJ
open OAI.SharpPlanar (b b_pos hexNat firstShell Node)

/-! ### Positive semidefiniteness with real weights -/

lemma sum_exp_weighted {N : ℕ} (c : Fin N → ℝ) (u : Fin N → Plane) (ξ : Plane) :
    ∑ i, ∑ j, ((c i * c j : ℝ) : ℂ) *
        Complex.exp (2 * π * Complex.I * (inner ℝ (u j - u i) ξ : ℝ)) =
      (Complex.normSq (∑ j, (c j : ℂ) *
        Complex.exp (2 * π * Complex.I * (inner ℝ (u j) ξ : ℝ))) : ℂ) := by
  rw [Complex.normSq_eq_conj_mul_self, map_sum, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => ?_))
  have : Complex.exp (2 * π * Complex.I * (inner ℝ (u j - u i) ξ : ℝ)) =
      (starRingEnd ℂ) (Complex.exp (2 * π * Complex.I * (inner ℝ (u i) ξ : ℝ))) *
        Complex.exp (2 * π * Complex.I * (inner ℝ (u j) ξ : ℝ)) := by
    rw [← Complex.exp_conj, ← Complex.exp_add]
    congr 1
    rw [inner_sub_left]
    simp only [map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I]
    push_cast
    ring
  rw [this, map_mul, Complex.conj_ofReal]
  push_cast
  ring

lemma psd_pair (P : RadialPair) (hg : ∀ y, 0 ≤ y → 0 ≤ P.g y) {N : ℕ} (c : Fin N → ℝ)
    (u : Fin N → Plane) : 0 ≤ ∑ i, ∑ j, c i * c j * P.f (b * ‖u j - u i‖ ^ 2) := by
  have hi : ∀ x : Plane, Integrable (fun ξ : Plane =>
      Complex.exp (2 * π * Complex.I * (inner ℝ x ξ : ℝ)) * (P.g (b * ‖ξ‖ ^ 2) : ℂ)) := by
    intro x
    have h := P.integrable_fourier_fx
    rw [P.fourier_fx] at h
    refine h.bdd_mul (c := 1) ?_ (Filter.Eventually.of_forall fun ξ => ?_)
    · exact (by fun_prop : Continuous fun ξ : Plane =>
        Complex.exp (2 * π * Complex.I * (inner ℝ x ξ : ℝ))).aestronglyMeasurable
    · have h0 : (2 * π * Complex.I * (inner ℝ x ξ : ℝ)).re = 0 := by
        simp [Complex.mul_re, Complex.mul_im]
      rw [Complex.norm_exp, h0, Real.exp_zero]
  set S : Plane → ℂ := fun ξ => ∑ j, (c j : ℂ) *
    Complex.exp (2 * π * Complex.I * (inner ℝ (u j) ξ : ℝ)) with hS
  have key : ((∑ i, ∑ j, c i * c j * P.f (b * ‖u j - u i‖ ^ 2) : ℝ) : ℂ) =
      ((∫ ξ : Plane, P.g (b * ‖ξ‖ ^ 2) * Complex.normSq (S ξ) : ℝ) : ℂ) := by
    rw [← integral_complex_ofReal]
    push_cast
    have h1 : ∀ i j : Fin N, (P.f (b * ‖u j - u i‖ ^ 2) : ℂ) = ∫ ξ : Plane,
        Complex.exp (2 * π * Complex.I * (inner ℝ (u j - u i) ξ : ℝ)) *
          (P.g (b * ‖ξ‖ ^ 2) : ℂ) := fun i j => P.inversion (u j - u i)
    simp_rw [h1, ← integral_const_mul]
    have h2 : ∀ i : Fin N, ∑ j : Fin N, ∫ ξ : Plane, (c i : ℂ) * (c j : ℂ) *
          (Complex.exp (2 * π * Complex.I * (inner ℝ (u j - u i) ξ : ℝ)) *
            (P.g (b * ‖ξ‖ ^ 2) : ℂ)) =
        ∫ ξ : Plane, ∑ j : Fin N, (c i : ℂ) * (c j : ℂ) *
          (Complex.exp (2 * π * Complex.I * (inner ℝ (u j - u i) ξ : ℝ)) *
            (P.g (b * ‖ξ‖ ^ 2) : ℂ)) :=
      fun i => (integral_finsetSum Finset.univ (fun j _ => (hi _).const_mul _)).symm
    simp_rw [h2]
    rw [← integral_finsetSum Finset.univ
      (fun i _ => integrable_finsetSum Finset.univ (fun j _ => (hi _).const_mul _))]
    refine integral_congr_ae (Filter.Eventually.of_forall fun ξ => ?_)
    have := sum_exp_weighted c u ξ
    simp only [Complex.ofReal_mul] at this
    change _ = (P.g (b * ‖ξ‖ ^ 2) : ℂ) * (Complex.normSq (S ξ) : ℂ)
    rw [hS]
    simp only
    rw [← this, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    ring
  have key' : ∑ i, ∑ j, c i * c j * P.f (b * ‖u j - u i‖ ^ 2) =
      ∫ ξ : Plane, P.g (b * ‖ξ‖ ^ 2) * Complex.normSq (S ξ) := by exact_mod_cast key
  rw [key']
  exact integral_nonneg fun ξ =>
    mul_nonneg (hg _ (mul_nonneg b_pos.le (sq_nonneg _))) (Complex.normSq_nonneg _)

/-! ### The auxiliary function in physical coordinates -/

/-- `h` in physical coordinates. -/
noncomputable def hf (D : AuxData) (z : Plane) : ℝ := D.main.f (‖z‖ ^ 2 / aLJ ^ 2)

lemma hf_zero (D : AuxData) : hf D 0 = -2 * eTri := by
  simp [hf, D.f_zero]

lemma hf_neg (D : AuxData) (z : Plane) : hf D (-z) = hf D z := by simp [hf]

lemma hf_sub_comm (D : AuxData) (u v : Plane) : hf D (u - v) = hf D (v - u) := by
  rw [← hf_neg, neg_sub]

lemma hf_le (D : AuxData) {z : Plane} (hz : z ≠ 0) : hf D z ≤ V ‖z‖ := by
  have ha := aLJ_pos
  have hs : 0 < ‖z‖ ^ 2 / aLJ ^ 2 := by
    have := norm_pos_iff.mpr hz
    positivity
  have e : V ‖z‖ = W (‖z‖ ^ 2 / aLJ ^ 2) := V_eq_W (by field_simp)
  rw [e]; exact D.le_W _ hs

lemma abs_hf_le (D : AuxData) : ∃ C : ℝ, 0 < C ∧ ∀ z : Plane,
    |hf D z| ≤ C * ((1 + ‖z‖ ^ 2) ^ 3)⁻¹ := by
  have ha := aLJ_pos
  have hC := D.main.C_nonneg
  refine ⟨(D.main.C + 1) * (1 + aLJ ^ 2) ^ 3, by positivity, fun z => ?_⟩
  set s := ‖z‖ ^ 2 / aLJ ^ 2 with hs
  have hs0 : 0 ≤ s := by positivity
  refine (D.main.bound_f s hs0).trans ?_
  have h1 : 1 + ‖z‖ ^ 2 ≤ (1 + aLJ ^ 2) * (1 + s) := by
    have e : aLJ ^ 2 * s = ‖z‖ ^ 2 := by rw [hs]; field_simp
    nlinarith [sq_nonneg aLJ]
  have h2 := pow_le_pow_left₀ (by positivity) h1 3
  rw [mul_pow] at h2
  rw [← div_eq_mul_inv, div_le_div_iff₀ (by positivity) (by positivity)]
  calc D.main.C * (1 + ‖z‖ ^ 2) ^ 3
      ≤ D.main.C * ((1 + aLJ ^ 2) ^ 3 * (1 + s) ^ 3) := mul_le_mul_of_nonneg_left h2 hC
    _ ≤ (D.main.C + 1) * ((1 + aLJ ^ 2) ^ 3 * (1 + s) ^ 3) :=
        mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    _ = (D.main.C + 1) * (1 + aLJ ^ 2) ^ 3 * (1 + s) ^ 3 := by ring

lemma psd_hf (D : AuxData) {N : ℕ} (c : Fin N → ℝ) (x : Fin N → Plane) :
    0 ≤ ∑ i, ∑ j, c i * c j * hf D (x i - x j) := by
  have h := psd_pair D.main D.g_nonneg c (fun i => lam⁻¹ • x i)
  refine h.trans_eq (Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_)
  congr 1
  rw [hf_sub_comm]
  unfold hf
  congr 1
  rw [← smul_sub, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, inv_pow, lam_sq]
  have := b_pos.ne'
  have := aLJ_pos.ne'
  field_simp

/-! ### The identity -/

/-- Local defect of particle `i`. -/
noncomputable def phi (D : AuxData) {N : ℕ} (x : Fin N → Plane) (i : Fin N) : ℝ :=
  ∑ j ∈ Finset.univ.erase i, (V ‖x i - x j‖ - hf D (x i - x j))

/-- The field of the auxiliary function. -/
noncomputable def Gf (D : AuxData) {N : ℕ} (x : Fin N → Plane) (i : Fin N) : ℝ :=
  ∑ j, hf D (x i - x j)

/-- The Fourier term. -/
noncomputable def Psi (D : AuxData) {N : ℕ} (x : Fin N → Plane) : ℝ := ∑ i, Gf D x i

lemma Psi_nonneg (D : AuxData) {N : ℕ} (x : Fin N → Plane) : 0 ≤ Psi D x := by
  have := psd_hf D (fun _ => 1) x
  simpa [Psi, Gf] using this

lemma term_nonneg (D : AuxData) {N : ℕ} {x : Fin N → Plane} (hx : Function.Injective x)
    {i j : Fin N} (h : i ≠ j) : 0 ≤ V ‖x i - x j‖ - hf D (x i - x j) :=
  sub_nonneg.mpr (hf_le D (sub_ne_zero.mpr fun e => h (hx e)))

lemma phi_nonneg (D : AuxData) {N : ℕ} {x : Fin N → Plane} (hx : Function.Injective x)
    (i : Fin N) : 0 ≤ phi D x i :=
  Finset.sum_nonneg fun _ hj => term_nonneg D hx (Finset.ne_of_mem_erase hj).symm

lemma term_le_phi (D : AuxData) {N : ℕ} {x : Fin N → Plane} (hx : Function.Injective x)
    {i j : Fin N} (h : j ≠ i) : V ‖x i - x j‖ - hf D (x i - x j) ≤ phi D x i :=
  Finset.single_le_sum (f := fun j => V ‖x i - x j‖ - hf D (x i - x j))
    (fun _ hj => term_nonneg D hx (Finset.ne_of_mem_erase hj).symm)
    (Finset.mem_erase.mpr ⟨h, Finset.mem_univ _⟩)

lemma Gf_eq (D : AuxData) {N : ℕ} (x : Fin N → Plane) (i : Fin N) :
    Gf D x i = -2 * eTri + (∑ j ∈ Finset.univ.erase i, V ‖x i - x j‖) - phi D x i := by
  unfold Gf phi
  rw [Finset.sum_sub_distrib, ← Finset.add_sum_erase _ _ (Finset.mem_univ i), sub_self, hf_zero]
  ring

lemma sum_offdiag {N : ℕ} (x : Fin N → Plane) :
    ∑ i, ∑ j ∈ Finset.univ.erase i, V ‖x i - x j‖ = 2 * energy x := by
  rw [← sum_offdiag_eq_two_energy]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h0 : V ‖x i - x i‖ = 0 := by simp [V]
  rw [Finset.sum_erase (f := fun j => V ‖x i - x j‖) _ h0]
  refine Finset.sum_congr rfl fun j _ => ?_
  split
  · rename_i h; subst h; exact h0
  · rw [dist_eq_norm]

/-- `∑ φ + Ψ = 2 δ`. -/
lemma excess_identity (D : AuxData) {N : ℕ} (x : Fin N → Plane) :
    ∑ i, phi D x i + Psi D x = 2 * excess x := by
  unfold Psi excess
  simp only [Gf_eq]
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, sum_offdiag]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

lemma sum_phi_le (D : AuxData) {N : ℕ} (x : Fin N → Plane) : ∑ i, phi D x i ≤ 2 * excess x := by
  linarith [excess_identity D x, Psi_nonneg D x]

lemma excess_nonneg (D : AuxData) {N : ℕ} {x : Fin N → Plane} (hx : Function.Injective x) :
    0 ≤ excess x := by
  have := sum_phi_le D x
  have := Finset.sum_nonneg (s := Finset.univ) fun i _ => phi_nonneg D hx i
  linarith

/-- The large sieve. -/
lemma large_sieve (D : AuxData) {N : ℕ} (x : Fin N → Plane) (T : Finset (Fin N)) {Λ : ℝ}
    (hΛ : 0 ≤ Λ) (hrow : ∀ i ∈ T, ∑ j ∈ T, |hf D (x i - x j)| ≤ Λ) :
    ∑ i ∈ T, Gf D x i ^ 2 ≤ Λ * Psi D x := by
  classical
  set d : Fin N → ℝ := fun i => if i ∈ T then Gf D x i else 0 with hd
  set B : (Fin N → ℝ) → (Fin N → ℝ) → ℝ := fun c e => ∑ i, ∑ j, c i * e j * hf D (x i - x j)
    with hB
  have h11 : B 1 1 = Psi D x := by simp [hB, Psi, Gf]
  have hsym : ∀ c e, B c e = B e c := by
    intro c e
    simp only [hB]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [hf_sub_comm, mul_comm (c j)]
  have h1d : B 1 d = ∑ i ∈ T, Gf D x i ^ 2 := by
    rw [hsym]
    have : B d 1 = ∑ i, d i * Gf D x i := by
      simp only [hB, Pi.one_apply, mul_one, Gf, Finset.mul_sum]
    rw [this]
    simp only [hd, ite_mul, zero_mul]
    rw [Finset.sum_ite_mem, Finset.univ_inter]
    exact Finset.sum_congr rfl fun i _ => (sq _).symm
  have hquad : ∀ t : ℝ, 0 ≤ B 1 1 * (t * t) + (2 * B 1 d) * t + B d d := by
    intro t
    have h := psd_hf D (fun i => d i + t) x
    have e : ∑ i, ∑ j, (d i + t) * (d j + t) * hf D (x i - x j) =
        B d d + t * B d 1 + t * B 1 d + t * t * B 1 1 := by
      simp only [hB, Pi.one_apply, mul_one, one_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    rw [e, hsym d 1] at h
    linarith
  have hdis := discrim_le_zero hquad
  unfold discrim at hdis
  have hdd : B d d ≤ Λ * ∑ i ∈ T, Gf D x i ^ 2 := by
    have e : B d d = ∑ i ∈ T, ∑ j ∈ T, Gf D x i * Gf D x j * hf D (x i - x j) := by
      simp only [hB, hd, ite_mul, zero_mul, mul_ite, mul_zero]
      rw [← Finset.sum_subset (Finset.subset_univ T)]
      · refine Finset.sum_congr rfl fun i hi => ?_
        rw [← Finset.sum_subset (Finset.subset_univ T)]
        · exact Finset.sum_congr rfl fun j hj => by simp [hi, hj]
        · intro j _ hj; simp [hj]
      · intro i _ hi
        exact Finset.sum_eq_zero fun j _ => by simp [hi]
    have h1 : B d d ≤ ∑ i ∈ T, ∑ j ∈ T,
        (Gf D x i ^ 2 * |hf D (x i - x j)| / 2 + Gf D x j ^ 2 * |hf D (x i - x j)| / 2) := by
      rw [e]
      refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
      refine (le_abs_self _).trans ?_
      rw [abs_mul, abs_mul]
      have := two_mul_le_add_sq (|Gf D x i|) (|Gf D x j|)
      rw [sq_abs, sq_abs] at this
      have h2 := mul_le_mul_of_nonneg_right this (abs_nonneg (hf D (x i - x j)))
      linarith
    have h2 : ∑ i ∈ T, ∑ j ∈ T, Gf D x j ^ 2 * |hf D (x i - x j)| / 2 =
        ∑ i ∈ T, ∑ j ∈ T, Gf D x i ^ 2 * |hf D (x i - x j)| / 2 := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by rw [hf_sub_comm]
    have h3 : ∑ i ∈ T, ∑ j ∈ T, Gf D x i ^ 2 * |hf D (x i - x j)| / 2 ≤
        Λ * (∑ i ∈ T, Gf D x i ^ 2) / 2 := by
      rw [Finset.mul_sum, Finset.sum_div]
      refine Finset.sum_le_sum fun i hi => ?_
      rw [← Finset.sum_div, ← Finset.mul_sum, mul_comm Λ]
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (hrow i hi) (sq_nonneg _))
        two_pos.le
    simp only [Finset.sum_add_distrib] at h1
    linarith
  have hS : 0 ≤ ∑ i ∈ T, Gf D x i ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hP := Psi_nonneg D x
  rcases hS.lt_or_eq with h | h
  swap
  · rw [← h]; exact mul_nonneg hΛ hP
  refine le_of_mul_le_mul_left ?_ h
  rw [h1d, h11] at hdis
  have := mul_le_mul_of_nonneg_left hdd hP
  nlinarith

/-! ### The hexagonal-point proposition -/

/-- Away from the positive integers, `w = V - h` is bounded below on `(0, S]`. -/
lemma eta_exists (D : AuxData) {τ : ℝ} (hτ : 0 < τ) (S : ℝ) :
    ∃ η : ℝ, 0 < η ∧ ∀ s, 0 < s → s ≤ S → W s - D.main.f s < η →
      ∃ n : ℕ, 1 ≤ n ∧ |s - n| < τ := by
  have ha := aLJ_pos
  have hC := D.main.C_nonneg
  set C := D.main.C with hCd
  set s0 : ℝ := min 1 ((aLJ ^ 6 * (C + 3))⁻¹) with hs0
  have hs00 : 0 < s0 := lt_min one_pos (by positivity)
  have hsmall : ∀ s, 0 < s → s ≤ s0 → 1 ≤ W s - D.main.f s := by
    intro s hs hss
    have h1 : s ≤ 1 := hss.trans (min_le_left _ _)
    have h2 : s ≤ (aLJ ^ 6 * (C + 3))⁻¹ := hss.trans (min_le_right _ _)
    have h3 : s ^ 3 ≤ (aLJ ^ 6 * (C + 3))⁻¹ := by
      refine le_trans ?_ h2
      have := pow_le_pow_of_le_one hs.le h1 (show 1 ≤ 3 by norm_num)
      simpa using this
    set t : ℝ := (aLJ ^ 6 * s ^ 3)⁻¹ with ht
    have ht1 : C + 3 ≤ t := by
      have h4 := mul_le_mul_of_nonneg_left h3 (show 0 ≤ aLJ ^ 6 by positivity)
      have h5 : aLJ ^ 6 * (aLJ ^ 6 * (C + 3))⁻¹ = (C + 3)⁻¹ := by
        rw [mul_inv, ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ ha.ne'), one_mul]
      rw [h5] at h4
      rw [ht]
      have := inv_anti₀ (by positivity) h4
      rwa [inv_inv] at this
    have hW : W s = t ^ 2 - 2 * t := by
      rw [W_eq]
      rw [ht, inv_pow, mul_pow, ← pow_mul, ← pow_mul, mul_inv, mul_inv]
      ring
    have hf : D.main.f s ≤ C := by
      refine (le_abs_self _).trans ((D.main.bound_f s hs.le).trans ?_)
      exact div_le_self hC (one_le_pow₀ (by linarith))
    rw [hW]
    nlinarith
  set K : Set ℝ := Set.Icc s0 S ∩ ⋂ n : ℕ, {s | 1 ≤ n → τ ≤ |s - n|} with hK
  have hKc : IsCompact K := by
    refine isCompact_Icc.inter_right (isClosed_iInter fun n => ?_)
    by_cases hn : 1 ≤ n
    · simp only [hn, forall_const]
      exact isClosed_le continuous_const (by fun_prop)
    · simp [hn]
  have hcont : ContinuousOn (fun s => W s - D.main.f s) K := by
    refine ContinuousOn.sub (fun s hs => ?_) D.main.continuous_f.continuousOn
    have : 0 < s := lt_of_lt_of_le hs00 hs.1.1
    exact (hasDerivAt_W this.ne').continuousAt.continuousWithinAt
  have hpos : ∀ s ∈ K, 0 < W s - D.main.f s := by
    intro s hs
    have hs' : 0 < s := lt_of_lt_of_le hs00 hs.1.1
    refine sub_pos.mpr (lt_of_le_of_ne (D.le_W s hs') (fun e => ?_))
    obtain ⟨n, hn⟩ := D.eq_W s hs' e
    have h1 := Set.mem_iInter.mp hs.2 n.val n.property.1
    rw [hn, sub_self, abs_zero] at h1
    linarith
  have key : ∃ η : ℝ, 0 < η ∧ η ≤ 1 ∧ ∀ s ∈ K, η ≤ W s - D.main.f s := by
    rcases K.eq_empty_or_nonempty with h | h
    · exact ⟨1, one_pos, le_rfl, by simp [h]⟩
    · obtain ⟨t, htK, hmin⟩ := hKc.exists_isMinOn h hcont
      refine ⟨min 1 (W t - D.main.f t), lt_min one_pos (hpos t htK), min_le_left _ _,
        fun s hs => (min_le_right _ _).trans (hmin hs)⟩
  obtain ⟨η, hη, hη1, hηK⟩ := key
  refine ⟨η, hη, fun s hs hsS hlt => ?_⟩
  by_contra hcon
  push Not at hcon
  by_cases h : s ≤ s0
  · linarith [hsmall s hs h]
  · have : s ∈ K := ⟨⟨(not_le.mp h).le, hsS⟩, Set.mem_iInter.mpr fun n hn => hcon n hn⟩
    linarith [hηK s this]

open Classical in
/-- Proposition H: all but `O(δ)` particles are approximately hexagonal. -/
theorem nonhex_le (D : AuxData) {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1 / 20) :
    ∃ K : ℝ, 0 < K ∧ ∀ (N : ℕ) (x : Fin N → Plane), Function.Injective x →
      ((Finset.univ.filter fun i => ¬ IsHex δ x i).card : ℝ) ≤ K * excess x := by
  have ha := aLJ_pos
  have ha2 : 0 < aLJ ^ 2 := by positivity
  obtain ⟨τ0, c, hτ0, hc, hgap⟩ := gap D hδ hδ1
  obtain ⟨CV, hCV, hV⟩ := abs_V_le
  obtain ⟨Ch, hCh, hh⟩ := abs_hf_le D
  obtain ⟨Kp, hKp, hsum3, htail, hcount⟩ := packing_all (show 0 < aLJ / 2 by positivity)
  set τ := min τ0 (1 / 2) with hτ
  have hτp : 0 < τ := lt_min hτ0 (by norm_num)
  set L : ℝ := max (2 * aLJ) (Real.sqrt (4 * CV * Kp / c)) with hL
  have hL2a : 2 * aLJ ≤ L := le_max_left _ _
  have hL0 : 0 ≤ L := le_trans (by positivity) hL2a
  have hLtail : CV * (Kp / (1 + L ^ 2)) ≤ c / 4 := by
    have h1 : 4 * CV * Kp / c ≤ L ^ 2 := by
      have h2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) (le_max_right (2 * aLJ)
        (Real.sqrt (4 * CV * Kp / c))) 2
      rwa [Real.sq_sqrt (by positivity)] at h2
    rw [div_le_iff₀ hc] at h1
    rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  set S : ℝ := max 1 (4 * L ^ 2 / aLJ ^ 2) with hS
  obtain ⟨η0, hη0, heta⟩ := eta_exists D hτp S
  set η := min η0 (c / 4) with hη
  have hηp : 0 < η := lt_min hη0 (by positivity)
  set M : ℝ := Kp * (1 + L ^ 2) ^ 2 with hM
  have hM0 : 0 ≤ M := by positivity
  refine ⟨2 / η * (1 + M + 4 * CV * Kp / c) + 32 * (Ch * Kp) / c ^ 2, by positivity,
    fun N x hx => ?_⟩
  have hex0 := excess_nonneg D hx
  set A : Finset (Fin N) := Finset.univ.filter fun i => η ≤ phi D x i with hA
  set Y : Finset (Fin N) := Finset.univ.filter fun i => ∀ j ∈ A, L < ‖x j - x i‖ with hY
  have hAcard : (A.card : ℝ) ≤ 2 / η * excess x := by
    have h1 : (A.card : ℝ) * η ≤ ∑ i ∈ A, phi D x i := by
      have := Finset.card_nsmul_le_sum A (phi D x) η (fun i hi => (Finset.mem_filter.mp hi).2)
      rwa [nsmul_eq_mul] at this
    have h2 : ∑ i ∈ A, phi D x i ≤ ∑ i, phi D x i :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
        (fun i _ _ => phi_nonneg D hx i)
    have h3 := sum_phi_le D x
    rw [div_mul_eq_mul_div, le_div_iff₀ hηp]
    linarith
  -- separation away from `A`
  have hsep : ∀ i j, i ∉ A → i ≠ j → aLJ / 2 ≤ ‖x i - x j‖ := by
    intro i j hi hij
    have hpos : 0 < ‖x i - x j‖ := norm_pos_iff.mpr (sub_ne_zero.mpr fun e => hij (hx e))
    set s := ‖x i - x j‖ ^ 2 / aLJ ^ 2 with hs
    have hs0 : 0 < s := by positivity
    have hs14 : 1 / 4 ≤ s := by
      by_cases h : s ≤ S
      · have hphi : phi D x i < η := by
          have := fun h => hi (Finset.mem_filter.mpr ⟨Finset.mem_univ i, h⟩)
          exact not_le.mp this
        have h1 := term_le_phi D hx hij.symm
        have e : V ‖x i - x j‖ = W s := V_eq_W (by rw [hs]; field_simp)
        rw [e] at h1
        obtain ⟨n, hn, h2⟩ := heta s hs0 h (lt_of_le_of_lt h1
          (lt_of_lt_of_le hphi (min_le_left _ _)))
        have h3 : (1 : ℝ) ≤ n := by exact_mod_cast hn
        have h4 := (abs_lt.mp h2).1
        have h5 : τ ≤ 1 / 2 := min_le_right _ _
        linarith
      · have : (1 : ℝ) ≤ S := le_max_left _ _
        linarith [not_le.mp h]
    refine (pow_le_pow_iff_left₀ (by positivity) hpos.le two_ne_zero).mp ?_
    rw [hs, le_div_iff₀ ha2] at hs14
    linarith [show (aLJ / 2) ^ 2 = 1 / 4 * aLJ ^ 2 by ring]
  have hsepset : ∀ T : Finset (Fin N), (∀ i ∈ T, i ∉ A) → Sep (aLJ / 2) x T :=
    fun T hT i hi j _ hij => hsep i j (hT i hi) hij
  have hYA : ∀ i ∈ Y, i ∉ A := by
    intro i hi hiA
    have := (Finset.mem_filter.mp hi).2 i hiA
    rw [sub_self, norm_zero] at this
    linarith
  -- the complement of `Y`
  have hYc : ((Finset.univ \ Y).card : ℝ) ≤ (1 + M) * A.card := by
    set F : Fin N → Finset (Fin N) := fun j =>
      Finset.univ.filter fun i => i ∉ A ∧ ‖x i - x j‖ ≤ L with hF
    have hsub : Finset.univ \ Y ⊆ A ∪ A.biUnion F := by
      intro i hi
      rw [Finset.mem_sdiff, hY, Finset.mem_filter] at hi
      by_cases hiA : i ∈ A
      · exact Finset.mem_union_left _ hiA
      have h1 : ¬ ∀ j ∈ A, L < ‖x j - x i‖ := fun h => hi.2 ⟨Finset.mem_univ _, h⟩
      push Not at h1
      obtain ⟨j, hj, h2⟩ := h1
      refine Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨j, hj, ?_⟩)
      rw [hF, Finset.mem_filter, norm_sub_rev]
      exact ⟨Finset.mem_univ _, hiA, h2⟩
    have hFc : ∀ j ∈ A, ((F j).card : ℝ) ≤ M := by
      intro j _
      exact hcount (F j) x (hsepset _ (fun i hi => (Finset.mem_filter.mp hi).2.1)) (x j) L hL0
        (fun i hi => (Finset.mem_filter.mp hi).2.2)
    have h1 := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    have h2 := h1.trans (Nat.add_le_add_left Finset.card_biUnion_le _)
    have h3 : ((Finset.univ \ Y).card : ℝ) ≤ A.card + ∑ j ∈ A, ((F j).card : ℝ) := by
      exact_mod_cast h2
    have h4 := Finset.sum_le_sum hFc
    rw [Finset.sum_const, nsmul_eq_mul] at h4
    linarith
  set Bf : Fin N → ℝ := fun i => ∑ j ∈ A.filter (fun j => L < ‖x j - x i‖), |V ‖x i - x j‖|
    with hBf
  set TB := Y.filter fun i => c / 4 ≤ Bf i with hTB
  set TG := Y.filter fun i => c / 4 ≤ Gf D x i with hTG
  have hcover : (Finset.univ.filter fun i => ¬ IsHex δ x i) ⊆ (Finset.univ \ Y) ∪ TB ∪ TG := by
    intro i hi
    rw [Finset.mem_filter] at hi
    by_cases hiY : i ∈ Y
    swap
    · exact Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hiY⟩))
    suffices h : c / 4 ≤ Bf i ∨ c / 4 ≤ Gf D x i by
      rcases h with h | h
      · exact Finset.mem_union_left _ (Finset.mem_union_right _
          (Finset.mem_filter.mpr ⟨hiY, h⟩))
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hiY, h⟩)
    have hYi := (Finset.mem_filter.mp hiY).2
    set near := Finset.univ.filter fun j => ‖x j - x i‖ ≤ L with hnear
    have hnearA : ∀ j ∈ near, j ∉ A := by
      intro j hj hjA
      exact absurd (Finset.mem_filter.mp hj).2 (not_le.mpr (hYi j hjA))
    set P : Finset Plane := near.image (fun j => x j - x i) with hP
    have hinj : ∀ j k : Fin N, x j - x i = x k - x i → j = k := fun j k e =>
      hx (sub_left_injective e)
    have h0P : (0 : Plane) ∈ P := by
      refine Finset.mem_image.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, sub_self _⟩
      rw [sub_self, norm_zero]; exact hL0
    have hPint : ∀ p ∈ P, ∀ q ∈ P, p ≠ q → ∃ n : ℕ, 1 ≤ n ∧
        |‖p - q‖ ^ 2 / aLJ ^ 2 - n| < τ0 := by
      intro p hp q hq hpq
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hp
      obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hq
      have hjk : j ≠ k := fun e => hpq (by rw [e])
      rw [sub_sub_sub_cancel_right]
      have hpos : 0 < ‖x j - x k‖ := norm_pos_iff.mpr (sub_ne_zero.mpr fun e => hjk (hx e))
      set s := ‖x j - x k‖ ^ 2 / aLJ ^ 2 with hs
      have hs0 : 0 < s := by positivity
      have hsS : s ≤ S := by
        refine le_trans ?_ (le_max_right _ _)
        refine div_le_div_of_nonneg_right ?_ ha2.le
        have h1 : ‖x j - x k‖ ≤ 2 * L := by
          have := norm_sub_le_norm_sub_add_norm_sub (x j) (x i) (x k)
          rw [norm_sub_rev (x i)] at this
          linarith [(Finset.mem_filter.mp hj).2, (Finset.mem_filter.mp hk).2]
        have h2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
        linarith [show (2 * L) ^ 2 = 4 * L ^ 2 by ring]
      have hphi : phi D x j < η := by
        have := fun h => hnearA j hj (Finset.mem_filter.mpr ⟨Finset.mem_univ j, h⟩)
        exact not_le.mp this
      have h1 := term_le_phi D hx hjk.symm
      have e : V ‖x j - x k‖ = W s := V_eq_W (by rw [hs]; field_simp)
      rw [e] at h1
      obtain ⟨n, hn, h2⟩ := heta s hs0 hsS (lt_of_le_of_lt h1
        (lt_of_lt_of_le hphi (min_le_left _ _)))
      exact ⟨n, hn, lt_of_lt_of_le h2 (min_le_left _ _)⟩
    have hPhex : ¬ IsHex δ (Subtype.val : P → Plane) ⟨0, h0P⟩ := by
      rintro ⟨Q, ν, hQ⟩
      refine hi.2 ?_
      have hpre : ∀ p : P, ∃ j ∈ near, x j - x i = p.1 := fun p => Finset.mem_image.mp p.2
      choose pre hpre1 hpre2 using hpre
      refine ⟨Q, fun d => pre (ν d), ⟨fun d hd => ?_, fun j hj hd => ?_⟩⟩
      · obtain ⟨h1, h2⟩ := hQ.near d hd
        constructor
        · intro e
          refine h1 (Subtype.ext ?_)
          have := hpre2 (ν d)
          rw [e, sub_self] at this
          exact this.symm
        · change ‖x (pre (ν d)) - x i - Q (ev d)‖ ≤ δ * aLJ
          rw [hpre2]
          change ‖(ν d).1 - 0 - Q (ev d)‖ ≤ δ * aLJ at h2
          rwa [sub_zero] at h2
      · have hjn : j ∈ near := by
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, hd.trans ?_⟩
          linarith
        have hpP : x j - x i ∈ P := Finset.mem_image.mpr ⟨j, hjn, rfl⟩
        have hne : (⟨x j - x i, hpP⟩ : P) ≠ ⟨0, h0P⟩ := by
          intro e
          exact hj (hx (sub_eq_zero.mp (congrArg Subtype.val e)))
        have hd' : ‖(⟨x j - x i, hpP⟩ : P).1 - (⟨0, h0P⟩ : P).1‖ ≤ 13 / 10 * aLJ := by
          change ‖x j - x i - 0‖ ≤ _
          rwa [sub_zero]
        obtain ⟨d, hd1, hd2⟩ := hQ.cover ⟨x j - x i, hpP⟩ hne hd'
        refine ⟨d, hd1, hinj _ _ ?_⟩
        rw [hpre2, hd2]
    have hg := hgap P h0P hPint hPhex
    have hPsum : ∑ p ∈ P, V ‖p‖ = ∑ j ∈ near, V ‖x i - x j‖ := by
      rw [hP, Finset.sum_image (fun j _ k _ e => hinj j k e)]
      exact Finset.sum_congr rfl fun j _ => by rw [norm_sub_rev]
    have hsplit : ∑ j ∈ Finset.univ.erase i, V ‖x i - x j‖ =
        ∑ j ∈ near, V ‖x i - x j‖ +
          (∑ j ∈ (Finset.univ \ near).filter (fun j => j ∉ A), V ‖x i - x j‖) +
          ∑ j ∈ A.filter (fun j => L < ‖x j - x i‖), V ‖x i - x j‖ := by
      have h0 : V ‖x i - x i‖ = 0 := by simp [V]
      rw [Finset.sum_erase (f := fun j => V ‖x i - x j‖) _ h0, ← Finset.sum_sdiff (Finset.subset_univ near),
        ← Finset.sum_filter_add_sum_filter_not (Finset.univ \ near) (fun j => j ∉ A)]
      have e : (Finset.univ \ near).filter (fun j => ¬ j ∉ A) =
          A.filter (fun j => L < ‖x j - x i‖) := by
        ext j
        simp only [hnear, Finset.mem_filter, Finset.mem_sdiff, Finset.mem_univ, true_and,
          not_le, not_not]
        exact and_comm
      rw [e]
      ring
    have hfar : -(c / 4) ≤ ∑ j ∈ (Finset.univ \ near).filter (fun j => j ∉ A), V ‖x i - x j‖ := by
      set T := (Finset.univ \ near).filter (fun j => j ∉ A) with hT
      have hfarT : ∀ j ∈ T, L ≤ ‖x j - x i‖ := by
        intro j hj
        rw [hT, Finset.mem_filter, Finset.mem_sdiff, hnear, Finset.mem_filter] at hj
        have : ¬ ‖x j - x i‖ ≤ L := fun h => hj.1.2 ⟨Finset.mem_univ _, h⟩
        exact (not_le.mp this).le
      have h1 := htail T x (hsepset _ (fun j hj => (Finset.mem_filter.mp hj).2)) (x i) L hL0 hfarT
      have h2 : ∑ j ∈ T, |V ‖x i - x j‖| ≤ CV * ∑ j ∈ T, ((1 + ‖x j - x i‖ ^ 2) ^ 3)⁻¹ := by
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun j hj => ?_
        rw [norm_sub_rev (x i)]
        exact hV _ (le_trans (by linarith) (hfarT j hj))
      have h3 := mul_le_mul_of_nonneg_left h1 hCV.le
      have h4 := Finset.abs_sum_le_sum_abs (fun j => V ‖x i - x j‖) T
      have h5 := (abs_le.mp (h4.trans (h2.trans (h3.trans hLtail)))).1
      exact h5
    have hAfar : -Bf i ≤ ∑ j ∈ A.filter (fun j => L < ‖x j - x i‖), V ‖x i - x j‖ := by
      simp only [hBf]
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_le_sum fun j _ => neg_abs_le _
    have hphi : phi D x i < η := by
      have := fun h => hYA i hiY (Finset.mem_filter.mpr ⟨Finset.mem_univ i, h⟩)
      exact not_le.mp this
    have hηc : η ≤ c / 4 := min_le_right _ _
    have hG := Gf_eq D x i
    rw [hsplit, ← hPsum] at hG
    by_contra h
    push Not at h
    linarith [h.1, h.2]
  have hTBcard : (TB.card : ℝ) ≤ 4 * CV * Kp / c * A.card := by
    have h1 : (TB.card : ℝ) * (c / 4) ≤ ∑ i ∈ TB, Bf i := by
      have := Finset.card_nsmul_le_sum TB Bf (c / 4) (fun i hi => (Finset.mem_filter.mp hi).2)
      rwa [nsmul_eq_mul] at this
    have h2 : ∑ i ∈ TB, Bf i ≤ ∑ i ∈ Y, Bf i :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        (fun i _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _)
    have h3 : ∑ i ∈ Y, Bf i =
        ∑ j ∈ A, ∑ i ∈ Y.filter (fun i => L < ‖x j - x i‖), |V ‖x i - x j‖| := by
      simp only [hBf, Finset.sum_filter]
      exact Finset.sum_comm
    have h4 : ∀ j ∈ A, ∑ i ∈ Y.filter (fun i => L < ‖x j - x i‖), |V ‖x i - x j‖| ≤ CV * Kp := by
      intro j _
      set T := Y.filter (fun i => L < ‖x j - x i‖) with hT
      have h5 : ∑ i ∈ T, |V ‖x i - x j‖| ≤ CV * ∑ i ∈ T, ((1 + ‖x i - x j‖ ^ 2) ^ 3)⁻¹ := by
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun i hi => hV _ ?_
        have := (Finset.mem_filter.mp hi).2
        rw [norm_sub_rev] at this
        linarith
      exact h5.trans (mul_le_mul_of_nonneg_left
        (hsum3 T x (hsepset _ (fun i hi => hYA i (Finset.mem_filter.mp hi).1)) (x j)) hCV.le)
    have h6 := Finset.sum_le_sum h4
    rw [Finset.sum_const, nsmul_eq_mul] at h6
    rw [div_mul_eq_mul_div, le_div_iff₀ hc]
    linarith
  have hTGcard : (TG.card : ℝ) ≤ 32 * (Ch * Kp) / c ^ 2 * excess x := by
    have h1 : (TG.card : ℝ) * (c / 4) ^ 2 ≤ ∑ i ∈ TG, Gf D x i ^ 2 := by
      have := Finset.card_nsmul_le_sum TG (fun i => Gf D x i ^ 2) ((c / 4) ^ 2)
        (fun i hi => pow_le_pow_left₀ (by positivity) (Finset.mem_filter.mp hi).2 2)
      rwa [nsmul_eq_mul] at this
    have h2 : ∑ i ∈ TG, Gf D x i ^ 2 ≤ ∑ i ∈ Y, Gf D x i ^ 2 :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        (fun i _ _ => sq_nonneg _)
    have h3 : ∑ i ∈ Y, Gf D x i ^ 2 ≤ Ch * Kp * Psi D x := by
      refine large_sieve D x Y (by positivity) (fun i _ => ?_)
      have h4 : ∑ j ∈ Y, |hf D (x i - x j)| ≤ Ch * ∑ j ∈ Y, ((1 + ‖x j - x i‖ ^ 2) ^ 3)⁻¹ := by
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun j _ => ?_
        rw [norm_sub_rev]
        exact hh _
      exact h4.trans (mul_le_mul_of_nonneg_left (hsum3 Y x (hsepset _ hYA) (x i)) hCh.le)
    have h5 : Psi D x ≤ 2 * excess x := by
      have h6 := excess_identity D x
      have := Finset.sum_nonneg (s := Finset.univ) fun i _ => phi_nonneg D hx i
      linarith
    have h7 := mul_le_mul_of_nonneg_left h5 (show 0 ≤ Ch * Kp by positivity)
    rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
    nlinarith
  have h1 := (Finset.card_le_card hcover).trans
    ((Finset.card_union_le _ _).trans (Nat.add_le_add_right (Finset.card_union_le _ _) _))
  have h2 : ((Finset.univ.filter fun i => ¬ IsHex δ x i).card : ℝ) ≤
      (Finset.univ \ Y).card + TB.card + TG.card := by exact_mod_cast h1
  have h3 := mul_le_mul_of_nonneg_left hAcard
    (show 0 ≤ 1 + M + 4 * CV * Kp / c by positivity)
  have h4 : (1 + M + 4 * CV * Kp / c) * (2 / η * excess x) +
      32 * (Ch * Kp) / c ^ 2 * excess x =
      (2 / η * (1 + M + 4 * CV * Kp / c) + 32 * (Ch * Kp) / c ^ 2) * excess x := by ring
  have h5 : (1 + M) * (A.card : ℝ) + 4 * CV * Kp / c * A.card =
      (1 + M + 4 * CV * Kp / c) * A.card := by ring
  linarith

end LJ.Local
