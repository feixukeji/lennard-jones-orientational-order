import LJLocal.Excess
import LJ.Mix.TauPair

/-!
# Local rigidity for bounded potentials

The argument of `LJLocal/Excess.lean` for a potential `U` which is continuous up to the origin and
has a sharp minorant, in configurations with spacing `aLJ`.  It is applied to the members
`phi τ` of the one-parameter family.
-/

open MeasureTheory Filter Topology
open scoped Real

namespace LJ.Local

open LJ
open OAI.SharpPlanar (b b_pos hexNat firstShell Node)

/-- A potential `U`, in the variable `s = |x|² / a²`, with a sharp minorant. -/
structure Soft where
  U : ℝ → ℝ
  P : RadialPair
  cont : Continuous U
  K : ℝ
  bound : ∀ s, 0 ≤ s → |U s| ≤ K / (1 + s) ^ 3
  le : ∀ s, 0 ≤ s → P.f s ≤ U s
  eq : ∀ s, 0 ≤ s → P.f s = U s → ∃ n : Node, s = (n.val : ℝ)
  neg : ∀ s, 1 ≤ s → U s < 0
  quad : ∃ c ρ : ℝ, 0 < c ∧ 0 < ρ ∧ ∀ s : ℝ, |s - 1| ≤ ρ → c * (s - 1) ^ 2 ≤ U s - P.f s
  g_nonneg : ∀ y, 0 ≤ y → 0 ≤ P.g y
  g_eq : ∀ y, 0 < y → P.g y = 0 → ∃ n : Node, y = (n.val : ℝ)

namespace Soft

/-- The potential on the plane, with the value `0` at the origin. -/
noncomputable def uz (D : Soft) (z : Plane) : ℝ :=
  open Classical in if z = 0 then 0 else D.U (‖z‖ ^ 2 / aLJ ^ 2)

lemma uz_zero (D : Soft) : uz D 0 = 0 := by simp [uz]

lemma uz_ne (D : Soft) {z : Plane} (h : z ≠ 0) : uz D z = D.U (‖z‖ ^ 2 / aLJ ^ 2) := by
  simp [uz, h]

lemma uz_neg_arg (D : Soft) (z : Plane) : uz D (-z) = uz D z := by simp [uz]

lemma uz_sub_comm (D : Soft) (u v : Plane) : uz D (u - v) = uz D (v - u) := by
  rw [← uz_neg_arg, neg_sub]

/-- Energy per particle of the lattice. -/
noncomputable def eS (D : Soft) : ℝ := -(D.P.f 0) / 2

noncomputable def energy (D : Soft) {N : ℕ} (x : Fin N → Plane) : ℝ :=
  (∑ i, ∑ j, uz D (x i - x j)) / 2

noncomputable def excess (D : Soft) {N : ℕ} (x : Fin N → Plane) : ℝ := energy D x - N * eS D

lemma scale_decay (z : Plane) :
    (1 + aLJ ^ 2) ^ 3 * (1 + ‖z‖ ^ 2 / aLJ ^ 2) ^ 3 ≥ (1 + ‖z‖ ^ 2) ^ 3 := by
  have ha := aLJ_pos
  rw [← mul_pow]
  refine pow_le_pow_left₀ (by positivity) ?_ 3
  have e : aLJ ^ 2 * (‖z‖ ^ 2 / aLJ ^ 2) = ‖z‖ ^ 2 := by field_simp
  nlinarith [sq_nonneg aLJ, show 0 ≤ ‖z‖ ^ 2 / aLJ ^ 2 by positivity]

lemma abs_uz_le (D : Soft) : ∃ C : ℝ, 0 < C ∧ ∀ z : Plane,
    |uz D z| ≤ C * ((1 + ‖z‖ ^ 2) ^ 3)⁻¹ := by
  have ha := aLJ_pos
  have hK : 0 ≤ D.K := by
    have := (abs_nonneg _).trans (D.bound 0 le_rfl); simpa using this
  refine ⟨(D.K + 1) * (1 + aLJ ^ 2) ^ 3, by positivity, fun z => ?_⟩
  by_cases hz : z = 0
  · rw [hz, uz_zero, abs_zero]; positivity
  rw [uz_ne D hz]
  have hs0 : 0 ≤ ‖z‖ ^ 2 / aLJ ^ 2 := by positivity
  refine (D.bound _ hs0).trans ?_
  rw [← div_eq_mul_inv, div_le_div_iff₀ (by positivity) (by positivity)]
  have h2 := scale_decay z
  calc D.K * (1 + ‖z‖ ^ 2) ^ 3 ≤ D.K * ((1 + aLJ ^ 2) ^ 3 * (1 + ‖z‖ ^ 2 / aLJ ^ 2) ^ 3) :=
        mul_le_mul_of_nonneg_left h2 hK
    _ ≤ (D.K + 1) * ((1 + aLJ ^ 2) ^ 3 * (1 + ‖z‖ ^ 2 / aLJ ^ 2) ^ 3) :=
        mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    _ = _ := by ring

lemma continuousAt_uz (D : Soft) {z : Plane} (hz : z ≠ 0) : ContinuousAt (uz D) z := by
  have h1 : ContinuousAt (fun z : Plane => D.U (‖z‖ ^ 2 / aLJ ^ 2)) z :=
    (D.cont.comp (by fun_prop)).continuousAt
  refine h1.congr ?_
  filter_upwards [isOpen_ne.mem_nhds hz] with y hy
  exact (uz_ne D hy).symm

lemma uz_lt_zero (D : Soft) {z : Plane} (hz : aLJ ≤ ‖z‖) : uz D z < 0 := by
  have ha := aLJ_pos
  have hz0 : z ≠ 0 := norm_pos_iff.mp (ha.trans_le hz)
  rw [uz_ne D hz0]
  refine D.neg _ ?_
  rw [one_le_div (by positivity)]
  exact pow_le_pow_left₀ ha.le hz 2

/-! ### The auxiliary function in physical coordinates -/

/-- `h` in physical coordinates. -/
noncomputable def hf (D : Soft) (z : Plane) : ℝ := D.P.f (‖z‖ ^ 2 / aLJ ^ 2)

lemma hf_zero (D : Soft) : hf D 0 = -2 * eS D := by
  rw [eS, hf, norm_zero, zero_pow two_ne_zero, zero_div]; ring

lemma hf_neg (D : Soft) (z : Plane) : hf D (-z) = hf D z := by simp [hf]

lemma hf_sub_comm (D : Soft) (u v : Plane) : hf D (u - v) = hf D (v - u) := by
  rw [← hf_neg, neg_sub]

lemma hf_le (D : Soft) {z : Plane} (hz : z ≠ 0) : hf D z ≤ uz D z := by
  rw [uz_ne D hz]; exact D.le _ (by positivity)

lemma abs_hf_le (D : Soft) : ∃ C : ℝ, 0 < C ∧ ∀ z : Plane,
    |hf D z| ≤ C * ((1 + ‖z‖ ^ 2) ^ 3)⁻¹ := by
  have ha := aLJ_pos
  have hC := D.P.C_nonneg
  refine ⟨(D.P.C + 1) * (1 + aLJ ^ 2) ^ 3, by positivity, fun z => ?_⟩
  set s := ‖z‖ ^ 2 / aLJ ^ 2 with hs
  have hs0 : 0 ≤ s := by positivity
  refine (D.P.bound_f s hs0).trans ?_
  have h1 : 1 + ‖z‖ ^ 2 ≤ (1 + aLJ ^ 2) * (1 + s) := by
    have e : aLJ ^ 2 * s = ‖z‖ ^ 2 := by rw [hs]; field_simp
    nlinarith [sq_nonneg aLJ]
  have h2 := pow_le_pow_left₀ (by positivity) h1 3
  rw [mul_pow] at h2
  rw [← div_eq_mul_inv, div_le_div_iff₀ (by positivity) (by positivity)]
  calc D.P.C * (1 + ‖z‖ ^ 2) ^ 3
      ≤ D.P.C * ((1 + aLJ ^ 2) ^ 3 * (1 + s) ^ 3) := mul_le_mul_of_nonneg_left h2 hC
    _ ≤ (D.P.C + 1) * ((1 + aLJ ^ 2) ^ 3 * (1 + s) ^ 3) :=
        mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    _ = (D.P.C + 1) * (1 + aLJ ^ 2) ^ 3 * (1 + s) ^ 3 := by ring

lemma psd_hf (D : Soft) {N : ℕ} (c : Fin N → ℝ) (x : Fin N → Plane) :
    0 ≤ ∑ i, ∑ j, c i * c j * hf D (x i - x j) := by
  have h := psd_pair D.P D.g_nonneg c (fun i => lam⁻¹ • x i)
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
noncomputable def phi (D : Soft) {N : ℕ} (x : Fin N → Plane) (i : Fin N) : ℝ :=
  ∑ j ∈ Finset.univ.erase i, (uz D (x i - x j) - hf D (x i - x j))

/-- The field of the auxiliary function. -/
noncomputable def Gf (D : Soft) {N : ℕ} (x : Fin N → Plane) (i : Fin N) : ℝ :=
  ∑ j, hf D (x i - x j)

/-- The Fourier term. -/
noncomputable def Psi (D : Soft) {N : ℕ} (x : Fin N → Plane) : ℝ := ∑ i, Gf D x i

lemma Psi_nonneg (D : Soft) {N : ℕ} (x : Fin N → Plane) : 0 ≤ Psi D x := by
  have := psd_hf D (fun _ => 1) x
  simpa [Psi, Gf] using this

lemma term_nonneg (D : Soft) {N : ℕ} {x : Fin N → Plane} (hx : Function.Injective x)
    {i j : Fin N} (h : i ≠ j) : 0 ≤ uz D (x i - x j) - hf D (x i - x j) :=
  sub_nonneg.mpr (hf_le D (sub_ne_zero.mpr fun e => h (hx e)))

lemma phi_nonneg (D : Soft) {N : ℕ} {x : Fin N → Plane} (hx : Function.Injective x)
    (i : Fin N) : 0 ≤ phi D x i :=
  Finset.sum_nonneg fun _ hj => term_nonneg D hx (Finset.ne_of_mem_erase hj).symm

lemma term_le_phi (D : Soft) {N : ℕ} {x : Fin N → Plane} (hx : Function.Injective x)
    {i j : Fin N} (h : j ≠ i) : uz D (x i - x j) - hf D (x i - x j) ≤ phi D x i :=
  Finset.single_le_sum (f := fun j => uz D (x i - x j) - hf D (x i - x j))
    (fun _ hj => term_nonneg D hx (Finset.ne_of_mem_erase hj).symm)
    (Finset.mem_erase.mpr ⟨h, Finset.mem_univ _⟩)

lemma Gf_eq (D : Soft) {N : ℕ} (x : Fin N → Plane) (i : Fin N) :
    Gf D x i = -2 * eS D + (∑ j ∈ Finset.univ.erase i, uz D (x i - x j)) - phi D x i := by
  unfold Gf phi
  rw [Finset.sum_sub_distrib, ← Finset.add_sum_erase _ _ (Finset.mem_univ i), sub_self, hf_zero]
  ring

lemma sum_offdiag (D : Soft) {N : ℕ} (x : Fin N → Plane) :
    ∑ i, ∑ j ∈ Finset.univ.erase i, uz D (x i - x j) = 2 * energy D x := by
  unfold energy
  rw [mul_div_cancel₀ _ (two_ne_zero)]
  refine Finset.sum_congr rfl fun i _ => ?_
  exact Finset.sum_erase _ (by rw [sub_self, uz_zero])

/-- `∑ φ + Ψ = 2 δ`. -/
lemma excess_identity (D : Soft) {N : ℕ} (x : Fin N → Plane) :
    ∑ i, phi D x i + Psi D x = 2 * excess D x := by
  unfold Psi excess
  simp only [Gf_eq]
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, sum_offdiag]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

lemma sum_phi_le (D : Soft) {N : ℕ} (x : Fin N → Plane) : ∑ i, phi D x i ≤ 2 * excess D x := by
  linarith [excess_identity D x, Psi_nonneg D x]

lemma excess_nonneg (D : Soft) {N : ℕ} {x : Fin N → Plane} (hx : Function.Injective x) :
    0 ≤ excess D x := by
  have := sum_phi_le D x
  have := Finset.sum_nonneg (s := Finset.univ) fun i _ => phi_nonneg D hx i
  linarith

/-- The large sieve. -/
lemma large_sieve (D : Soft) {N : ℕ} (x : Fin N → Plane) (T : Finset (Fin N)) {Λ : ℝ}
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

/-! ### The hexagonal-point proposition -//-! ### The hexagonal-point proposition -/

/-- Away from the positive integers, `w = U - h` is bounded below on `[0, S]`. -/
lemma eta_exists (D : Soft) {τ : ℝ} (hτ : 0 < τ) (S : ℝ) :
    ∃ η : ℝ, 0 < η ∧ ∀ s, 0 ≤ s → s ≤ S → D.U s - D.P.f s < η →
      ∃ n : ℕ, 1 ≤ n ∧ |s - n| < τ := by
  set K : Set ℝ := Set.Icc 0 S ∩ ⋂ n : ℕ, {s | 1 ≤ n → τ ≤ |s - n|} with hK
  have hKc : IsCompact K := by
    refine isCompact_Icc.inter_right (isClosed_iInter fun n => ?_)
    by_cases hn : 1 ≤ n
    · simp only [hn, forall_const]
      exact isClosed_le continuous_const (by fun_prop)
    · simp [hn]
  have hcont : ContinuousOn (fun s => D.U s - D.P.f s) K :=
    (D.cont.sub D.P.continuous_f).continuousOn
  have hpos : ∀ s ∈ K, 0 < D.U s - D.P.f s := by
    intro s hs
    refine sub_pos.mpr (lt_of_le_of_ne (D.le s hs.1.1) (fun e => ?_))
    obtain ⟨n, hn⟩ := D.eq s hs.1.1 e
    have h1 := Set.mem_iInter.mp hs.2 n.val n.property.1
    rw [hn, sub_self, abs_zero] at h1
    linarith
  have key : ∃ η : ℝ, 0 < η ∧ ∀ s ∈ K, η ≤ D.U s - D.P.f s := by
    rcases K.eq_empty_or_nonempty with h | h
    · exact ⟨1, one_pos, by simp [h]⟩
    · obtain ⟨t, htK, hmin⟩ := hKc.exists_isMinOn h hcont
      exact ⟨_, hpos t htK, fun s hs => hmin hs⟩
  obtain ⟨η, hη, hηK⟩ := key
  refine ⟨η, hη, fun s hs hsS hlt => ?_⟩
  by_contra hcon
  push Not at hcon
  have : s ∈ K := ⟨⟨hs, hsS⟩, Set.mem_iInter.mpr fun n hn => hcon n hn⟩
  linarith [hηK s this]

/-- Quadratic growth on the whole interval `|s - 1| ≤ 1/50`. -/
lemma quad_fiftieth (D : Soft) : ∃ c : ℝ, 0 < c ∧ ∀ s : ℝ, |s - 1| ≤ 1 / 50 →
    c * (s - 1) ^ 2 ≤ D.U s - D.P.f s := by
  obtain ⟨c, ρ, hc, hρ, h⟩ := D.quad
  obtain ⟨η, hη, h'⟩ := eta_exists D (τ := min ρ (1 / 2)) (lt_min hρ (by norm_num)) 2
  refine ⟨min c η, lt_min hc hη, fun s hs => ?_⟩
  obtain ⟨g1, g2⟩ := abs_le.mp hs
  by_cases hs1 : |s - 1| ≤ ρ
  · exact (mul_le_mul_of_nonneg_right (min_le_left _ _) (sq_nonneg _)).trans (h s hs1)
  · have h1 : η ≤ D.U s - D.P.f s := by
      by_contra hlt
      obtain ⟨n, hn, h2⟩ := h' s (by linarith) (by linarith) (not_le.mp hlt)
      have h3 := abs_lt.mp (h2.trans_le (min_le_right _ _))
      have h4 : n = 1 := by
        have h5 : (n : ℝ) < 2 := by linarith [h3.1]
        have : n < 2 := by exact_mod_cast h5
        omega
      subst h4
      rw [Nat.cast_one] at h2
      exact hs1 (h2.le.trans (min_le_left _ _))
    refine le_trans ?_ h1
    have h2 : (s - 1) ^ 2 ≤ 1 := by nlinarith
    calc min c η * (s - 1) ^ 2 ≤ η * 1 :=
          mul_le_mul (min_le_right _ _) h2 (sq_nonneg _) hη.le
      _ = η := mul_one _

end Soft

end LJ.Local
