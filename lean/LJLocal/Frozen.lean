import LJ.Minorant
import LJ.Unconditional
import LJLocal.Exact
import LJLocal.LatPair
import LJLocal.StatementFrozen

/-!
# Frozen boundary conditions and compressed crystals

Lemma 9.1 of the paper: at spacing `ℓ = a t^{-1/6}` the potential is
`V = t V(· a/ℓ) + a^{-12} (t² - t) |·/ℓ|^{-12}`, and both parts have a sharp minorant.  Hence
`δ_t(X; S) ≥ δ_1(a/ℓ X; a/ℓ S)`, and all local estimates at spacing `a` hold at spacing `ℓ`.
-/

open MeasureTheory Filter Topology
open scoped Real ENNReal

namespace LJ.Local

open LJ
open OAI.SharpPlanar (b b_pos hexNat)

/-! ### The two interpolating pairs -/

lemma tsum_split_zero {F : ℤ × ℤ → ℝ} (hF : Summable F) :
    ∑' p, F p = F 0 + ∑' p : NZ, F p.1 := by
  have := hF.sum_add_tsum_subtype_compl {(0 : ℤ × ℤ)}
  rw [Finset.sum_singleton] at this
  rw [← this]
  congr 1
  exact (Equiv.subtypeEquivRight (fun p => by simp)).tsum_eq (fun p : NZ => F p.1)

/-- The contact conditions follow from the values at the origin and Poisson summation. -/
lemma contact_of_aux (D : AuxData) : ∀ p : NZ,
    D.main.f (hexNat p.1) = W (hexNat p.1) ∧ D.main.g (hexNat p.1) = 0 := by
  have h1 := D.main.poisson_value
  have sf := D.main.summable_f_hex
  have sg := D.main.summable_g_hex
  rw [tsum_split_zero sf, tsum_split_zero sg, hexNat_zero', Nat.cast_zero, D.f_zero,
    D.g_zero_zero, zero_add] at h1
  have sf' : Summable fun p : NZ => D.main.f (hexNat p.1) := sf.subtype _
  have sg' : Summable fun p : NZ => D.main.g (hexNat p.1) := sg.subtype _
  have sW : Summable fun p : NZ => W (hexNat p.1) := summable_W
  have h2 : ∑' p : NZ, W (hexNat p.1) = 2 * eTri := by rw [eTri_eq]; ring
  have hs := (sW.sub sf').add sg'
  have hnn : ∀ p : NZ, 0 ≤ W (hexNat p.1) - D.main.f (hexNat p.1) + D.main.g (hexNat p.1) := by
    intro p
    have h3 := one_le_hexNat p
    exact add_nonneg (sub_nonneg.mpr (D.le_W _ (by linarith))) (D.g_nonneg _ (by linarith))
  have h0 : ∑' p : NZ, (W (hexNat p.1) - D.main.f (hexNat p.1) + D.main.g (hexNat p.1)) = 0 := by
    rw [(sW.sub sf').tsum_add sg', sW.tsum_sub sf', h2]; linarith
  have h4 := (hasSum_zero_iff_of_nonneg hnn).mp (h0 ▸ hs.hasSum)
  intro p
  have h5 := congrFun h4 p
  simp only [Pi.zero_apply] at h5
  have h3 := one_le_hexNat p
  have h6 := D.le_W (hexNat p.1) (by linarith)
  have h7 := D.g_nonneg (hexNat p.1) (by linarith)
  constructor <;> linarith

lemma inv_pow_le_two {k : ℕ} (hk : 2 ≤ k) {s : ℝ} (hs : 1 ≤ s) :
    (s ^ k)⁻¹ ≤ 4 / (1 + s) ^ 2 := by
  have h1 : s ^ 2 ≤ s ^ k := pow_le_pow_right₀ hs hk
  have h2 : (0 : ℝ) < s ^ 2 := by positivity
  refine (inv_anti₀ h2 h1).trans ?_
  rw [inv_eq_one_div, div_le_div_iff₀ h2 (by positivity)]
  nlinarith

/-- The `(12,6)` pair. -/
noncomputable def mainPair (D : AuxData) : FPair where
  P := D.main
  U := W
  U_zero := W_zero
  g_nonneg := D.g_nonneg
  le_U := D.le_W
  touch p hp := (contact_of_aux D ⟨p, hp⟩).1
  dual p hp := (contact_of_aux D ⟨p, hp⟩).2
  K := (aLJ ^ 12)⁻¹ * 4 + 2 * (aLJ ^ 6)⁻¹ * 4
  decay s hs := by
    have ha := aLJ_pos
    have h1 := inv_pow_le_two (k := 6) (by norm_num) hs
    have h2 := inv_pow_le_two (k := 3) (by norm_num) hs
    have h3 : 0 ≤ (s ^ 6)⁻¹ := by positivity
    have h4 : 0 ≤ (s ^ 3)⁻¹ := by positivity
    have c1 : 0 ≤ (aLJ ^ 12)⁻¹ := by positivity
    have c2 : 0 ≤ 2 * (aLJ ^ 6)⁻¹ := by positivity
    rw [W_eq, add_div, mul_div_assoc, mul_div_assoc]
    refine (abs_sub _ _).trans ?_
    rw [abs_of_nonneg (mul_nonneg c1 h3), abs_of_nonneg (mul_nonneg c2 h4)]
    exact add_le_add (mul_le_mul_of_nonneg_left h1 c1) (mul_le_mul_of_nonneg_left h2 c2)

lemma mainPair_h (D : AuxData) (z : Plane) : (mainPair D).h aLJ z = hf D z := rfl

lemma mainPair_v (D : AuxData) (z : Plane) : (mainPair D).v aLJ z = V ‖z‖ :=
  (V_eq_W (by have := aLJ_pos.ne'; field_simp)).symm

lemma mainPair_w (D : AuxData) (z : Plane) : (mainPair D).w aLJ z = wf D z := by
  rw [FPair.w, mainPair_v, mainPair_h]; rfl

lemma mainPair_g0 (D : AuxData) : (mainPair D).P.g 0 = 0 := D.g_zero_zero

lemma mainPair_mu (D : AuxData) : (mainPair D).mu = eTri := by
  unfold FPair.mu
  rw [mainPair_g0]
  change 0 - D.main.f 0 / 2 = _
  rw [D.f_zero]; ring

/-! ### Scaling -/

lemma spc_pos {t : ℝ} (ht : 1 ≤ t) : 0 < spc t :=
  mul_pos aLJ_pos (Real.rpow_pos_of_pos (by linarith) _)

lemma spc_pow_six {t : ℝ} (ht : 1 ≤ t) : spc t ^ 6 = aLJ ^ 6 / t := by
  have h0 : 0 < t := by linarith
  have h : (t ^ (-(1 / 6) : ℝ)) ^ 6 = t⁻¹ := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul h0.le]
    norm_num
    exact Real.rpow_neg_one t
  rw [spc, mul_pow, h, div_eq_mul_inv]

lemma spc_one : spc 1 = aLJ := by simp [spc]

lemma FPair.v_scale (A : FPair) {ℓ ℓ' : ℝ} (hℓ : 0 < ℓ) (hℓ' : 0 < ℓ') (z : Plane) :
    A.v ℓ' ((ℓ' / ℓ) • z) = A.v ℓ z := by
  unfold FPair.v
  congr 1
  rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  field_simp

lemma triPoint_scale {ℓ ℓ' : ℝ} (hℓ : 0 < ℓ) (p : ℤ × ℤ) :
    (ℓ' / ℓ) • triPoint ℓ p = triPoint ℓ' p := by
  rw [triPoint_smul ℓ, triPoint_smul ℓ', smul_smul, div_mul_cancel₀ _ hℓ.ne']

lemma FPair.HE_scale (A : FPair) {ℓ ℓ' : ℝ} (hℓ : 0 < ℓ) (hℓ' : 0 < ℓ') (S : Finset (ℤ × ℤ))
    {ι : Type*} [Fintype ι] (x : ι → Plane) :
    HE (A.v ℓ') (triPoint ℓ') S (fun i => (ℓ' / ℓ) • x i) = HE (A.v ℓ) (triPoint ℓ) S x := by
  unfold HE
  congr 1
  · congr 1
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [← smul_sub, A.v_scale hℓ hℓ']
  · refine Finset.sum_congr rfl fun i _ => tsum_congr fun p => ?_
    rw [← triPoint_scale (ℓ' := ℓ') hℓ, ← smul_sub, A.v_scale hℓ hℓ']

lemma FPair.exc_scale (A : FPair) {ℓ ℓ' : ℝ} (hℓ : 0 < ℓ) (hℓ' : 0 < ℓ') (S : Finset (ℤ × ℤ))
    {ι : Type*} [Fintype ι] (x : ι → Plane) :
    A.exc ℓ' S (fun i => (ℓ' / ℓ) • x i) = A.exc ℓ S x := by
  have h1 := A.HE_scale hℓ hℓ' S x
  have h2 := A.HE_scale hℓ hℓ' S fun s : S => triPoint ℓ s.1
  have e : (fun s : S => (ℓ' / ℓ) • triPoint ℓ s.1) = fun s : S => triPoint ℓ' s.1 :=
    funext fun s => triPoint_scale hℓ _
  rw [e] at h2
  unfold FPair.exc
  rw [h1, h2]

/-! ### The decomposition of the potential at spacing `ℓ` -/

lemma V_split (D : AuxData) {A : FPair} (hA : ∀ s, A.U s = (s ^ 6)⁻¹) {t : ℝ} (ht : 1 ≤ t)
    (z : Plane) : V ‖z‖ = t * (mainPair D).v (spc t) z +
      (aLJ ^ 12)⁻¹ * (t ^ 2 - t) * A.v (spc t) z := by
  have h0 : 0 < t := by linarith
  have ha := aLJ_pos
  have hℓ := spc_pos ht
  have h6 := spc_pow_six ht
  unfold FPair.v
  rw [hA]
  change _ = t * W (‖z‖ ^ 2 / spc t ^ 2) + _
  rw [W_eq]
  have e1 : ((‖z‖ ^ 2 / spc t ^ 2) ^ 6)⁻¹ = (aLJ ^ 6 / t) ^ 2 * (‖z‖ ^ 12)⁻¹ := by
    rw [← h6, div_pow, inv_div, ← pow_mul, ← pow_mul, ← pow_mul, div_eq_mul_inv]
  have e2 : ((‖z‖ ^ 2 / spc t ^ 2) ^ 3)⁻¹ = aLJ ^ 6 / t * (‖z‖ ^ 6)⁻¹ := by
    rw [← h6, div_pow, inv_div, ← pow_mul, ← pow_mul, div_eq_mul_inv]
  rw [e1, e2, V]
  field_simp
  ring

lemma HE_lin {F F1 F2 : Plane → ℝ} {c1 c2 : ℝ} (hF : ∀ z, F z = c1 * F1 z + c2 * F2 z)
    (L : ℤ × ℤ → Plane) (S : Finset (ℤ × ℤ)) {ι : Type*} [Fintype ι] (x : ι → Plane)
    (h1 : ∀ z, Summable fun p : ℤ × ℤ => F1 (z - L p))
    (h2 : ∀ z, Summable fun p : ℤ × ℤ => F2 (z - L p)) :
    HE F L S x = c1 * HE F1 L S x + c2 * HE F2 L S x := by
  have e : ∀ i, ∑' p : Fr S, F (x i - L p.1) =
      c1 * ∑' p : Fr S, F1 (x i - L p.1) + c2 * ∑' p : Fr S, F2 (x i - L p.1) := by
    intro i
    have s1 : Summable fun p : Fr S => F1 (x i - L p.1) := (h1 (x i)).subtype _
    have s2 : Summable fun p : Fr S => F2 (x i - L p.1) := (h2 (x i)).subtype _
    rw [← tsum_mul_left, ← tsum_mul_left, ← (s1.mul_left c1).tsum_add (s2.mul_left c2)]
    exact tsum_congr fun p => hF _
  unfold HE
  simp only [hF, e, Finset.sum_add_distrib, ← Finset.mul_sum]
  simp only [← hF]
  simp only [e, Finset.sum_add_distrib, ← Finset.mul_sum]
  ring

lemma mu_split {t : ℝ} : muT t = t * eTri +
    (aLJ ^ 12)⁻¹ * (t ^ 2 - t) * (7 / 2 * zetaA2 12) := by
  have h1 : (aLJ ^ 12)⁻¹ * zetaA2 12 = -2 * eTri := by
    have h2 := zetaA2_six_pos.ne'
    have h3 := zetaA2_twelve_pos.ne'
    rw [neg_two_eTri, A6, show aLJ ^ 12 = (aLJ ^ 6) ^ 2 by ring, aLJ_pow_six]
    field_simp
  have h4 : |eTri| = -eTri := abs_of_neg eTri_neg
  rw [muT, h4]
  linear_combination (-(7 / 2) * (t ^ 2 - t)) * h1

lemma frozenEnergy_split (D : AuxData) {A : FPair} (hA : ∀ s, A.U s = (s ^ 6)⁻¹) {t : ℝ}
    (ht : 1 ≤ t) (S : Finset (ℤ × ℤ)) {ι : Type*} [Fintype ι] (x : ι → Plane) :
    frozenEnergy (spc t) S x = t * HE ((mainPair D).v (spc t)) (triPoint (spc t)) S x +
      (aLJ ^ 12)⁻¹ * (t ^ 2 - t) * HE (A.v (spc t)) (triPoint (spc t)) S x := by
  have h1 := (mainPair D).summable_v (spc_pos ht)
  have h2 := A.summable_v (spc_pos ht)
  exact HE_lin (F := fun z => V ‖z‖) (V_split D hA ht) (triPoint (spc t)) S x h1 h2

/-- `δ_t` is the sum of the excesses of the two parts. -/
theorem frozenExcess_split (D : AuxData) {A : FPair} (hA : ∀ s, A.U s = (s ^ 6)⁻¹)
    (hmu : A.mu = 7 / 2 * zetaA2 12) {t : ℝ} (ht : 1 ≤ t) (S : Finset (ℤ × ℤ)) {ι : Type*}
    [Fintype ι] (x : ι → Plane) :
    frozenExcess t S x = t * (mainPair D).exc (spc t) S x +
      (aLJ ^ 12)⁻¹ * (t ^ 2 - t) * A.exc (spc t) S x := by
  have h1 := frozenEnergy_split D hA ht S x
  have h2 := frozenEnergy_split D hA ht S fun s : S => triPoint (spc t) s.1
  unfold frozenExcess FPair.exc
  rw [h1, h2, mu_split, mainPair_mu, hmu]
  ring

lemma summable_hf (D : AuxData) (z : Plane) :
    Summable fun p : ℤ × ℤ => hf D (z - triPoint aLJ p) := (mainPair D).summable_h aLJ_pos z

lemma tsum_hf (D : AuxData) (z : Plane) : ∑' p : ℤ × ℤ, hf D (z - triPoint aLJ p) = 0 :=
  ((mainPair D).tsum_h aLJ_pos z).trans (mainPair_g0 D)

lemma summable_wf (D : AuxData) (z : Plane) :
    Summable fun p : ℤ × ℤ => wf D (z - triPoint aLJ p) := by
  have h := ((mainPair D).summable_v aLJ_pos z).sub ((mainPair D).summable_h aLJ_pos z)
  exact h.congr fun p => mainPair_w D _

lemma wf_lattice (D : AuxData) {p q : ℤ × ℤ} (h : p ≠ q) :
    wf D (triPoint aLJ p - triPoint aLJ q) = 0 := by
  rw [← mainPair_w, FPair.w, (mainPair D).v_lattice aLJ_pos h, sub_self]

lemma wf_sub_comm (D : AuxData) (u v : Plane) : wf D (u - v) = wf D (v - u) := by
  unfold wf; rw [norm_sub_rev, hf_sub_comm]

section Conf

variable {S : Finset (ℤ × ℤ)} {ι : Type} [Fintype ι] {x : ι → Plane} {ℓ : ℝ}

lemma withFrozen_inj_iff : Function.Injective (withFrozen ℓ S x) → Function.Injective x ∧
    ∀ i, ∀ p, p ∉ S → x i ≠ triPoint ℓ p := by
  intro h
  refine ⟨fun i j e => Sum.inl_injective (h (a₁ := Sum.inl i) (a₂ := Sum.inl j) e),
    fun i p hp e => ?_⟩
  exact Sum.inl_ne_inr (h (a₁ := Sum.inl i) (a₂ := Sum.inr ⟨p, hp⟩) e)

/-- All points at spacing `a`. -/
noncomputable abbrev allPts (S : Finset (ℤ × ℤ)) (x : ι → Plane) : ι ⊕ Fr S → Plane :=
  withFrozen aLJ S x

lemma tsum_sumType (F : ι ⊕ Fr S → ℝ≥0∞) :
    ∑' k, F k = ∑ i, F (Sum.inl i) + ∑' p, F (Sum.inr p) := by
  rw [ENNReal.summable.tsum_sum ENNReal.summable, tsum_fintype]

lemma summable_all (D : AuxData) (z : Plane) : Summable fun k => hf D (z - allPts S x k) :=
  Summable.sum _ Summable.of_finite ((summable_hf D z).subtype _)

lemma GE_all (D : AuxData) (z : Plane) : ∑' k, hf D (z - allPts S x k) =
    ∑ k : ι ⊕ S, Sum.elim (fun _ => (1 : ℝ)) (fun _ => -1) k *
      hf D (z - Sum.elim x (fun s : S => triPoint aLJ s.1) k) := by
  have s1 := summable_hf D z
  have s2 : Summable fun p : Fr S => hf D (z - triPoint aLJ p.1) := s1.subtype _
  have h2 : ∑' p : Fr S, hf D (z - triPoint aLJ p.1) = -∑ s ∈ S, hf D (z - triPoint aLJ s) := by
    rw [FPair.tsum_fr s1, tsum_hf, zero_sub]
  rw [FPair.sum_split (ℓ := aLJ) S x fun y => hf D (z - y), sub_eq_add_neg, ← h2]
  have h3 := Summable.tsum_sum (f := fun k => hf D (z - allPts S x k)) Summable.of_finite s2
  rw [h3, tsum_fintype]
  rfl

section Phi

variable (D : AuxData) (hx : Function.Injective (allPts S x))

open Classical in
lemma phiE_mobile (i : ι) : phiE D (freeConf (allPts S x) hx) (Sum.inl i) =
    ∑ j, ENNReal.ofReal (if j = i then 0 else wf D (x i - x j)) +
      ∑' p : Fr S, ENNReal.ofReal (wf D (x i - triPoint aLJ p.1)) := by
  unfold phiE
  rw [tsum_sumType]
  refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun j _ => ?_) (tsum_congr fun p => ?_)
  · by_cases hij : j = i
    · rw [if_pos hij, if_pos (by rw [hij]), ENNReal.ofReal_zero]
    · rw [if_neg hij, if_neg fun h => hij (Sum.inl_injective h)]; rfl
  · rw [if_neg Sum.inr_ne_inl]; rfl

lemma phiE_frozen (p : Fr S) : phiE D (freeConf (allPts S x) hx) (Sum.inr p) =
    ∑ i, ENNReal.ofReal (wf D (x i - triPoint aLJ p.1)) := by
  unfold phiE
  rw [tsum_sumType]
  refine (congrArg₂ (· + ·) (Finset.sum_congr rfl fun i _ => ?_)
    (ENNReal.tsum_eq_zero.mpr fun q => ?_)).trans (add_zero _)
  · rw [if_neg Sum.inl_ne_inr, wf_sub_comm]; rfl
  · by_cases hq : q = p
    · rw [if_pos (by rw [hq])]
    · rw [if_neg fun h => hq (Sum.inr_injective h)]
      change ENNReal.ofReal (wf D (triPoint aLJ p.1 - triPoint aLJ q.1)) = 0
      rw [wf_lattice D fun h => hq (Subtype.ext h.symm), ENNReal.ofReal_zero]

/-- The total of `φ` over all points. -/
lemma tsum_phiE : ∑' k, phiE D (freeConf (allPts S x) hx) k =
    ENNReal.ofReal (2 * (mainPair D).exc aLJ S x - (mainPair D).Psi aLJ S x) := by
  classical
  obtain ⟨hx1, hx2⟩ := withFrozen_inj_iff hx
  have n1 : ∀ i j, 0 ≤ if j = i then 0 else wf D (x i - x j) := by
    intro i j
    split
    · exact le_rfl
    · rename_i hij; exact wf_nonneg D (sub_ne_zero.mpr fun e => hij (hx1 e).symm)
  have n0 : ∀ i, ∀ p : Fr S, 0 ≤ wf D (x i - triPoint aLJ p.1) := fun i p =>
    wf_nonneg D (sub_ne_zero.mpr (hx2 i p.1 p.2))
  have n2 : ∀ i, 0 ≤ ∑' p : Fr S, wf D (x i - triPoint aLJ p.1) := fun i => tsum_nonneg (n0 i)
  have hsw : ∀ i, Summable fun p : Fr S => wf D (x i - triPoint aLJ p.1) := fun i =>
    (summable_wf D (x i)).subtype _
  have hT : ∀ i, ∑' p : Fr S, ENNReal.ofReal (wf D (x i - triPoint aLJ p.1)) =
      ENNReal.ofReal (∑' p : Fr S, wf D (x i - triPoint aLJ p.1)) := fun i =>
    (ENNReal.ofReal_tsum_of_nonneg (n0 i) (hsw i)).symm
  have m1 : 0 ≤ ∑ i, ∑ j, if j = i then 0 else wf D (x i - x j) :=
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => n1 i j
  have m2 : 0 ≤ ∑ i, ∑' p : Fr S, wf D (x i - triPoint aLJ p.1) :=
    Finset.sum_nonneg fun i _ => n2 i
  have c1 : ∑ i, ENNReal.ofReal (∑' p : Fr S, wf D (x i - triPoint aLJ p.1)) =
      ENNReal.ofReal (∑ i, ∑' p : Fr S, wf D (x i - triPoint aLJ p.1)) :=
    (ENNReal.ofReal_sum_of_nonneg fun i _ => n2 i).symm
  have c2 : ∑ i, ∑ j, ENNReal.ofReal (if j = i then 0 else wf D (x i - x j)) =
      ENNReal.ofReal (∑ i, ∑ j, if j = i then 0 else wf D (x i - x j)) := by
    rw [ENNReal.ofReal_sum_of_nonneg fun i _ => Finset.sum_nonneg fun j _ => n1 i j]
    exact Finset.sum_congr rfl fun i _ => (ENNReal.ofReal_sum_of_nonneg fun j _ => n1 i j).symm
  have c3 : ∑' p : Fr S, ∑ i, ENNReal.ofReal (wf D (x i - triPoint aLJ p.1)) =
      ∑ i, ∑' p : Fr S, ENNReal.ofReal (wf D (x i - triPoint aLJ p.1)) :=
    Summable.tsum_finsetSum fun _ _ => ENNReal.summable
  rw [tsum_sumType, Finset.sum_congr rfl fun i _ => phiE_mobile D hx i,
    tsum_congr (phiE_frozen D hx), c3, Finset.sum_add_distrib, c2,
    Finset.sum_congr rfl fun i _ => hT i, c1, ← ENNReal.ofReal_add m1 m2,
    ← ENNReal.ofReal_add (add_nonneg m1 m2) m2]
  congr 1
  have h := (mainPair D).identity aLJ_pos S x
  simp only [mainPair_w] at h
  linarith

end Phi

/-- The analytic input for frozen boundary conditions at spacing `a`. -/
noncomputable def frozenSys (D : AuxData) (hx : Function.Injective (allPts S x)) :
    ExcessSys D (freeConf (allPts S x) hx) ((mainPair D).exc aLJ S x) where
  Psi := (mainPair D).Psi aLJ S x
  Psi_nonneg := (mainPair D).Psi_nonneg aLJ_pos S x
  excess_nonneg := (mainPair D).exc_nonneg aLJ_pos S (withFrozen_inj_iff hx).1
    (withFrozen_inj_iff hx).2
  summ i := summable_all D _
  ident := by
    have h0 := (mainPair D).Psi_nonneg aLJ_pos S x
    have e : ∑' i : (freeConf (allPts S x) hx).rep, phiE D (freeConf (allPts S x) hx) i.1 =
        ∑' k, phiE D (freeConf (allPts S x) hx) k :=
      tsum_univ fun k => phiE D (freeConf (allPts S x) hx) k
    rw [e, tsum_phiE]
    by_cases h1 : 0 ≤ 2 * (mainPair D).exc aLJ S x - (mainPair D).Psi aLJ S x
    · rw [← ENNReal.ofReal_add h1 h0, sub_add_cancel]
    · exfalso
      refine h1 ?_
      obtain ⟨hx1, hx2⟩ := withFrozen_inj_iff hx
      classical
      have h := (mainPair D).identity aLJ_pos S x
      have m1 : 0 ≤ ∑ i, ∑ j, if j = i then 0 else (mainPair D).w aLJ (x i - x j) := by
        refine Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => ?_
        split
        · exact le_rfl
        · rename_i hij
          rw [mainPair_w]; exact wf_nonneg D (sub_ne_zero.mpr fun e => hij (hx1 e).symm)
      have m2 : 0 ≤ ∑ i, ∑' p : Fr S, (mainPair D).w aLJ (x i - triPoint aLJ p.1) :=
        Finset.sum_nonneg fun i _ => tsum_nonneg fun p => by
          rw [mainPair_w]; exact wf_nonneg D (sub_ne_zero.mpr (hx2 i p.1 p.2))
      linarith
  sieve T Λ hΛ h := by
    have h1 := (mainPair D).sieve aLJ_pos (T := T) (Sum.elim (fun _ : ι => (1 : ℝ)) fun _ : S => -1)
      (Sum.elim x fun s : S => triPoint aLJ s.1) (fun i => allPts S x i.1.1) hΛ (fun i => by
        have h2 := h i.1 i.2 (T.map (Function.Embedding.subtype _)) fun k hk => by
          obtain ⟨j, hj, rfl⟩ := Finset.mem_map.mp hk
          exact ⟨1, j, hj, (one_smul _ _).symm⟩
        rw [Finset.sum_map] at h2
        refine le_trans (le_of_eq ?_) h2
        exact Finset.sum_coe_sort T fun k => |hf D (allPts S x i.1.1 - allPts S x k.1)|)
    rw [← (mainPair D).Psi_eq] at h1
    refine le_trans (le_of_eq ?_) h1
    rw [← Finset.sum_coe_sort T]
    refine Finset.sum_congr rfl fun i _ => ?_
    exact congrArg (· ^ 2) (GE_all D (allPts S x i.1.1))

end Conf

/-- A set whose count is finite. -/
lemma ncard_of_cnt {κ : Type} (y : κ → Plane) (hy : Function.Injective y) {P : Set κ} {M : ℝ}
    (hM : 0 ≤ M) (h : (freeConf y hy).cnt P ≤ ENNReal.ofReal M) :
    P.Finite ∧ (P.ncard : ℝ) ≤ M := by
  classical
  have h1 : ∀ T : Finset κ, (T : Set κ) ⊆ P → (T.card : ℝ) ≤ M := by
    intro T hT
    refine real_of_cnt hM (le_trans ?_ h)
    unfold Conf.cnt
    change _ ≤ ∑' i : (Set.univ : Set κ), (if i.1 ∈ P then (1 : ℝ≥0∞) else 0)
    rw [tsum_univ fun i : κ => if i ∈ P then (1 : ℝ≥0∞) else 0]
    refine le_trans (le_of_eq ?_) (ENNReal.sum_le_tsum T)
    rw [Finset.sum_congr rfl fun i hi => if_pos (hT hi), Finset.sum_const, nsmul_eq_mul, mul_one]
  have hfin : P.Finite := by
    by_contra hinf
    obtain ⟨T, hT, hc⟩ := (show P.Infinite from hinf).exists_subset_card_eq (⌊M⌋₊ + 1)
    have h2 := h1 T hT
    rw [hc] at h2
    push_cast at h2
    linarith [Nat.lt_floor_add_one M]
  refine ⟨hfin, ?_⟩
  rw [Set.ncard_eq_toFinset_card P hfin]
  exact h1 _ (by simp)

lemma rescaled_eq {t : ℝ} (ht : 1 ≤ t) (S : Finset (ℤ × ℤ)) {ι : Type*} (x : ι → Plane) :
    rescaled t S x = withFrozen aLJ S fun i => (aLJ / spc t) • x i := by
  funext k
  rcases k with i | p
  · rfl
  · exact triPoint_scale (spc_pos ht) _

lemma rescaled_injective {t : ℝ} (ht : 1 ≤ t) {S : Finset (ℤ × ℤ)} {ι : Type*} {x : ι → Plane}
    (hx : Function.Injective (withFrozen (spc t) S x)) : Function.Injective (rescaled t S x) :=
  (smul_right_injective _ (div_pos aLJ_pos (spc_pos ht)).ne').comp hx


end LJ.Local
