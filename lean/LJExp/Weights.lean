import LJExp.Pois
import LJExp.Deform

/-!
# The Boltzmann factor as a function of two configurations

`gw ξ T` is the Boltzmann factor of the finite configuration `T` in the field of `ξ`.  It is jointly
measurable and satisfies the chain rule `gw ξ (S ∪ T) = gw ξ S * gw (ξ ∪ S) T`.  The conditional
distributions are the measures `gk Λ ξ`.
-/

open MeasureTheory Set Filter
open scoped ENNReal

namespace LJ.Exp

open LJ LJ.Local

variable {m n β μ : ℝ}

/-! ### Sums over a configuration -/

/-- Sums over a configuration are measurable. -/
lemma measurable_tsum_conf {α : Type*} [MeasurableSpace α] {c : α → Config} (hc : Measurable c)
    {g : α → Plane → ℝ} (hg : Measurable (Function.uncurry g)) :
    Measurable fun a => ∑' y : (c a).1, g a y.1 := by
  classical
  set N : α → ℝ≥0∞ := fun a => ∫⁻ y, ENNReal.ofReal |g a y| ∂(c a).meas with hN
  set A : α → ℝ≥0∞ := fun a => ∫⁻ y, ENNReal.ofReal (g a y) ∂(c a).meas with hA
  set B : α → ℝ≥0∞ := fun a => ∫⁻ y, ENNReal.ofReal (-g a y) ∂(c a).meas with hB
  have hNm : Measurable N := Config.measurable_lintegral hc
    (f := fun a y => ENNReal.ofReal |g a y|) hg.norm.ennreal_ofReal
  have hAm : Measurable A := Config.measurable_lintegral hc
    (f := fun a y => ENNReal.ofReal (g a y)) hg.ennreal_ofReal
  have hBm : Measurable B := Config.measurable_lintegral hc
    (f := fun a y => ENNReal.ofReal (-g a y)) hg.neg.ennreal_ofReal
  have e : (fun a => ∑' y : (c a).1, g a y.1) =
      fun a => if N a = ⊤ then 0 else (A a).toReal - (B a).toReal := by
    funext a
    by_cases h : N a = ⊤
    · rw [if_pos h]
      refine tsum_eq_zero_of_not_summable fun hs => ?_
      have h1 := hs.abs.tsum_ofReal_ne_top
      rw [hN] at h
      simp only at h
      rw [(c a).lintegral_meas] at h
      exact h1 h
    · rw [if_neg h]
      have hs : Summable fun y : (c a).1 => |g a y.1| := by
        rw [hN] at h
        simp only at h
        rw [(c a).lintegral_meas] at h
        have h1 := ENNReal.summable_toReal h
        refine h1.congr fun y => ?_
        rw [ENNReal.toReal_ofReal (abs_nonneg _)]
      have h1 : Summable fun y : (c a).1 => max (g a y.1) 0 :=
        Summable.of_nonneg_of_le (fun _ => le_max_right _ _)
          (fun y => max_le (le_abs_self _) (abs_nonneg _)) hs
      have h2 : Summable fun y : (c a).1 => max (-g a y.1) 0 :=
        Summable.of_nonneg_of_le (fun _ => le_max_right _ _)
          (fun y => max_le (neg_le_abs _) (abs_nonneg _)) hs
      have eA : (A a).toReal = ∑' y : (c a).1, max (g a y.1) 0 := by
        simp only [hA]
        rw [(c a).lintegral_meas, ENNReal.tsum_toReal_eq fun _ => ENNReal.ofReal_ne_top]
        exact tsum_congr fun y => ENNReal.toReal_ofReal'
      have eB : (B a).toReal = ∑' y : (c a).1, max (-g a y.1) 0 := by
        simp only [hB]
        rw [(c a).lintegral_meas, ENNReal.tsum_toReal_eq fun _ => ENNReal.ofReal_ne_top]
        exact tsum_congr fun y => ENNReal.toReal_ofReal'
      rw [eA, eB, ← h1.tsum_sub h2]
      refine tsum_congr fun y => ?_
      rcases le_total 0 (g a y.1) with h3 | h3
      · rw [max_eq_left h3, max_eq_right (by linarith)]; ring
      · rw [max_eq_right h3, max_eq_left (by linarith)]; ring
  rw [e]
  exact Measurable.ite (hNm (measurableSet_singleton ⊤)) measurable_const
    (hAm.ennreal_toReal.sub hBm.ennreal_toReal)

lemma tsum_cf {N : ℕ} {x : Fin N → Plane} (hx : Function.Injective x) (F : Plane → ℝ) :
    ∑' a : (cf x).1, F a.1 = ∑ i, F (x i) := by
  have h := (Equiv.ofInjective x hx).tsum_eq fun a : range x => F a.1
  rw [tsum_fintype] at h
  exact h.symm

lemma lintegral_cf {N : ℕ} {x : Fin N → Plane} (hx : Function.Injective x) (F : Plane → ℝ≥0∞) :
    ∫⁻ a, F a ∂(cf x).meas = ∑ i, F (x i) := by
  rw [Config.lintegral_meas]
  have h := (Equiv.ofInjective x hx).tsum_eq fun a : range x => F a.1
  rw [tsum_fintype] at h
  exact h.symm

/-! ### The weight -/

lemma measurable_wx2 (m n : ℝ) : Measurable fun q : Config × Plane => wx m n q.1 q.2 :=
  measurable_tsum_conf (α := Config × Plane) (c := fun q => q.1) measurable_fst
    (g := fun q y => Gen.V m n (dist q.2 y))
    ((measurable_V' m n).comp (measurable_fst.snd.dist measurable_snd))

lemma measurable_nb2 (n : ℝ) : Measurable fun q : Config × Plane => nb n q.1 q.2 :=
  Config.measurable_lintegral (α := Config × Plane) (c := fun q => q.1) measurable_fst
    (f := fun q y => ENNReal.ofReal (kd n (q.2 - y)))
    ((measurable_kd n).comp (measurable_fst.snd.sub measurable_snd)).ennreal_ofReal

/-- The energy of `T` in the field of `ξ`, minus `μ #T`. -/
noncomputable def hamT (m n μ : ℝ) (ξ T : Config) : ℝ :=
  (∑' a : T.1, wx m n T a.1) / 2 + ∑' a : T.1, wx m n ξ a.1 - μ * (T.meas univ).toReal

lemma measurable_hamT (m n μ : ℝ) : Measurable fun q : Config × Config => hamT m n μ q.1 q.2 := by
  unfold hamT
  have h1 : Measurable fun q : Config × Config => ∑' a : q.2.1, wx m n q.2 a.1 :=
    measurable_tsum_conf (α := Config × Config) (c := fun q => q.2) measurable_snd
      (g := fun q a => wx m n q.2 a) ((measurable_wx2 m n).comp (measurable_fst.snd.prodMk measurable_snd))
  have h2 : Measurable fun q : Config × Config => ∑' a : q.2.1, wx m n q.1 a.1 :=
    measurable_tsum_conf (α := Config × Config) (c := fun q => q.2) measurable_snd
      (g := fun q a => wx m n q.1 a) ((measurable_wx2 m n).comp (measurable_fst.fst.prodMk measurable_snd))
  have h3 : Measurable fun q : Config × Config => (q.2.meas univ).toReal :=
    (Config.measurable_meas_set (α := Config × Config) (c := fun q => q.2) (B := fun _ => univ)
      measurable_snd (measurable_snd MeasurableSet.univ)).ennreal_toReal
  exact ((h1.div_const 2).add h2).sub (h3.const_mul μ)

open Classical in
/-- The Boltzmann factor of `T` in the field of `ξ`. -/
noncomputable def gw (m n β μ : ℝ) (ξ T : Config) : ℝ≥0∞ :=
  if ∫⁻ a, nb n ξ a ∂T.meas = ⊤ then ⊤ else ENNReal.ofReal (Real.exp (-β * hamT m n μ ξ T))

lemma measurable_gw (m n β μ : ℝ) : Measurable fun q : Config × Config => gw m n β μ q.1 q.2 := by
  classical
  unfold gw
  have h1 : Measurable fun q : Config × Config => ∫⁻ a, nb n q.1 a ∂q.2.meas :=
    Config.measurable_lintegral (α := Config × Config) (c := fun q => q.2) measurable_snd
      (f := fun q a => nb n q.1 a) ((measurable_nb2 n).comp (measurable_fst.fst.prodMk measurable_snd))
  exact Measurable.ite (h1 (measurableSet_singleton ⊤)) measurable_const
    ((measurable_hamT m n μ).const_mul (-β)).exp.ennreal_ofReal

lemma measurable_gw' (m n β μ : ℝ) (ξ : Config) : Measurable (gw m n β μ ξ) :=
  (measurable_gw m n β μ).comp (measurable_const.prodMk measurable_id)

lemma hamT_cf (hn : 2 < n) (hm : n < m) (μ : ℝ) (ξ : Config) {N : ℕ} {x : Fin N → Plane}
    (hx : Function.Injective x) : hamT m n μ ξ (cf x) = ham m n μ ξ x := by
  classical
  unfold hamT ham
  have h1 : ((cf x).meas univ).toReal = N := by
    rw [← setLIntegral_one, Measure.restrict_univ, lintegral_cf hx]; simp
  have h2 : ∀ a, wx m n (cf x) a = ∑ j, Gen.V m n (dist a (x j)) := fun a =>
    tsum_cf hx fun y => Gen.V m n (dist a y)
  have h3 : ∑ i, ∑ j, Gen.V m n (dist (x i) (x j)) = 2 * Gen.energy m n x := by
    rw [← Gen.sum_offdiag_eq_two_energy]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    split_ifs with h
    · rw [h, dist_self, V_zero hn hm]
    · rfl
  rw [tsum_cf hx, tsum_cf hx, h1]
  simp only [h2]
  rw [h3]
  ring

lemma gw_cf (hn : 2 < n) (hm : n < m) (β μ : ℝ) (ξ : Config) {N : ℕ} {x : Fin N → Plane}
    (hx : Function.Injective x) : gw m n β μ ξ (cf x) = gWeight m n β μ ξ x := by
  classical
  unfold gw gWeight
  rw [lintegral_cf hx, hamT_cf hn hm μ ξ hx]
  have h : (∑ i, nb n ξ (x i) = ⊤) ↔ ¬ ∀ i, Summable fun y : ξ.1 => Gen.V m n (dist (x i) y.1) := by
    simp only [summable_iff hn hm, ENNReal.sum_eq_top, Finset.mem_univ, true_and, not_forall, not_not]
  by_cases h1 : ∑ i, nb n ξ (x i) = ⊤
  · rw [if_pos h1, if_neg (h.mp h1)]
  · rw [if_neg h1, if_pos (not_not.mp fun h2 => h1 (h.mpr h2))]
    rfl

lemma gw_ne_zero (m n β μ : ℝ) (ξ T : Config) : gw m n β μ ξ T ≠ 0 := by
  classical
  unfold gw
  split_ifs
  · exact ENNReal.top_ne_zero
  · exact (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne'

/-! ### The chain rule -/

lemma jn_cf {M N : ℕ} (x : Fin M → Plane) (y : Fin N → Plane) :
    jn (cf x) (cf y) = cf (Fin.append x y) := by
  apply Config.ext'
  change range y ∪ range x = range (Fin.append x y)
  ext z
  constructor
  · rintro (⟨i, rfl⟩ | ⟨i, rfl⟩)
    · exact ⟨Fin.natAdd M i, Fin.append_right x y i⟩
    · exact ⟨Fin.castAdd N i, Fin.append_left x y i⟩
  · rintro ⟨i, rfl⟩
    induction i using Fin.addCases with
    | left i => rw [Fin.append_left]; exact Or.inr ⟨i, rfl⟩
    | right i => rw [Fin.append_right]; exact Or.inl ⟨i, rfl⟩

lemma nb_jn (n : ℝ) (ξ : Config) {N : ℕ} (x : Fin N → Plane) (a : Plane) :
    nb n (jn ξ (cf x)) a ≤ nb n ξ a + ∑ i, ENNReal.ofReal (kd n (a - x i)) := by
  classical
  unfold nb
  have h1 : (jn ξ (cf x)).meas ≤ ξ.meas + (cf x).meas := by
    unfold Config.meas
    exact (Measure.restrict_union_le _ _).trans (le_of_eq (add_comm _ _))
  refine (lintegral_mono' h1 le_rfl).trans ?_
  rw [lintegral_add_measure]
  refine add_le_add_right ?_ _
  rw [Config.lintegral_meas]
  have h2 : Function.Surjective fun i : Fin N => (⟨x i, mem_range_self i⟩ : (cf x).1) := by
    rintro ⟨_, i, rfl⟩; exact ⟨i, rfl⟩
  refine (ENNReal.tsum_le_tsum_comp_of_surjective h2 fun b : (cf x).1 =>
    ENNReal.ofReal (kd n (a - b.1))).trans (le_of_eq ?_)
  rw [tsum_fintype]

lemma nb_jn_ne_top {ξ : Config} {a : Plane} (h : nb n ξ a ≠ ⊤) {N : ℕ} (x : Fin N → Plane) :
    nb n (jn ξ (cf x)) a ≠ ⊤ :=
  ne_top_of_le_ne_top (ENNReal.add_ne_top.mpr ⟨h, ENNReal.sum_ne_top.mpr fun _ _ =>
    ENNReal.ofReal_ne_top⟩) (nb_jn n ξ x a)

lemma wx_jn (hn : 2 < n) (hm : n < m) {ξ : Config} {a : Plane} (h : nb n ξ a ≠ ⊤) {N : ℕ}
    {x : Fin N → Plane} (hx : Function.Injective x) (hξ : ∀ i, x i ∉ ξ.1) :
    wx m n (jn ξ (cf x)) a = wx m n ξ a + ∑ i, Gen.V m n (dist a (x i)) := by
  unfold wx
  have hd : Disjoint (range x) ξ.1 := by
    rw [disjoint_left]; rintro _ ⟨i, rfl⟩ h; exact hξ i h
  have h1 : Summable ((fun y => Gen.V m n (dist a y)) ∘ ((↑) : range x → Plane)) := by
    have := (finite_range x).to_subtype
    exact Summable.of_finite
  have h2 : Summable ((fun y => Gen.V m n (dist a y)) ∘ ((↑) : ξ.1 → Plane)) :=
    (summable_iff hn hm ξ a).mpr h
  have h3 := h1.tsum_union_disjoint hd h2
  have h4 := tsum_cf hx fun y => Gen.V m n (dist a y)
  refine h3.trans ?_
  rw [add_comm]
  congr 1

/-- The chain rule for the energies. -/
lemma ham_append (hn : 2 < n) (hm : n < m) (μ : ℝ) {ξ : Config} (h : ∀ a, nb n ξ a ≠ ⊤) {M N : ℕ}
    {x : Fin M → Plane} (hx : Function.Injective x) (hξ : ∀ i, x i ∉ ξ.1) (y : Fin N → Plane) :
    ham m n μ ξ (Fin.append x y) = ham m n μ ξ x + ham m n μ (jn ξ (cf x)) y := by
  classical
  have hE : ∀ (k : ℕ) (z : Fin k → Plane),
      ∑ i, ∑ j, Gen.V m n (dist (z i) (z j)) = 2 * Gen.energy m n z := by
    intro k z
    rw [← Gen.sum_offdiag_eq_two_energy]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    split_ifs with h
    · rw [h, dist_self, V_zero hn hm]
    · rfl
  have h1 := hE _ (Fin.append x y)
  have h2 := hE _ x
  have h3 := hE _ y
  simp only [Fin.sum_univ_add, Fin.append_left, Fin.append_right, Finset.sum_add_distrib] at h1
  have h4 : ∑ i : Fin M, ∑ j : Fin N, Gen.V m n (dist (x i) (y j)) =
      ∑ j : Fin N, ∑ i : Fin M, Gen.V m n (dist (y j) (x i)) := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by rw [dist_comm]
  unfold ham
  simp only [Fin.sum_univ_add, Fin.append_left, Fin.append_right, wx_jn hn hm (h _) hx hξ,
    Finset.sum_add_distrib]
  push_cast
  linarith

/-- The chain rule for the Boltzmann factors. -/
lemma gw_jn (hn : 2 < n) (hm : n < m) (β μ : ℝ) {ξ : Config} (h : ∀ a, nb n ξ a ≠ ⊤) {M N : ℕ}
    {x : Fin M → Plane} (hx : Function.Injective x) (hξ : ∀ i, x i ∉ ξ.1) {y : Fin N → Plane}
    (hy : Function.Injective y) (hxy : ∀ i j, x i ≠ y j) :
    gw m n β μ ξ (jn (cf x) (cf y)) = gw m n β μ ξ (cf x) * gw m n β μ (jn ξ (cf x)) (cf y) := by
  have hi : Function.Injective (Fin.append x y) := by
    intro i j hij
    induction i using Fin.addCases with
    | left i =>
      induction j using Fin.addCases with
      | left j => rw [Fin.append_left, Fin.append_left] at hij; rw [hx hij]
      | right j => rw [Fin.append_left, Fin.append_right] at hij; exact absurd hij (hxy i j)
    | right i =>
      induction j using Fin.addCases with
      | left j => rw [Fin.append_left, Fin.append_right] at hij; exact absurd hij.symm (hxy j i)
      | right j => rw [Fin.append_right, Fin.append_right] at hij; rw [hy hij]
  rw [jn_cf, gw_cf hn hm β μ ξ hi, gw_cf hn hm β μ ξ hx, gw_cf hn hm β μ _ hy, gWeight_eq hn hm h,
    gWeight_eq hn hm h, gWeight_eq hn hm fun a => nb_jn_ne_top (h a) x,
    ham_append hn hm μ h hx hξ, mul_add, Real.exp_add, ENNReal.ofReal_mul (Real.exp_pos _).le]

/-! ### The conditional distributions -/

/-- The normalising integral with respect to `mQ Λ`. -/
noncomputable def zq (m n β μ : ℝ) (Λ : Set Plane) (ξ : Config) : ℝ≥0∞ := ∫⁻ T, gw m n β μ ξ T ∂mQ Λ

lemma measurable_zq (m n β μ : ℝ) (Λ : Set Plane) : Measurable (zq m n β μ Λ) :=
  (measurable_gw m n β μ).lintegral_prod_right'

/-- The conditional distribution in `Λ` with the configuration `ξ` outside. -/
noncomputable def gk (m n β μ : ℝ) (Λ : Set Plane) (ξ : Config) : Measure Config :=
  (zq m n β μ Λ ξ)⁻¹ • ((mQ Λ).withDensity (gw m n β μ ξ)).map (jn ξ)

lemma measurable_jn' (ξ : Config) : Measurable (jn ξ) :=
  measurable_jn.comp (measurable_const.prodMk measurable_id)

lemma lintegral_gk (m n β μ : ℝ) (Λ : Set Plane) (ξ : Config) {f : Config → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ S, f S ∂gk m n β μ Λ ξ =
      (zq m n β μ Λ ξ)⁻¹ * ∫⁻ T, gw m n β μ ξ T * f (jn ξ T) ∂mQ Λ := by
  unfold gk
  have h := lintegral_withDensity_eq_lintegral_mul (mQ Λ) (measurable_gw' m n β μ ξ)
    (hf.comp (measurable_jn' ξ))
  rw [lintegral_smul_measure, lintegral_map hf (measurable_jn' ξ)]
  exact congrArg _ h

lemma measurable_lintegral_gk (m n β μ : ℝ) (Λ : Set Plane) {f : Config → ℝ≥0∞} (hf : Measurable f) :
    Measurable fun ξ => ∫⁻ S, f S ∂gk m n β μ Λ ξ := by
  simp only [lintegral_gk _ _ _ _ _ _ hf]
  refine (measurable_zq m n β μ Λ).inv.mul ?_
  exact Measurable.lintegral_prod_right'
    (f := fun q : Config × Config => gw m n β μ q.1 q.2 * f (jn q.1 q.2))
    ((measurable_gw m n β μ).mul (hf.comp measurable_jn))

lemma measurable_gk (m n β μ : ℝ) (Λ : Set Plane) : Measurable (gk m n β μ Λ) := by
  refine Measure.measurable_of_measurable_coe _ fun B hB => ?_
  have h := measurable_lintegral_gk m n β μ Λ (measurable_one.indicator hB : Measurable (B.indicator 1))
  simpa only [lintegral_indicator_one hB] using h

lemma partG_eq (hn : 2 < n) (hm : n < m) (β μ : ℝ) {Λ : Set Plane} (hΛ : MeasurableSet Λ) (ξ : Config) :
    partG m n β μ Λ ξ = ENNReal.ofReal (Real.exp (-(volume Λ).toReal)) * zq m n β μ Λ ξ := by
  rw [zq, ← poissonInt_eq (measurable_gw' m n β μ ξ)]
  unfold partG
  refine le_antisymm (poissonInt_mono_ae hΛ fun N => ?_) (poissonInt_mono_ae hΛ fun N => ?_) <;>
  filter_upwards [ae_injective N] with x hx _
  · exact (gw_cf hn hm β μ ξ hx).ge
  · exact (gw_cf hn hm β μ ξ hx).le

lemma zq_ne_zero (hn : 2 < n) (hm : n < m) (β μ : ℝ) {Λ : Set Plane} (hΛ : MeasurableSet Λ)
    (ξ : Config) : zq m n β μ Λ ξ ≠ 0 := by
  intro h
  have := partG_ne_zero m n β μ Λ ξ
  rw [partG_eq hn hm β μ hΛ, h, mul_zero] at this
  exact this rfl

lemma zq_ne_top_iff (hn : 2 < n) (hm : n < m) (β μ : ℝ) {Λ : Set Plane} (hΛ : MeasurableSet Λ)
    (ξ : Config) : zq m n β μ Λ ξ ≠ ⊤ ↔ partG m n β μ Λ ξ ≠ ⊤ := by
  have h0 : ENNReal.ofReal (Real.exp (-(volume Λ).toReal)) ≠ 0 :=
    (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne'
  rw [partG_eq hn hm β μ hΛ]
  constructor
  · exact fun h => ENNReal.mul_ne_top ENNReal.ofReal_ne_top h
  · intro h h1
    rw [h1, ENNReal.mul_top h0] at h
    exact h rfl

/-- The conditional expectations in the DLR equations. -/
lemma dlr_eq (hn : 2 < n) (hm : n < m) (β μ : ℝ) {Λ : Set Plane} (hΛ : MeasurableSet Λ) (ξ : Config)
    {f : Config → ℝ≥0∞} (hf : Measurable f) :
    (partG m n β μ Λ ξ)⁻¹ * poissonInt Λ (fun _ x => gWeight m n β μ ξ x * f (ξ.add x)) =
      ∫⁻ S, f S ∂gk m n β μ Λ ξ := by
  have h0 : ENNReal.ofReal (Real.exp (-(volume Λ).toReal)) ≠ 0 :=
    (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne'
  have hF : Measurable fun T => gw m n β μ ξ T * f (jn ξ T) :=
    (measurable_gw' m n β μ ξ).mul (hf.comp (measurable_jn' ξ))
  have h1 : poissonInt Λ (fun _ x => gWeight m n β μ ξ x * f (ξ.add x)) =
      ENNReal.ofReal (Real.exp (-(volume Λ).toReal)) *
        ∫⁻ T, gw m n β μ ξ T * f (jn ξ T) ∂mQ Λ := by
    rw [← poissonInt_eq hF]
    refine le_antisymm (poissonInt_mono_ae hΛ fun N => ?_) (poissonInt_mono_ae hΛ fun N => ?_) <;>
    filter_upwards [ae_injective N] with x hx _
    · rw [gw_cf hn hm β μ ξ hx, add_eq_jn]
    · rw [gw_cf hn hm β μ ξ hx, add_eq_jn]
  rw [h1, partG_eq hn hm β μ hΛ, lintegral_gk _ _ _ _ _ _ hf,
    ENNReal.mul_inv (Or.inl h0) (Or.inl ENNReal.ofReal_ne_top)]
  calc _ = ((ENNReal.ofReal (Real.exp (-(volume Λ).toReal)))⁻¹ *
        ENNReal.ofReal (Real.exp (-(volume Λ).toReal))) * ((zq m n β μ Λ ξ)⁻¹ *
          ∫⁻ T, gw m n β μ ξ T * f (jn ξ T) ∂mQ Λ) := by ring
    _ = _ := by rw [ENNReal.inv_mul_cancel h0 ENNReal.ofReal_ne_top, one_mul]

lemma gk_univ (m n β μ : ℝ) (Λ : Set Plane) (ξ : Config) (h0 : zq m n β μ Λ ξ ≠ 0)
    (h1 : zq m n β μ Λ ξ ≠ ⊤) : gk m n β μ Λ ξ univ = 1 := by
  rw [← setLIntegral_one, Measure.restrict_univ, lintegral_gk _ _ _ _ _ _ measurable_const]
  simp only [mul_one]
  exact ENNReal.inv_mul_cancel h0 h1

end LJ.Exp
