import LJLow.GasPhase

/-!
# Both phases together (Proposition 14.7)
-/

namespace LJ.Low

open Finset Filter
open SimpleGraph (Reachable Adj)

/-! ### The weights of the clusters -/

/-- The weight `w(C)`, with `l = λ + 𝔥`. -/
noncomputable def wv (v β l : ℝ) (C : Finset Site) : ℝ := v * wz β l C

variable {v β l : ℝ}

lemma wv_nonneg (hv : 0 ≤ v) (C : Finset Site) : 0 ≤ wv v β l C := mul_nonneg hv (wz_pos C).le

lemma wv_tr (x : Site) (C : Finset Site) : wv v β l (tr x C) = wv v β l C := by
  rw [wv, wv, wz_tr]

lemma isSol_tr {x : Site} {E C : Finset Site} : IsSol (tr x E) (tr x C) ↔ IsSol E C := by
  refine ⟨fun h => ?_, fun h => h.tr x⟩
  have := h.tr (-x)
  rwa [tr_neg_tr, tr_neg_tr] at this

lemma clus_tr (x : Site) (T : Finset (Finset Site)) :
    clus (T.image (tr x)) = (clus T).image (tr x) := by
  ext C
  rw [mem_image, mem_clus]
  constructor
  · rintro ⟨Λ, hΛ, h⟩
    obtain ⟨Λ', hΛ', rfl⟩ := mem_image.mp hΛ
    refine ⟨tr (-x) C, mem_clus.mpr ⟨Λ', hΛ', ?_⟩, tr_tr_neg x C⟩
    rw [← isSol_tr (x := x), tr_tr_neg]; exact h
  · rintro ⟨C', hC', rfl⟩
    obtain ⟨Λ, hΛ, h⟩ := mem_clus.mp hC'
    exact ⟨tr x Λ, mem_image_of_mem _ hΛ, h.tr x⟩

lemma Zc_tr {w : Finset Site → ℝ} (hw : ∀ x C, w (tr x C) = w C) (x : Site) (W : Finset Site) :
    Zc w (tr x W) = Zc w W := by
  rw [Zc, cs_eq, intr_tr, cin_tr, clus_tr, gas_image _ (tr_injective x) (fun _ _ => far_tr) (hw x),
    ← cs_eq]; rfl

lemma Fc_eq (v β l : ℝ) (Λ : Finset Site) :
    Fc (wv v β l) Λ = v * SS β l (Zc (wv v β l)) Λ := by
  rw [Fc, SS, mul_sum]
  exact sum_congr rfl fun C _ => by rw [wv]; ring

lemma Fc_tr (x : Site) (Λ : Finset Site) : Fc (wv v β l) (tr x Λ) = Fc (wv v β l) Λ := by
  rw [Fc_eq, Fc_eq, SS_tr (Zc_tr wv_tr)]

/-! ### General lemmas -/

/-- The compatible subsets of `S`. -/
noncomputable def cfg {P : Type*} (R : P → P → Prop) (S : Finset P) : Finset (Finset P) :=
  @Finset.filter _ (fun X : Finset P => (X : Set P).Pairwise R) (Classical.decPred _) S.powerset

lemma mem_cfg {P : Type*} {R : P → P → Prop} {S X : Finset P} :
    X ∈ cfg R S ↔ X ⊆ S ∧ (X : Set P).Pairwise R := by
  rw [cfg, @mem_filter _ _ (Classical.decPred _), mem_powerset]

lemma gas_eq {P : Type*} (R : P → P → Prop) (K : P → ℝ) (S : Finset P) :
    gas R K S = ∑ X ∈ cfg R S, ∏ a ∈ X, K a := by
  rw [gas, cfg]

open Classical in
/-- Splitting off the elements with a property `u`. -/
lemma gas_split_le {P : Type*} [DecidableEq P] {R : P → P → Prop} {K : P → ℝ} (hK : ∀ a, 0 ≤ K a)
    (u : P → Prop) (S : Finset P) :
    gas R K S ≤ ∑ Y ∈ cfg R (S.filter u),
      (∏ a ∈ Y, K a) * gas R K (S.filter fun a => ¬ u a ∧ ∀ b ∈ Y, R b a) := by
  rw [gas_eq]
  have hmap : ∀ X ∈ cfg R S, X.filter u ∈ cfg R (S.filter u) := by
    intro X hX
    rw [mem_cfg] at hX ⊢
    exact ⟨filter_subset_filter _ hX.1, hX.2.mono (by exact_mod_cast filter_subset u X)⟩
  rw [← sum_fiberwise_of_maps_to hmap]
  refine sum_le_sum fun Y hY => ?_
  rw [gas_eq, mul_sum]
  refine le_trans (le_of_eq ?_) (sum_le_sum_of_subset_of_nonneg
    (s := ((cfg R S).filter fun X => X.filter u = Y).image fun X => X.filter fun a => ¬ u a) ?_ ?_)
  · rw [sum_image]
    · refine sum_congr rfl fun X hX => ?_
      have h1 := (mem_filter.mp hX).2
      rw [← h1]
      exact (prod_filter_mul_prod_filter_not X u K).symm
    · intro X hX X' hX' h
      have h1 := (mem_filter.mp hX).2
      have h2 := (mem_filter.mp hX').2
      rw [← filter_union_filter_not_eq u X, ← filter_union_filter_not_eq u X', h1, h2]
      exact congrArg (Y ∪ ·) h
  · intro X' hX'
    obtain ⟨X, hX, rfl⟩ := mem_image.mp hX'
    obtain ⟨h1, h2⟩ := mem_filter.mp hX
    rw [mem_cfg] at h1 ⊢
    refine ⟨fun a ha => ?_, h1.2.mono (by exact_mod_cast filter_subset _ X)⟩
    obtain ⟨h3, h4⟩ := mem_filter.mp ha
    refine mem_filter.mpr ⟨h1.1 h3, h4, fun b hb => ?_⟩
    rw [← h2] at hb
    obtain ⟨h5, h6⟩ := mem_filter.mp hb
    exact h1.2 (mem_coe.mpr h5) (mem_coe.mpr h3) fun h => h4 (h ▸ h6)
  · intro X' _ _
    exact mul_nonneg (prod_nonneg fun a _ => hK a) (prod_nonneg fun a _ => hK a)

/-- The hypothesis of Lemma 12.4 for sets with many boundary bonds. -/
lemma cover_sum {a t B : ℝ} (ha0 : 0 < a) (ha2 : a ≤ 2) (ht : 3 ≤ t) (hB : 8 ≤ B)
    (F : Finset (Finset Site))
    (hc : ∀ k₀ : ℕ, (∀ D ∈ F, k₀ ≤ bd (D : Set Site)) →
      ∑ D ∈ F, Real.exp (-t * bd (D : Set Site)) ≤ 2 * Real.exp (-(t - 2) * k₀))
    (hF : ∀ D ∈ F, B ≤ a * bd (D : Set Site)) :
    ∑ D ∈ F, Real.exp (-t * bd (D : Set Site)) ≤ 1 - Real.exp (-a) := by
  have h1 := hc ⌈B / a⌉₊ fun D hD => Nat.ceil_le.mpr (by
    rw [div_le_iff₀ ha0]; linarith [hF D hD])
  refine h1.trans ?_
  have h2 : B / a ≤ ⌈B / a⌉₊ := Nat.le_ceil _
  have hBa : 0 < B / a := by positivity
  have h3 : Real.exp (-(t - 2) * ⌈B / a⌉₊) ≤ Real.exp (-(B / a)) :=
    Real.exp_le_exp.mpr (by nlinarith)
  have h4 : Real.exp (-(B / a)) ≤ a / B := by
    rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by positivity), inv_div]
    linarith [Real.add_one_le_exp (B / a)]
  have h5 : a / B ≤ a / 8 := div_le_div_of_nonneg_left ha0.le (by norm_num) hB
  have h6 : Real.exp (-a) ≤ 1 - a / 3 := by
    have h7 : Real.exp (-a) * Real.exp a = 1 := by rw [← Real.exp_add]; simp
    have h8 := Real.add_one_le_exp a
    have h9 := Real.exp_pos (-a)
    have h10 : Real.exp (-a) * (a + 1) ≤ 1 := by
      have := mul_le_mul_of_nonneg_left h8 h9.le
      linarith
    have h11 : (1 - a / 3) * (a + 1) ≥ 1 := by nlinarith
    exact le_of_mul_le_mul_right (h10.trans h11) (by linarith)
  linarith

/-- `b(W ∖ T) ≤ b(W) + b(T)`. -/
lemma bd_sdiff_le' {W T : Finset Site} (h : T ⊆ W) :
    bd ((W \ T : Finset Site) : Set Site) ≤ bd (W : Set Site) + bd (T : Set Site) := by
  have h1 := bd_union (disjoint_sdiff (s := T) (t := W))
  rw [union_sdiff_of_subset h] at h1
  have h2 : cr T (W \ T) ≤ bd (T : Set Site) := by
    rw [cr, bd_eq_card]
    refine card_le_card fun e he => ?_
    obtain ⟨h5, h6⟩ := mem_filter.mp he
    exact mem_filter.mpr ⟨h5, (Finset.mem_sdiff.mp h6).2⟩
  omega

lemma bd_biUnion_le {Y : Finset (Finset Site)}
    (h : ((Y : Finset (Finset Site)) : Set (Finset Site)).Pairwise Disjoint) :
    bd ((Y.biUnion id : Finset Site) : Set Site) ≤ ∑ Λ ∈ Y, bd (Λ : Set Site) := by
  classical
  induction Y using Finset.induction_on with
  | empty => rw [biUnion_empty, bd_empty]; exact Nat.zero_le _
  | @insert Λ Y hΛ ih =>
    have ih' := ih (h.mono (by exact_mod_cast subset_insert Λ Y))
    have hd : Disjoint Λ (Y.biUnion id) := by
      rw [disjoint_biUnion_right]
      intro Λ' hΛ'
      exact h (mem_coe.mpr (mem_insert_self _ _)) (mem_coe.mpr (mem_insert_of_mem hΛ'))
        fun h' => hΛ (h' ▸ hΛ')
    have h1 := bd_union hd
    rw [biUnion_insert, sum_insert hΛ]
    show bd ((Λ ∪ Y.biUnion id : Finset Site) : Set Site) ≤ _
    omega

lemma card_biUnion_eq {Y : Finset (Finset Site)}
    (h : ((Y : Finset (Finset Site)) : Set (Finset Site)).Pairwise Disjoint) :
    (Y.biUnion id).card = ∑ Λ ∈ Y, Λ.card :=
  card_biUnion fun _ h1 _ h2 hne => h h1 h2 hne

/-! ### The proposition -/

/-- The standing assumptions on the parameters. -/
structure Par (v β l : ℝ) : Prop where
  hv : 1 ≤ v
  hβ : 2000 ≤ β
  hvβ : Real.log v ≤ β / 100
  hl : |l - hst| ≤ 1

/-- `Z`. -/
noncomputable abbrev ZZ (v β l : ℝ) : Finset Site → ℝ := Zc (wv v β l)

/-- `F`. -/
noncomputable abbrev FF (v β l : ℝ) : Finset Site → ℝ := Fc (wv v β l)

/-- `K'`. -/
noncomputable abbrev KK (v β l : ℝ) : Finset Site → ℝ := Ks (β / 4) (FF v β l)

/-- The pressure of the solid. -/
noncomputable abbrev pS (v β l : ℝ) : ℝ := ps β l (ZZ v β l)

/-- The pressure of the dilute phase. -/
noncomputable abbrev pG (v β l : ℝ) : ℝ := pg (KK v β l)

/-- `q = max (p_g, p_*)`. -/
noncomputable def qq (v β l : ℝ) : ℝ := max (pG v β l) (pS v β l)

section joint

variable (h : Par v β l)
include h

lemma Par.v0 : 0 ≤ v := zero_le_one.trans h.hv

lemma Par.w0 (C : Finset Site) : 0 ≤ wv v β l C := wv_nonneg h.v0 C

lemma Par.Z1 (W : Finset Site) : 1 ≤ ZZ v β l W := one_le_Zc h.w0 W

lemma Par.Z0 (W : Finset Site) : 0 ≤ ZZ v β l W := zero_le_one.trans (h.Z1 W)

lemma Par.F0 (Λ : Finset Site) : 0 ≤ FF v β l Λ := Fc_nonneg h.w0 Λ

lemma Par.K0 (Λ : Finset Site) : 0 ≤ KK v β l Λ := Ks_nonneg h.F0 Λ

lemma Par.eg_le : eg (β / 4) ≤ Real.exp (-(β / 2)) := by
  have h1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have h2 := h.hβ
  calc eg (β / 4) ≤ Real.exp 1 * Real.exp (-(β / 4 - 2) * 4) := by unfold eg; gcongr
    _ = Real.exp (1 + -(β / 4 - 2) * 4) := (Real.exp_add _ _).symm
    _ ≤ _ := Real.exp_le_exp.mpr (by linarith)

lemma Par.eg_small : eg (β / 4) ≤ 1 / 100 := by
  refine h.eg_le.trans ?_
  have h2 := h.hβ
  have h3 : Real.exp (-(β / 2)) * Real.exp (β / 2) = 1 := by rw [← Real.exp_add]; simp
  have h4 : (100 : ℝ) ≤ Real.exp (β / 2) := by linarith [Real.add_one_le_exp (β / 2)]
  have h5 := Real.exp_pos (-(β / 2))
  nlinarith

lemma Par.pG_nonneg : 0 ≤ pG v β l := pg_nonneg h.K0 Ks_le (by linarith [h.hβ])

lemma Par.pG_le : pG v β l ≤ eg (β / 4) := pg_le h.K0 Ks_le (by linarith [h.hβ])

lemma Par.pS_ge : l - hst ≤ pS v β l :=
  le_ps (by linarith [h.hβ]) h.Z0 (Zc_tr wv_tr)

lemma Par.pS_le : pS v β l ≤ l - hst + Real.exp (-(β / 3)) :=
  ps_le' (by linarith [h.hβ]) h.Z0 (Zc_tr wv_tr)

lemma Par.pS_lower (E : Finset Site) : pS v β l * E.card - (β / 2 + 5) * bd (E : Set Site) ≤
    Real.log (SS β l (Us β l (ZZ v β l)) E) :=
  Us_lower (by linarith [h.hβ]) h.Z0 (Zc_tr wv_tr) E

lemma Par.pS_upper {Λ : Finset Site} (hΛ : InC Λ) : Real.log (SS β l (Us β l (ZZ v β l)) Λ) ≤
    pS v β l * Λ.card - (β / 2 - 7) * bd (Λ : Set Site) := by
  have hβ := h.hβ
  refine solid_upper (by linarith) (Us_nonneg h.Z0) (Us_tr (Zc_tr wv_tr)) h.pS_lower ?_ hΛ
  intro δ hδ
  have h1 := ps_tendsto (l := l) (by linarith : 200 ≤ β) h.Z0 (Zc_tr wv_tr)
  exact (h1.eventually (gt_mem_nhds (by linarith : pS v β l < pS v β l + δ))).mono fun _ h => h.le

lemma Par.a_le : qq v β l - pS v β l ≤ 2 ∧ qq v β l - pG v β l ≤ 2 := by
  have h1 := h.pG_nonneg
  have h2 := h.pG_le
  have h3 := h.eg_small
  have h4 := h.pS_ge
  have h5 := h.pS_le
  have h6 := abs_le.mp h.hl
  have h7 : Real.exp (-(β / 3)) ≤ 1 := exp_neg_le_one (by linarith [h.hβ])
  unfold qq
  constructor
  · rcases max_cases (pG v β l) (pS v β l) with ⟨h8, _⟩ | ⟨h8, _⟩ <;> rw [h8] <;> linarith
  · rcases max_cases (pG v β l) (pS v β l) with ⟨h8, _⟩ | ⟨h8, _⟩ <;> rw [h8] <;> linarith

/-- The two bounds of (14.16). -/
def BF (v β l : ℝ) (Λ : Finset Site) : Prop :=
  FF v β l Λ ≤ Real.exp (qq v β l * Λ.card - (β / 2 - 7 - Real.log v) * bd (Λ : Set Site))

def BZ (v β l : ℝ) (W : Finset Site) : Prop :=
  ZZ v β l W ≤ Real.exp (qq v β l * W.card + 6 * eg (β / 4) * bd (W : Set Site))

/-- Unstable holes have many boundary bonds. -/
lemma Par.unst_hole {H : Finset Site} (hH : H.Nonempty) (hZ : BZ v β l H)
    (hu : Us β l (ZZ v β l) H < ZZ v β l H) :
    β ≤ (qq v β l - pS v β l) * bd (H : Set Site) := by
  have hβ := h.hβ
  have h1 := ps_cap (l := l) (by linarith : 200 ≤ β) h.Z0 (Zc_tr wv_tr) hH hu
  have h2 := Real.exp_lt_exp.mp (h1.trans_le hZ)
  have h3 : (4 : ℝ) ≤ bd (H : Set Site) := bd_nonempty hH
  have h4 : (16 : ℝ) * H.card ≤ (bd (H : Set Site) : ℝ) ^ 2 := by exact_mod_cast card_le_bd H
  have h5 := h.eg_small
  have h6 : 0 ≤ qq v β l - pS v β l := sub_nonneg.mpr (le_max_right _ _)
  set b : ℝ := (bd (H : Set Site) : ℝ) with hb
  set a := qq v β l - pS v β l with ha
  have h7 : (β / 8 - 2) * b ≤ a * H.card := by
    have h8 : 6 * eg (β / 4) * b ≤ 1 / 2 * b := by nlinarith
    have h9 : a * H.card = qq v β l * H.card - ps β l (ZZ v β l) * H.card := by rw [ha]; ring
    rw [h9]
    nlinarith
  have h8 : 16 * (a * H.card) ≤ a * b ^ 2 := by nlinarith
  have h9 : 16 * (β / 8 - 2) * b ≤ (a * b) * b := by nlinarith
  have h10 := le_of_mul_le_mul_right h9 (by linarith)
  linarith

/-- Unstable sets of the class `𝒞` have many boundary bonds. -/
lemma Par.unst_set {Λ : Finset Site} (hΛ : InC Λ) (hF : BF v β l Λ)
    (hu : Real.exp (-(β / 4) * bd (Λ : Set Site)) * gas Comp (KK v β l) (cs Λ) < FF v β l Λ) :
    β ≤ (qq v β l - pG v β l) * bd (Λ : Set Site) := by
  have hβ := h.hβ
  have ht : 3 ≤ β / 4 := by linarith
  have h3 : (4 : ℝ) ≤ bd (Λ : Set Site) := bd_nonempty hΛ.1
  have h4 : (16 : ℝ) * Λ.card ≤ (bd (Λ : Set Site) : ℝ) ^ 2 := by exact_mod_cast card_le_bd Λ
  have h5 := h.eg_small
  have h5' := eg_pos (β / 4)
  have h6 : 0 ≤ qq v β l - pG v β l := sub_nonneg.mpr (le_max_left _ _)
  have h1 : pG v β l * Λ.card - 2 * eg (β / 4) * bd (Λ : Set Site) ≤
      Real.log (gas Comp (KK v β l) (cs Λ)) := by
    have h7 := gas_lower h.K0 (Ks_tr Fc_tr) Ks_le ht Λ
    have h8 : Yg (KK v β l) Λ ≤ gas Comp (KK v β l) (cs Λ) *
        Real.exp (eg (β / 4) * bd (Λ : Set Site)) := by
      classical
      have h9 := gas_le_mul (R := Comp) (K := KK v β l) (fun _ _ h => h.symm) h.K0
        (S := cs Λ) (S' := cin Λ) (by rw [cs_eq]; exact cin_mono (intr_subset Λ))
      refine h9.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_)
        (zero_le_one.trans (one_le_gas h.K0 _)))
      refine (sum_meet_le Ks_le ht _ (Λ \ intr Λ) fun Λ' hΛ' => ?_).trans ?_
      · obtain ⟨h10, h11⟩ := Finset.mem_sdiff.mp hΛ'
        obtain ⟨h12, h13⟩ := mem_cin.mp h10
        refine ⟨h13, ?_⟩
        by_contra hn
        push Not at hn
        refine h11 (mem_cs.mpr ⟨fun y hy => ?_, h13⟩)
        by_contra hy'
        exact hn y hy (Finset.mem_sdiff.mpr ⟨h12 hy, hy'⟩)
      · refine mul_le_mul_of_nonneg_left ?_ h5'.le
        exact_mod_cast card_bdry_le Λ
    have h9 : 0 < gas Comp (KK v β l) (cs Λ) := zero_lt_one.trans_le (one_le_gas h.K0 _)
    have h10 := Real.log_le_log (Yg_pos h.K0 Λ) h8
    rw [Real.log_mul h9.ne' (Real.exp_pos _).ne', Real.log_exp] at h10
    linarith
  have h9 : 0 < gas Comp (KK v β l) (cs Λ) := zero_lt_one.trans_le (one_le_gas h.K0 _)
  have h2 := Real.log_lt_log (mul_pos (Real.exp_pos _) h9) (hu.trans_le hF)
  rw [Real.log_mul (Real.exp_pos _).ne' h9.ne', Real.log_exp, Real.log_exp] at h2
  have hvβ := h.hvβ
  set b : ℝ := (bd (Λ : Set Site) : ℝ) with hb
  have h7 : (β / 16) * b ≤ (qq v β l - pG v β l) * Λ.card := by
    have h8 : 2 * eg (β / 4) * b ≤ 1 * b := by nlinarith
    have h10 : Real.log v * b ≤ β / 100 * b := by nlinarith
    nlinarith
  have h8 : 16 * ((qq v β l - pG v β l) * Λ.card) ≤ (qq v β l - pG v β l) * b ^ 2 := by nlinarith
  have h9 : β * b ≤ ((qq v β l - pG v β l) * b) * b := by nlinarith
  exact le_of_mul_le_mul_right h9 (by linarith)

/-- The first bound, given the second one for smaller sets. -/
lemma Par.step_F {Λ : Finset Site} (hΛ : InC Λ)
    (ih : ∀ H : Finset Site, H.card < Λ.card → BZ v β l H) : BF v β l Λ := by
  classical
  have hβ := h.hβ
  set Z := ZZ v β l with hZdef
  set U := Us β l Z with hUdef
  set a := qq v β l - pS v β l with ha
  have ha0 : 0 ≤ a := sub_nonneg.mpr (le_max_right _ _)
  have hU0 : ∀ H, 0 ≤ U H := Us_nonneg h.Z0
  set b : ℝ := (bd (Λ : Set Site) : ℝ) with hb
  have hb4 : 4 ≤ b := bd_nonempty hΛ.1
  let unst : Finset Site → Prop := fun H => U H < Z H
  let Y : Finset Site → Finset (Finset Site) := fun C => (scs (Λ \ C)).filter unst
  have hholes : ∀ C, IsSol Λ C → ∀ H ∈ scs (Λ \ C), InH H ∧ H ⊆ Λ ∧ Disjoint H (rim Λ) ∧
      H.card < Λ.card := by
    intro C hC H hH
    obtain ⟨h1, h2⟩ := hC.hole_disjoint_rim hH
    refine ⟨hC.inH hΛ.2.1 (hC.nonempty hΛ.1) hH, h1, h2, card_lt_card ⟨h1, fun hs => ?_⟩⟩
    obtain ⟨x, hx⟩ := rim_nonempty hΛ.1
    exact disjoint_left.mp h2 (hs (mem_rim.mp hx).1) hx
  set 𝒟 : Finset (Finset Site) := Λ.powerset.filter fun H => InH H ∧ H.card < Λ.card ∧ unst H
    with h𝒟
  let ϖ : Finset Site → ℝ := fun H => Real.exp (-(β / 2 - 8) * bd (H : Set Site))
  -- the sum over the families of unstable holes
  have h1 : SS β l Z Λ ≤ ∑ X ∈ (Sol Λ).image Y, (∏ H ∈ X, Z H) * SS β l U (Λ \ X.biUnion id) := by
    rw [SS, ← sum_fiberwise_of_maps_to (g := Y) (t := (Sol Λ).image Y)
      fun C hC => mem_image_of_mem Y hC]
    refine sum_le_sum fun X _ => ?_
    rw [SS, mul_sum]
    refine sum_le_sum_inj id ?_ (fun _ _ _ _ h => h) ?_ ?_
    · intro C hC
      obtain ⟨h2, h3⟩ := mem_filter.mp hC
      have h4 := ((mem_Sol.mp h2).unfill (Y := Y C) (filter_subset _ _)).1
      rw [h3] at h4
      exact mem_Sol.mpr h4
    · intro C hC
      obtain ⟨h2, h3⟩ := mem_filter.mp hC
      have h4 := ((mem_Sol.mp h2).unfill (Y := Y C) (filter_subset _ _)).2
      have h5 : ∏ H ∈ scs (Λ \ C), Z H = (∏ H ∈ X, Z H) * ∏ H ∈ scs (Λ \ C) \ X, Z H := by
        rw [mul_comm, prod_sdiff]
        rw [← h3]; exact filter_subset _ _
      have h6 : ∏ H ∈ scs (Λ \ C) \ X, Z H = ∏ H ∈ scs (Λ \ C) \ X, U H := by
        refine prod_congr rfl fun H hH => ?_
        obtain ⟨h7, h8⟩ := Finset.mem_sdiff.mp hH
        refine le_antisymm (not_lt.mp fun h9 => h8 ?_) (Us_le h.Z0 H)
        rw [← h3]; exact mem_filter.mpr ⟨h7, h9⟩
      rw [h3] at h4
      show wz β l C * ∏ H ∈ scs (Λ \ C), Z H ≤ (∏ H ∈ X, Z H) *
        (wz β l C * ∏ H ∈ scs ((Λ \ X.biUnion id) \ C), U H)
      rw [h4, h5, h6]
      exact le_of_eq (by ring)
    · intro C _
      exact mul_nonneg (prod_nonneg fun H _ => h.Z0 H)
        (mul_nonneg (wz_pos C).le (prod_nonneg fun H _ => hU0 H))
  have h2 : ∀ X ∈ (Sol Λ).image Y, (∏ H ∈ X, Z H) * SS β l U (Λ \ X.biUnion id) ≤
      Real.exp (pS v β l * Λ.card - (β / 2 - 7) * b) *
        ∏ H ∈ X, (ϖ H * Real.exp (a * H.card)) := by
    intro X hX
    obtain ⟨C, hC, rfl⟩ := mem_image.mp hX
    rw [mem_Sol] at hC
    have h3 : ∀ H ∈ Y C, H ∈ scs (Λ \ C) := fun H hH => (mem_filter.mp hH).1
    have h4 := solid_upper_sub (β := β) (l := l) hU0 h.pS_lower (h.pS_upper hΛ) (Y C)
      (fun H hH => (hholes C hC H (h3 H hH)).1) (fun H hH => (hholes C hC H (h3 H hH)).2.1)
      (fun H hH => (hholes C hC H (h3 H hH)).2.2.1)
      fun H hH H' hH' hne => ⟨scs_disjoint (h3 H hH) (h3 H' hH') hne,
        fun x hx y hy => scs_not_star (h3 H hH) (h3 H' hH') hne hx hy⟩
    have h5 : ∏ H ∈ Y C, Z H ≤ ∏ H ∈ Y C, Real.exp (qq v β l * H.card + bd (H : Set Site)) := by
      refine prod_le_prod₀ (fun H _ => h.Z0 H) fun H hH => ?_
      refine (ih H (hholes C hC H (h3 H hH)).2.2.2).trans (Real.exp_le_exp.mpr ?_)
      have h6 := h.eg_small
      have h7 : (0 : ℝ) ≤ bd (H : Set Site) := Nat.cast_nonneg _
      nlinarith
    calc _ ≤ (∏ H ∈ Y C, Real.exp (qq v β l * H.card + bd (H : Set Site))) *
          (Real.exp (pS v β l * Λ.card - (β / 2 - 7) * b) *
            ∏ H ∈ Y C, Real.exp (-pS v β l * H.card - (β / 2 - 7) * bd (H : Set Site))) :=
          mul_le_mul h5 h4 (SS_nonneg hU0 _) (prod_nonneg fun _ _ => (Real.exp_pos _).le)
      _ = Real.exp (pS v β l * Λ.card - (β / 2 - 7) * b) *
          ∏ H ∈ Y C, (Real.exp (qq v β l * H.card + bd (H : Set Site)) *
            Real.exp (-pS v β l * H.card - (β / 2 - 7) * bd (H : Set Site))) := by
          rw [prod_mul_distrib]; ring
      _ = _ := by
          congr 1
          refine prod_congr rfl fun H _ => ?_
          rw [← Real.exp_add, ← Real.exp_add, ha]
          congr 1; ring
  -- Lemma 12.4
  have h3 : ∑ X ∈ (Sol Λ).image Y, ∏ H ∈ X, (ϖ H * Real.exp (a * H.card)) ≤
      Real.exp (a * Λ.card) := by
    refine le_trans ?_ (cover (a := a) 𝒟 (fun D hD => (mem_filter.mp hD).2.1.1) ϖ
      (fun D => (Real.exp_pos _).le) (fun q => ?_) Λ)
    · rw [gas_eq]
      refine sum_le_sum_of_subset_of_nonneg ?_ fun X _ _ => prod_nonneg fun H _ =>
        mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le
      intro X hX
      obtain ⟨C, hC, rfl⟩ := mem_image.mp hX
      rw [mem_Sol] at hC
      rw [mem_cfg]
      constructor
      · intro H hH
        obtain ⟨h4, h5⟩ := mem_filter.mp hH
        obtain ⟨h6, h7, _, h8⟩ := hholes C hC H h4
        exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_powerset.mpr h7, h6, h8, h5⟩, h7⟩
      · intro H hH H' hH' hne
        exact scs_disjoint (mem_filter.mp hH).1 (mem_filter.mp hH').1 hne
    · have h4 : ∀ D ∈ 𝒟.filter (q ∈ ·), InH D ∧ q ∈ D ∧ β ≤ a * bd (D : Set Site) := by
        intro D hD
        obtain ⟨h5, h6⟩ := mem_filter.mp hD
        obtain ⟨_, h7, h8, h9⟩ := mem_filter.mp h5
        exact ⟨h7, h6, h.unst_hole h7.1 (ih D h8) h9⟩
      rcases ha0.eq_or_lt with h5 | h5
      · have h6 : 𝒟.filter (q ∈ ·) = ∅ := by
          refine eq_empty_of_forall_notMem fun D hD => ?_
          have := (h4 D hD).2.2
          rw [← h5, zero_mul] at this
          linarith
        rw [h6, sum_empty, ← h5]; simp
      · exact cover_sum h5 h.a_le.1 (by linarith) (by linarith : 8 ≤ β) _
          (fun k₀ hk => sum_exp_inH q _ k₀ (fun D hD => ⟨(h4 D hD).1, (h4 D hD).2.1, hk D hD⟩)
            (by linarith)) fun D hD => (h4 D hD).2.2
  have h4 : SS β l Z Λ ≤ Real.exp (qq v β l * Λ.card - (β / 2 - 7) * b) := by
    refine (h1.trans (sum_le_sum h2)).trans ?_
    rw [← mul_sum]
    refine (mul_le_mul_of_nonneg_left h3 (Real.exp_pos _).le).trans (le_of_eq ?_)
    rw [← Real.exp_add, ha]; congr 1; ring
  rw [BF, FF, Fc_eq]
  have hv0 : 0 < v := zero_lt_one.trans_le h.hv
  have hlv : 0 ≤ Real.log v := Real.log_nonneg h.hv
  calc v * SS β l Z Λ ≤ Real.exp (Real.log v * b) *
        Real.exp (qq v β l * Λ.card - (β / 2 - 7) * b) := by
        refine mul_le_mul ?_ h4 (SS_nonneg h.Z0 _) (Real.exp_pos _).le
        calc v = Real.exp (Real.log v) := (Real.exp_log hv0).symm
          _ ≤ _ := Real.exp_le_exp.mpr (by nlinarith)
    _ = _ := by rw [← Real.exp_add]; congr 1; ring

/-- The second bound, given the first one for smaller sets. -/
lemma Par.step_Z {W : Finset Site}
    (ih : ∀ Λ : Finset Site, InC Λ → Λ.card < W.card → BF v β l Λ) : BZ v β l W := by
  classical
  have hβ := h.hβ
  have ht : 3 ≤ β / 4 := by linarith
  set K := KK v β l with hKdef
  set F := FF v β l with hFdef
  set ε := eg (β / 4) with hε
  have hε0 : 0 < ε := eg_pos _
  have hε1 : ε ≤ 1 / 100 := h.eg_small
  set a := qq v β l - pG v β l with ha
  have ha0 : 0 ≤ a := sub_nonneg.mpr (le_max_left _ _)
  let unst : Finset Site → Prop := fun Λ =>
    Real.exp (-(β / 4) * bd (Λ : Set Site)) * gas Comp K (cs Λ) < F Λ
  let ϖ : Finset Site → ℝ := fun Λ => Real.exp (-(β / 2 - 8 - Real.log v) * bd (Λ : Set Site))
  have hcard : ∀ Λ ∈ cs W, Λ.card < W.card := by
    intro Λ hΛ
    obtain ⟨h1, h2⟩ := mem_cs.mp hΛ
    obtain ⟨x, hx⟩ := h2.1
    exact card_lt_of_subset_intr ⟨x, intr_subset W (h1 hx)⟩ h1
  have h1 : Zc (wv v β l) W ≤ _ := (Zc_eq _ W).le.trans (gas_split_le h.F0 unst (cs W))
  have h2 : ∀ Y ∈ cfg Far ((cs W).filter unst),
      (∏ Λ ∈ Y, F Λ) * gas Far F ((cs W).filter fun Λ => ¬ unst Λ ∧ ∀ b ∈ Y, Far b Λ) ≤
        Real.exp (pG v β l * W.card + 6 * ε * bd (W : Set Site)) *
          ∏ Λ ∈ Y, (ϖ Λ * Real.exp (a * Λ.card)) := by
    intro Y hY
    obtain ⟨hYs, hYp⟩ := mem_cfg.mp hY
    have hYc : ∀ Λ ∈ Y, Λ ∈ cs W := fun Λ hΛ => (mem_filter.mp (hYs hΛ)).1
    have hYd : ((Y : Finset (Finset Site)) : Set (Finset Site)).Pairwise Disjoint :=
      hYp.mono' fun _ _ h => h.1
    set T := Y.biUnion id with hT
    have hTW : T ⊆ W := by
      intro x hx
      obtain ⟨Λ, hΛ, hxΛ⟩ := mem_biUnion.mp hx
      exact intr_subset W ((mem_cs.mp (hYc Λ hΛ)).1 hxΛ)
    -- the stable sets
    have h3 : gas Far F ((cs W).filter fun Λ => ¬ unst Λ ∧ ∀ b ∈ Y, Far b Λ) ≤ Yg K (W \ T) := by
      set S₁ := (cs W).filter fun Λ => ∀ b ∈ Y, Far b Λ with hS₁
      have hcl : Closed S₁ := by
        refine ⟨fun Λ hΛ => (mem_cs.mp (mem_filter.mp hΛ).1).2, fun Λ hΛ Λ' h' hs => ?_⟩
        obtain ⟨h4, h5⟩ := mem_filter.mp hΛ
        exact mem_filter.mpr ⟨(closed_cs W).2 Λ h4 Λ' h' hs, fun b hb =>
          (h5 b hb).mono (Subset.refl _) (hs.trans (intr_subset _))⟩
      calc _ = gas Far (KZ (β / 4) F) ((cs W).filter fun Λ => ¬ unst Λ ∧ ∀ b ∈ Y, Far b Λ) := by
            refine gas_congr fun Λ hΛ => (KZ_eq h.F0 ?_ ?_).symm
            · exact (mem_cs.mp (mem_filter.mp hΛ).1).2.1
            · exact not_lt.mp (mem_filter.mp hΛ).2.1
        _ ≤ gas Far (KZ (β / 4) F) S₁ := by
            refine gas_mono (KZ_nonneg h.F0) fun Λ hΛ => ?_
            obtain ⟨h4, _, h5⟩ := mem_filter.mp hΛ
            exact mem_filter.mpr ⟨h4, h5⟩
        _ = gas Comp K S₁ := (gas_nested K S₁ hcl).symm
        _ ≤ _ := by
            refine gas_mono h.K0 fun Λ hΛ => ?_
            obtain ⟨h4, h5⟩ := mem_filter.mp hΛ
            obtain ⟨h6, h7⟩ := mem_cs.mp h4
            refine mem_cin.mpr ⟨fun x hx => Finset.mem_sdiff.mpr
              ⟨intr_subset W (h6 hx), fun hn => ?_⟩, h7⟩
            obtain ⟨Λ', hΛ', hx'⟩ := mem_biUnion.mp hn
            exact disjoint_left.mp (h5 Λ' hΛ').1 hx' hx
    have h4 : Yg K (W \ T) ≤ Real.exp (pG v β l * W.card + 6 * ε * bd (W : Set Site)) *
        ∏ Λ ∈ Y, Real.exp (-pG v β l * Λ.card + 6 * ε * bd (Λ : Set Site)) := by
      rw [← Real.exp_sum, ← Real.exp_add, ← Real.log_le_iff_le_exp (Yg_pos h.K0 _)]
      refine (gas_upper h.K0 (Ks_tr Fc_tr) Ks_le ht (W \ T)).trans ?_
      have h5 : ((W \ T).card : ℝ) = W.card - ∑ Λ ∈ Y, (Λ.card : ℝ) := by
        have h6 := card_sdiff_add_card_eq_card hTW
        rw [card_biUnion_eq hYd] at h6
        rw [← h6]; push_cast; ring
      have h6 : (bd ((W \ T : Finset Site) : Set Site) : ℝ) ≤
          bd (W : Set Site) + ∑ Λ ∈ Y, (bd (Λ : Set Site) : ℝ) := by
        exact_mod_cast (bd_sdiff_le' hTW).trans (Nat.add_le_add_left (bd_biUnion_le hYd) _)
      rw [h5, sum_add_distrib, ← mul_sum, ← mul_sum]
      have h7 := mul_le_mul_of_nonneg_left h6 (by positivity : 0 ≤ 6 * ε)
      linarith
    have h5 : ∏ Λ ∈ Y, F Λ ≤ ∏ Λ ∈ Y,
        Real.exp (qq v β l * Λ.card - (β / 2 - 7 - Real.log v) * bd (Λ : Set Site)) :=
      prod_le_prod₀ (fun Λ _ => h.F0 Λ) fun Λ hΛ =>
        ih Λ (mem_cs.mp (hYc Λ hΛ)).2 (hcard Λ (hYc Λ hΛ))
    calc _ ≤ (∏ Λ ∈ Y, Real.exp (qq v β l * Λ.card - (β / 2 - 7 - Real.log v) * bd (Λ : Set Site))) *
          (Real.exp (pG v β l * W.card + 6 * ε * bd (W : Set Site)) *
            ∏ Λ ∈ Y, Real.exp (-pG v β l * Λ.card + 6 * ε * bd (Λ : Set Site))) :=
          mul_le_mul h5 (h3.trans h4) (zero_le_one.trans (one_le_gas h.F0 _))
            (prod_nonneg fun _ _ => (Real.exp_pos _).le)
      _ = Real.exp (pG v β l * W.card + 6 * ε * bd (W : Set Site)) *
          ∏ Λ ∈ Y, (Real.exp (qq v β l * Λ.card - (β / 2 - 7 - Real.log v) * bd (Λ : Set Site)) *
            Real.exp (-pG v β l * Λ.card + 6 * ε * bd (Λ : Set Site))) := by
          rw [prod_mul_distrib]; ring
      _ ≤ _ := by
          refine mul_le_mul_of_nonneg_left (prod_le_prod₀ (fun Λ _ => mul_nonneg
            (Real.exp_pos _).le (Real.exp_pos _).le) fun Λ _ => ?_) (Real.exp_pos _).le
          rw [← Real.exp_add, ← Real.exp_add, Real.exp_le_exp, ha]
          have h6 : (0 : ℝ) ≤ bd (Λ : Set Site) := Nat.cast_nonneg _
          have h7 : 6 * ε * bd (Λ : Set Site) ≤ 1 * bd (Λ : Set Site) :=
            mul_le_mul_of_nonneg_right (by linarith) h6
          linarith
  have h3 : ∑ Y ∈ cfg Far ((cs W).filter unst),
        ∏ Λ ∈ Y, (ϖ Λ * Real.exp (a * Λ.card)) ≤ Real.exp (a * W.card) := by
    refine le_trans ?_ (cover (a := a) ((cs W).filter unst)
      (fun D hD => (mem_cs.mp (mem_filter.mp hD).1).2.1) ϖ
      (fun D => (Real.exp_pos _).le) (fun q => ?_) W)
    · rw [gas_eq]
      refine sum_le_sum_of_subset_of_nonneg ?_ fun X _ _ => prod_nonneg fun H _ =>
        mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le
      intro X hX
      rw [mem_cfg] at hX ⊢
      refine ⟨fun Λ hΛ => mem_filter.mpr ⟨hX.1 hΛ, ?_⟩, hX.2.mono' fun _ _ h => h.1⟩
      exact (mem_cs.mp (mem_filter.mp (hX.1 hΛ)).1).1.trans (intr_subset W)
    · have h4 : ∀ D ∈ ((cs W).filter unst).filter (q ∈ ·),
          InC D ∧ q ∈ D ∧ β ≤ a * bd (D : Set Site) := by
        intro D hD
        obtain ⟨h5, h6⟩ := mem_filter.mp hD
        obtain ⟨h7, h8⟩ := mem_filter.mp h5
        have h9 := (mem_cs.mp h7).2
        exact ⟨h9, h6, h.unst_set h9 (ih D h9 (hcard D h7)) h8⟩
      have hvβ := h.hvβ
      rcases ha0.eq_or_lt with h5 | h5
      · have h6 : ((cs W).filter unst).filter (q ∈ ·) = ∅ := by
          refine eq_empty_of_forall_notMem fun D hD => ?_
          have := (h4 D hD).2.2
          rw [← h5, zero_mul] at this
          linarith
        rw [h6, sum_empty, ← h5]; simp
      · exact cover_sum h5 h.a_le.2 (by linarith) (by linarith : 8 ≤ β) _
          (fun k₀ hk => sum_exp_inC q _ k₀ (fun D hD => ⟨(h4 D hD).1, (h4 D hD).2.1, hk D hD⟩)
            (by linarith)) fun D hD => (h4 D hD).2.2
  refine (h1.trans (sum_le_sum h2)).trans ?_
  rw [← mul_sum]
  refine (mul_le_mul_of_nonneg_left h3 (Real.exp_pos _).le).trans (le_of_eq ?_)
  rw [← Real.exp_add, ha]; congr 1; ring

/-- **Proposition 14.7**, the bounds (14.16). -/
theorem Par.joint : (∀ Λ, InC Λ → BF v β l Λ) ∧ ∀ W, BZ v β l W := by
  have key : ∀ n : ℕ, (∀ Λ : Finset Site, InC Λ → Λ.card < n → BF v β l Λ) ∧
      ∀ W : Finset Site, W.card < n → BZ v β l W := by
    intro n
    induction n with
    | zero => exact ⟨fun _ _ h => absurd h (Nat.not_lt_zero _), fun _ h => absurd h (Nat.not_lt_zero _)⟩
    | succ n ih =>
      have h1 : ∀ Λ : Finset Site, InC Λ → Λ.card < n + 1 → BF v β l Λ := fun Λ hΛ hn =>
        h.step_F hΛ fun H hH => ih.2 H (by omega)
      exact ⟨h1, fun W hW => h.step_Z fun Λ hΛ hn => h1 Λ hΛ (by omega)⟩
  exact ⟨fun Λ hΛ => (key (Λ.card + 1)).1 Λ hΛ (Nat.lt_succ_self _),
    fun W => (key (W.card + 1)).2 W (Nat.lt_succ_self _)⟩

/-- If `p_* = q`, there are no unstable holes. -/
theorem Par.solid_stable (hq : pG v β l ≤ pS v β l) {H : Finset Site} (hH : InH H) :
    ZZ v β l H = Us β l (ZZ v β l) H := by
  refine le_antisymm (not_lt.mp fun hu => ?_) (Us_le h.Z0 H)
  have h1 := h.unst_hole hH.1 (h.joint.2 H) hu
  rw [qq, max_eq_right hq, sub_self, zero_mul] at h1
  linarith [h.hβ]

/-- If `p_g = q`, there are no unstable sets in the class `𝒞`. -/
theorem Par.gas_stable (hq : pS v β l ≤ pG v β l) {Λ : Finset Site} (hΛ : InC Λ) :
    KZ (β / 4) (FF v β l) Λ = FF v β l Λ := by
  refine KZ_eq h.F0 hΛ.1 (not_lt.mp fun hu => ?_)
  have h1 := h.unst_set hΛ (h.joint.1 Λ hΛ) hu
  rw [qq, max_eq_left hq, sub_self, zero_mul] at h1
  linarith [h.hβ]

end joint

end LJ.Low
