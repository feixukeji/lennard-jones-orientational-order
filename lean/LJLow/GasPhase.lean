import LJLow.Outer
import LJLow.SolidUpper

/-!
# The dilute phase (Section 14.6)

`K` is a translation invariant weight on the class `𝒞` with `0 ≤ K(Λ) ≤ e^{-t b(Λ)}`, and
`Yg K G` is the sum of `∏ K` over the sets of pairwise compatible `Λ ∈ 𝒞`, `Λ ⊆ G`.
`gas_lower`, `gas_upper`: `|log Yg K G - p_g |G|| ≤ ε b(G)`, with an elementary proof: Finner's
inequality for the lower bound and tilings for the upper bound.
-/

namespace LJ.Low

open Finset Filter
open SimpleGraph (Reachable Adj)

/-! ### Translations -/

lemma gas_image {P : Type*} [DecidableEq P] {R : P → P → Prop} {K : P → ℝ} (f : P → P)
    (hf : Function.Injective f) (hR : ∀ a b, R (f a) (f b) ↔ R a b) (hK : ∀ a, K (f a) = K a)
    (S : Finset P) : gas R K (S.image f) = gas R K S := by
  classical
  symm
  rw [gas, gas]
  refine sum_nbij (fun X => X.image f) ?_ ?_ ?_ ?_
  · intro X hX
    simp only [mem_filter, mem_powerset] at hX ⊢
    obtain ⟨h1, h2⟩ := hX
    refine ⟨image_subset_image h1, ?_⟩
    intro a ha b hb hab
    obtain ⟨a', ha', rfl⟩ := mem_image.mp (mem_coe.mp ha)
    obtain ⟨b', hb', rfl⟩ := mem_image.mp (mem_coe.mp hb)
    exact (hR _ _).mpr (h2 ha' hb' fun h => hab (h ▸ rfl))
  · exact (image_injective hf).injOn
  · intro X hX
    simp only [mem_coe, mem_filter, mem_powerset] at hX
    obtain ⟨h1, h2⟩ := hX
    obtain ⟨X', h3, rfl⟩ := subset_image_iff.mp h1
    refine ⟨X', ?_, rfl⟩
    simp only [mem_coe, mem_filter, mem_powerset]
    refine ⟨h3, ?_⟩
    intro a ha b hb hab
    exact (hR _ _).mp (h2 (mem_coe.mpr (mem_image_of_mem f ha)) (mem_coe.mpr (mem_image_of_mem f hb))
      fun h => hab (hf h))
  · intro X _
    rw [prod_image hf.injOn]
    exact prod_congr rfl fun a _ => (hK a).symm

lemma nbr_tr {x u v : Site} : Nbr (u + x) (v + x) ↔ Nbr u v := by
  unfold Nbr; simp

lemma far_tr {x : Site} {A B : Finset Site} : Far (tr x A) (tr x B) ↔ Far A B := by
  have key : ∀ (x : Site) (A B : Finset Site), Far A B → Far (tr x A) (tr x B) := by
    intro x A B h
    refine ⟨disjoint_left.mpr fun u hu hu' => disjoint_left.mp h.1 (mem_tr.mp hu) (mem_tr.mp hu'),
      fun u hu v hv huv => h.2 _ (mem_tr.mp hu) _ (mem_tr.mp hv) ?_⟩
    have := huv.shift (-x)
    simpa [sub_eq_add_neg] using this
  refine ⟨fun h => ?_, key x A B⟩
  have := key (-x) _ _ h
  rwa [tr_neg_tr, tr_neg_tr] at this

lemma intr_tr (x : Site) (W : Finset Site) : intr (tr x W) = tr x (intr W) := by
  ext u
  rw [mem_intr, mem_tr, mem_tr, mem_intr]
  refine and_congr_right fun _ => ⟨fun h v hv => ?_, fun h v hv => ?_⟩
  · have := h (v + x) (by have := hv.shift x; simpa using this)
    exact add_mem_tr.mp this
  · refine mem_tr.mpr (h _ ?_)
    have := hv.shift (-x)
    simpa [sub_eq_add_neg] using this

lemma comp_tr {x : Site} {A B : Finset Site} : Comp (tr x A) (tr x B) ↔ Comp A B := by
  rw [Comp, Comp, far_tr, intr_tr, intr_tr, tr_subset, tr_subset]

open Classical in
/-- The sets of the class `𝒞` in `G`. -/
noncomputable def cin (G : Finset Site) : Finset (Finset Site) := G.powerset.filter InC

lemma mem_cin {G Λ : Finset Site} : Λ ∈ cin G ↔ Λ ⊆ G ∧ InC Λ := by
  classical
  rw [cin, mem_filter, mem_powerset]

lemma cs_eq (W : Finset Site) : cs W = cin (intr W) := by
  ext Λ; rw [mem_cs, mem_cin]

lemma inC_tr {x : Site} {A : Finset Site} : InC (tr x A) ↔ InC A := by
  refine ⟨fun h => ?_, fun h => h.tr x⟩
  have := h.tr (-x)
  rwa [tr_neg_tr] at this

lemma cin_tr (x : Site) (G : Finset Site) : cin (tr x G) = (cin G).image (tr x) := by
  ext Λ
  rw [mem_image, mem_cin]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨tr (-x) Λ, mem_cin.mpr ⟨?_, h2.tr _⟩, tr_tr_neg x Λ⟩
    rwa [← tr_subset (x := x), tr_tr_neg]
  · rintro ⟨Λ', h, rfl⟩
    exact ⟨tr_subset.mpr (mem_cin.mp h).1, (mem_cin.mp h).2.tr x⟩

/-- The sum `Z'` for a region. -/
noncomputable def Yg (K : Finset Site → ℝ) (G : Finset Site) : ℝ := gas Comp K (cin G)

variable {K : Finset Site → ℝ} {t : ℝ}

lemma Yg_tr (hKt : ∀ x Λ, K (tr x Λ) = K Λ) (x : Site) (G : Finset Site) :
    Yg K (tr x G) = Yg K G := by
  rw [Yg, cin_tr, gas_image _ (tr_injective x) (fun _ _ => comp_tr) (hKt x)]; rfl

lemma cin_mono {G G' : Finset Site} (h : G ⊆ G') : cin G ⊆ cin G' := fun _ hΛ =>
  mem_cin.mpr ⟨(mem_cin.mp hΛ).1.trans h, (mem_cin.mp hΛ).2⟩

lemma Yg_mono (hK : ∀ Λ, 0 ≤ K Λ) {G G' : Finset Site} (h : G ⊆ G') : Yg K G ≤ Yg K G' :=
  gas_mono hK (cin_mono h)

lemma one_le_Yg (hK : ∀ Λ, 0 ≤ K Λ) (G : Finset Site) : 1 ≤ Yg K G := one_le_gas hK _

lemma Yg_pos (hK : ∀ Λ, 0 ≤ K Λ) (G : Finset Site) : 0 < Yg K G :=
  zero_lt_one.trans_le (one_le_Yg hK G)

/-! ### Sums over the sets which meet a given set -/

/-- The small parameter. -/
noncomputable def eg (t : ℝ) : ℝ := 2 * Real.exp (-(t - 2) * 4)

lemma eg_pos (t : ℝ) : 0 < eg t := by unfold eg; positivity

lemma sum_meet_le (hK' : ∀ Λ, K Λ ≤ Real.exp (-t * bd (Λ : Set Site))) (ht : 3 ≤ t)
    (F : Finset (Finset Site)) (R : Finset Site) (hF : ∀ Λ ∈ F, InC Λ ∧ ∃ y ∈ Λ, y ∈ R) :
    ∑ Λ ∈ F, K Λ ≤ eg t * R.card := by
  classical
  have h1 : F ⊆ R.biUnion fun y => F.filter fun Λ => y ∈ Λ := by
    intro Λ hΛ
    obtain ⟨y, hy, hyR⟩ := (hF Λ hΛ).2
    exact mem_biUnion.mpr ⟨y, hyR, mem_filter.mpr ⟨hΛ, hy⟩⟩
  calc _ ≤ ∑ Λ ∈ F, Real.exp (-t * bd (Λ : Set Site)) := sum_le_sum fun Λ _ => hK' Λ
    _ ≤ ∑ Λ ∈ R.biUnion fun y => F.filter fun Λ => y ∈ Λ, Real.exp (-t * bd (Λ : Set Site)) :=
        sum_le_sum_of_subset_of_nonneg h1 fun _ _ _ => (Real.exp_pos _).le
    _ ≤ ∑ y ∈ R, ∑ Λ ∈ F with y ∈ Λ, Real.exp (-t * bd (Λ : Set Site)) :=
        sum_biUnion_le_sum_sum _ _ _ fun _ => (Real.exp_pos _).le
    _ ≤ ∑ y ∈ R, eg t := by
        refine sum_le_sum fun y _ => ?_
        have h2 := sum_exp_inC y (F.filter fun Λ => y ∈ Λ) 4 (fun Λ hΛ => ?_) ht
        · simpa [eg] using h2
        · obtain ⟨h2, h3⟩ := mem_filter.mp hΛ
          exact ⟨(hF Λ h2).1, h3, four_le_bd Λ.finite_toSet (coe_nonempty.mpr (hF Λ h2).1.1)⟩
    _ = _ := by rw [sum_const, nsmul_eq_mul, mul_comm]

lemma Yg_le (hK : ∀ Λ, 0 ≤ K Λ) (hK' : ∀ Λ, K Λ ≤ Real.exp (-t * bd (Λ : Set Site))) (ht : 3 ≤ t)
    (G : Finset Site) : Real.log (Yg K G) ≤ eg t * G.card := by
  classical
  have h1 := gas_le_mul (R := Comp) (K := K) (fun _ _ h => h.symm) hK (empty_subset (cin G))
  rw [gas_empty, one_mul, sdiff_empty] at h1
  have h2 := sum_meet_le hK' ht (cin G) G fun Λ hΛ => by
    obtain ⟨h3, h4⟩ := mem_cin.mp hΛ
    obtain ⟨y, hy⟩ := h4.1
    exact ⟨h4, y, hy, h3 hy⟩
  rw [← Real.log_exp (eg t * G.card)]
  exact Real.log_le_log (Yg_pos hK G) (h1.trans (Real.exp_le_exp.mpr h2))

/-- A connected set which meets `G` and is not contained in `G` contains a site of `∂G`. -/
lemma meets_bdry {G Λ : Finset Site} (hΛ : PConn (Λ : Set Site)) {y : Site} (hy : y ∈ Λ)
    (hyG : y ∈ G) (hn : ¬ Λ ⊆ G) : ∃ z ∈ Λ, z ∈ G \ intr G := by
  by_contra hcon
  push Not at hcon
  refine hn fun z hz => ?_
  have h := hΛ y hy z hz
  rw [SimpleGraph.reachable_iff_reflTransGen] at h
  induction h with
  | refl => exact hyG
  | @tail u v _ huv ih =>
    have h1 := ih huv.1
    have h2 : u ∈ intr G := by
      by_contra h3
      exact hcon u huv.1 (mem_sdiff.mpr ⟨h1, h3⟩)
    exact (mem_intr.mp h2).2 v huv.2.2

lemma card_bdry_le (G : Finset Site) : (G \ intr G).card ≤ bd (G : Set Site) := by
  classical
  rw [bd_eq_card]
  refine (card_le_card (t := ((G ×ˢ dirs).filter fun e => e.1 + e.2 ∉ G).image fun e => e.1)
    fun x hx => ?_).trans card_image_le
  obtain ⟨h1, h2⟩ := mem_sdiff.mp hx
  have h3 : ∃ y, Nbr x y ∧ y ∉ G := by
    by_contra hn
    push Not at hn
    exact h2 (mem_intr.mpr ⟨h1, hn⟩)
  obtain ⟨y, hxy, hy⟩ := h3
  obtain ⟨d, hd, rfl⟩ := nbr_iff_dir.mp hxy
  exact mem_image.mpr ⟨(x, d), mem_filter.mpr ⟨mem_product.mpr ⟨h1, mem_dirs.mpr hd⟩, hy⟩, rfl⟩

/-- Sets which meet `G`, compared with sets in `G`. -/
lemma gas_meet_le (hK : ∀ Λ, 0 ≤ K Λ) (hK' : ∀ Λ, K Λ ≤ Real.exp (-t * bd (Λ : Set Site)))
    (ht : 3 ≤ t) (S : Finset (Finset Site)) (G : Finset Site)
    (hS : ∀ Λ ∈ S, InC Λ ∧ ∃ y ∈ Λ, y ∈ G) :
    gas Comp K S ≤ Yg K G * Real.exp (eg t * bd (G : Set Site)) := by
  classical
  have h1 := gas_le_mul (R := Comp) (K := K) (fun _ _ h => h.symm) hK
    (inter_subset_left (s₁ := S) (s₂ := cin G))
  refine h1.trans (mul_le_mul (gas_mono hK inter_subset_right) (Real.exp_le_exp.mpr ?_)
    (Real.exp_pos _).le (Yg_pos hK G).le)
  refine (sum_meet_le hK' ht _ (G \ intr G) fun Λ hΛ => ?_).trans ?_
  · obtain ⟨h2, h3⟩ := mem_sdiff.mp hΛ
    obtain ⟨h4, y, hy, hyG⟩ := hS Λ h2
    refine ⟨h4, meets_bdry h4.2.1 hy hyG fun h5 => h3 (mem_inter.mpr ⟨h2, mem_cin.mpr ⟨h5, h4⟩⟩)⟩
  · refine mul_le_mul_of_nonneg_left ?_ (eg_pos t).le
    exact_mod_cast card_bdry_le G

/-! ### The lower bound -/

open Classical in
/-- A site of a set. -/
noncomputable def can (Λ : Finset Site) : Site := if h : Λ.Nonempty then h.choose else 0

lemma can_mem {Λ : Finset Site} (h : Λ.Nonempty) : can Λ ∈ Λ := by
  rw [can, dite_eq_left h]; exact h.choose_spec

lemma gas_finner (hK : ∀ Λ, 0 ≤ K Λ) (hKt : ∀ x Λ, K (tr x Λ) = K Λ)
    (hK' : ∀ Λ, K Λ ≤ Real.exp (-t * bd (Λ : Set Site)))
    (ht : 3 ≤ t) {G : Finset Site} (hG : G.Nonempty) (M : ℕ) :
    G.card * Real.log (Yg K (box M)) ≤
      (wins G M).card * (Real.log (Yg K G) + eg t * bd (G : Set Site)) := by
  classical
  set k := G.card with hk
  have hk0 : 0 < k := card_pos.mpr hG
  have hkR : (0 : ℝ) < k := by exact_mod_cast hk0
  set S := cin (box M) with hS
  let I : Site → Finset (Finset Site) := fun x => S.filter fun Λ => can Λ ∈ tr x G
  let g : Site → Finset (Finset Site) → ℝ := fun _ Y =>
    if (Y : Set (Finset Site)).Pairwise Comp then ∏ Λ ∈ Y, K Λ else 0
  have hg : ∀ x Y, 0 ≤ g x Y := by
    intro x Y
    simp only [g]
    split_ifs
    · exact prod_nonneg fun Λ _ => hK Λ
    · exact le_rfl
  have hcov : ∀ Λ ∈ S, ((wins G M).filter fun x => Λ ∈ I x).card = k := by
    intro Λ hΛ
    obtain ⟨h1, h2⟩ := mem_cin.mp hΛ
    rw [hk, ← card_windows (E := G) (h1 (can_mem h2.1))]
    congr 1
    ext x
    simp only [mem_filter, I, hΛ, true_and]
  have hfin := finner (wins G M) hk0 I g hg S fun Λ hΛ => (hcov Λ hΛ).ge
  have hleft : Yg K (box M) ≤ ∑ Y ∈ S.powerset, ∏ x ∈ wins G M, g x (Y ∩ I x) ^ (1 / k : ℝ) := by
    rw [Yg, gas, sum_filter]
    refine sum_le_sum fun Y hY => ?_
    split_ifs with h
    · refine le_of_eq ?_
      have h1 : ∀ x ∈ wins G M, g x (Y ∩ I x) ^ (1 / k : ℝ) =
          ∏ Λ ∈ Y, if Λ ∈ I x then K Λ ^ (1 / k : ℝ) else 1 := by
        intro x _
        have h2 : ((Y ∩ I x : Finset (Finset Site)) : Set (Finset Site)).Pairwise Comp :=
          h.mono (by rw [coe_inter]; exact Set.inter_subset_left)
        simp only [g, h2, ite_true]
        rw [← Real.finsetProd_rpow _ _ fun Λ _ => hK Λ, ← filter_mem_eq_inter, prod_filter]
      rw [prod_congr rfl h1, Finset.prod_comm]
      refine prod_congr rfl fun Λ hΛ => ?_
      rw [prod_ite, prod_const_one, mul_one, prod_const, hcov Λ (mem_powerset.mp hY hΛ),
        ← Real.rpow_natCast, ← Real.rpow_mul (hK Λ), one_div_mul_cancel hkR.ne', Real.rpow_one]
    · exact prod_nonneg fun x _ => Real.rpow_nonneg (hg x _) _
  have hA : 0 ≤ Real.log (Yg K G) + eg t * bd (G : Set Site) :=
    add_nonneg (Real.log_nonneg (one_le_Yg hK G)) (mul_nonneg (eg_pos t).le (Nat.cast_nonneg _))
  have hright : ∀ x ∈ wins G M, (∑ Y ∈ (S ∩ I x).powerset, g x Y) ^ (1 / k : ℝ) ≤
      Real.exp ((Real.log (Yg K G) + eg t * bd (G : Set Site)) / k) := by
    intro x _
    have h1 : ∑ Y ∈ (S ∩ I x).powerset, g x Y = gas Comp K (S ∩ I x) := by
      rw [gas, sum_filter]
      exact sum_congr rfl fun Y _ => by simp only [g]; split_ifs <;> rfl
    have h2 := gas_meet_le hK hK' ht (S ∩ I x) (tr x G) fun Λ hΛ => by
      have h3 := mem_filter.mp (mem_inter.mp hΛ).2
      have h4 := (mem_cin.mp h3.1).2
      exact ⟨h4, can Λ, can_mem h4.1, h3.2⟩
    rw [Yg_tr hKt, bd_tr] at h2
    rw [h1]
    have h3 : 0 ≤ gas Comp K (S ∩ I x) := zero_le_one.trans (one_le_gas hK _)
    refine (Real.rpow_le_rpow h3 h2 (by positivity)).trans (le_of_eq ?_)
    rw [Real.rpow_def_of_pos (mul_pos (Yg_pos hK G) (Real.exp_pos _)),
      Real.log_mul (Yg_pos hK G).ne' (Real.exp_pos _).ne', Real.log_exp]
    ring_nf
  have h1 : Yg K (box M) ≤ Real.exp ((wins G M).card *
      ((Real.log (Yg K G) + eg t * bd (G : Set Site)) / k)) := by
    refine (hleft.trans hfin).trans ((prod_le_prod₀ (fun x _ => Real.rpow_nonneg
      (sum_nonneg fun Y _ => hg x Y) _) hright).trans (le_of_eq ?_))
    rw [prod_const, ← Real.exp_nat_mul]
  have h2 := Real.log_le_log (Yg_pos hK (box M)) h1
  rw [Real.log_exp] at h2
  have h3 := mul_le_mul_of_nonneg_left h2 hkR.le
  refine h3.trans (le_of_eq ?_)
  field_simp

lemma card_wins (G : Finset Site) (M : ℕ) :
    (winsIn G M).card + (winsBd G M).card = (wins G M).card := by
  classical
  exact card_filter_add_card_filter_not _

/-- `M⁻² log Z'(Q_M)`. -/
noncomputable def fY (K : Finset Site → ℝ) (M : ℕ) : ℝ := Real.log (Yg K (box M)) / (M : ℝ) ^ 2

/-- The pressure of the dilute phase. -/
noncomputable def pg (K : Finset Site → ℝ) : ℝ := limsup (fY K) atTop

section phase

variable (hK : ∀ Λ, 0 ≤ K Λ) (hKt : ∀ x Λ, K (tr x Λ) = K Λ)
  (hK' : ∀ Λ, K Λ ≤ Real.exp (-t * bd (Λ : Set Site))) (ht : 3 ≤ t)

include hK in
lemma fY_nonneg (M : ℕ) : 0 ≤ fY K M :=
  div_nonneg (Real.log_nonneg (one_le_Yg hK _)) (by positivity)

include hK hK' ht in
lemma fY_le (M : ℕ) : fY K M ≤ eg t := by
  have h := Yg_le hK hK' ht (box M)
  rw [card_box] at h
  rcases Nat.eq_zero_or_pos M with rfl | hM
  · rw [fY]; simp [(eg_pos t).le]
  · have h1 : (0 : ℝ) < (M : ℝ) ^ 2 := by positivity
    rw [fY, div_le_iff₀ h1]
    exact_mod_cast h

include hK in
lemma fY_cobdd : IsCoboundedUnder (· ≤ ·) atTop (fY K) :=
  IsBoundedUnder.isCoboundedUnder_le ⟨0, eventually_map.mpr (Eventually.of_forall (fY_nonneg hK))⟩

include hK hK' ht in
lemma fY_bdd : IsBoundedUnder (· ≤ ·) atTop (fY K) :=
  ⟨eg t, eventually_map.mpr (Eventually.of_forall (fY_le hK hK' ht))⟩

include hK hK' ht in
lemma pg_nonneg : 0 ≤ pg K :=
  le_limsup_of_frequently_le (Eventually.of_forall (fY_nonneg hK)).frequently (fY_bdd hK hK' ht)

include hK hK' ht in
lemma pg_le : pg K ≤ eg t :=
  limsup_le_of_le (fY_cobdd hK) (Eventually.of_forall (fY_le hK hK' ht))

include hK hKt hK' ht in
/-- **Lemma 14.5, the lower bound.** -/
theorem gas_lower (G : Finset Site) :
    pg K * G.card - eg t * bd (G : Set Site) ≤ Real.log (Yg K G) := by
  rcases G.eq_empty_or_nonempty with rfl | hG
  · rw [bd_empty]
    simpa using Real.log_nonneg (one_le_Yg hK ∅)
  obtain ⟨R, hR⟩ := exists_wins_bound hG
  set A := Real.log (Yg K G) + eg t * bd (G : Set Site) with hA
  have hA0 : 0 ≤ A :=
    add_nonneg (Real.log_nonneg (one_le_Yg hK G)) (mul_nonneg (eg_pos t).le (Nat.cast_nonneg _))
  clear_value A
  have hk0 : (0 : ℝ) < G.card := by exact_mod_cast card_pos.mpr hG
  have hRA : (0 : ℝ) ≤ 8 * R * A := mul_nonneg (by positivity) hA0
  have key : (G.card : ℝ) * pg K ≤ A := by
    refine limit_argument (c := 8 * R * A) hRA _ hk0 fun δ hδ => ?_
    have h1 : ∃ᶠ M : ℕ in atTop, pg K - δ < fY K M :=
      frequently_lt_of_lt_limsup (fY_cobdd hK) (by show pg K - δ < pg K; linarith)
    refine (h1.and_eventually (eventually_ge_atTop (max (2 * R) 1))).mono ?_
    rintro M ⟨h2, h3⟩
    have hM1 : (1 : ℝ) ≤ M := by exact_mod_cast (le_max_right _ _).trans h3
    have h4 := (hR M ((le_max_left _ _).trans h3)).1
    have h5 : (wins G M).card ≤ M ^ 2 + 8 * R * M := by
      have h6 := card_wins G M
      have h7 := card_winsIn_le hG M
      omega
    have h6 := gas_finner hK hKt hK' ht hG M
    rw [← hA] at h6
    have h7 : (pg K - δ) * (M : ℝ) ^ 2 ≤ Real.log (Yg K (box M)) :=
      ((lt_div_iff₀ (by positivity)).mp h2).le
    have h8 : ((wins G M).card : ℝ) * A ≤ ((M : ℝ) ^ 2 + 8 * R * M) * A :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast h5) hA0
    have hs1 : (1 : ℝ) ≤ √(M : ℝ) := by rw [Real.one_le_sqrt]; exact hM1
    have hMs : (M : ℝ) ≤ M * √(M : ℝ) := le_mul_of_one_le_right (by linarith) hs1
    have h9 := mul_le_mul_of_nonneg_left hMs hRA
    have h10 := mul_le_mul_of_nonneg_left h7 hk0.le
    linarith
  linarith

/-! ### The upper bound -/

include hK hKt in
lemma Yg_tiles {G Q X : Finset Site} (h1 : ∀ x ∈ X, ∀ u ∈ tr x G, u ∈ Q)
    (h2 : ∀ x ∈ X, ∀ x' ∈ X, x ≠ x' → ∀ u ∈ tr x G, ∀ v ∈ tr x' G, u ≠ v ∧ ¬ Star u v)
    {R : Finset Site} (hR : R ⊆ Q) (hfar : ∀ x ∈ X, Far (tr x G) R) :
    Yg K G ^ X.card * Yg K R ≤ Yg K Q := by
  classical
  have hdis : ∀ {A B : Finset Site}, Far A B → Disjoint (cin A) (cin B) := by
    intro A B h
    refine disjoint_left.mpr fun Λ hΛ hΛ' => ?_
    exact not_far_self (mem_cin.mp hΛ).2.1 (h.mono (mem_cin.mp hΛ).1 (mem_cin.mp hΛ').1)
  have hcomp : ∀ {A B : Finset Site}, Far A B → ∀ a ∈ cin A, ∀ b ∈ cin B, Comp a b :=
    fun h a ha b hb => Or.inl (h.mono (mem_cin.mp ha).1 (mem_cin.mp hb).1)
  have h3 : ∀ x ∈ X, ∀ x' ∈ X, x ≠ x' → Far (tr x G) (tr x' G) := fun x hx x' hx' hne =>
    ⟨disjoint_left.mpr fun u hu hu' => (h2 x hx x' hx' hne u hu u hu').1 rfl,
      fun u hu v hv huv => (h2 x hx x' hx' hne u hu v hv).2 huv.star⟩
  have h4 : gas Comp K (X.biUnion fun x => cin (tr x G)) = Yg K G ^ X.card := by
    rw [gas_biUnion (fun _ _ h => h.symm) X _ (fun x hx x' hx' hne => hdis (h3 x hx x' hx' hne))
      fun x hx x' hx' hne => hcomp (h3 x hx x' hx' hne)]
    exact (prod_congr rfl fun x _ => Yg_tr hKt x G).trans (prod_const _)
  rw [← h4, Yg, ← gas_union (fun _ _ h => h.symm)]
  · refine gas_mono hK (union_subset ?_ (cin_mono hR))
    intro Λ hΛ
    obtain ⟨x, hx, hΛx⟩ := mem_biUnion.mp hΛ
    exact cin_mono (h1 x hx) hΛx
  · rw [disjoint_biUnion_left]
    exact fun x hx => hdis (hfar x hx)
  · intro a ha b hb
    obtain ⟨x, hx, hax⟩ := mem_biUnion.mp ha
    exact hcomp (hfar x hx) a hax b hb

/-- Removing sites increases `b` by at most four times their number. -/
lemma bd_sdiff_le {R D : Finset Site} (h : D ⊆ R) :
    bd ((R \ D : Finset Site) : Set Site) ≤ bd (R : Set Site) + 4 * D.card := by
  have h1 := bd_union (disjoint_sdiff (s := D) (t := R))
  rw [union_sdiff_of_subset h] at h1
  have h2 : cr D (R \ D) ≤ bd (D : Set Site) := by
    rw [cr, bd_eq_card]
    refine card_le_card fun e he => ?_
    obtain ⟨h5, h6⟩ := mem_filter.mp he
    exact mem_filter.mpr ⟨h5, (mem_sdiff.mp h6).2⟩
  have h3 := bd_le_four D
  omega

include hK hKt hK' ht in
/-- **Lemma 14.5, the upper bound.** -/
theorem gas_upper (G : Finset Site) :
    Real.log (Yg K G) ≤ pg K * G.card + 6 * eg t * bd (G : Set Site) := by
  classical
  obtain ⟨m, hm, htile⟩ := exists_tiling G
  set b : ℝ := (bd (G : Set Site) : ℝ) with hb
  have hb0 : 0 ≤ b := Nat.cast_nonneg _
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  have hε := eg_pos t
  have hp0 := pg_nonneg hK hK' ht
  have hp1 := pg_le hK hK' ht
  have key : ∀ δ > 0, ∀ᶠ k : ℕ in atTop, Real.log (Yg K G) ≤
      pg K * G.card + 6 * eg t * b + δ * (m : ℝ) ^ 2 + eg t * (4 * m) / k := by
    intro δ hδ
    have h1 : Tendsto (fun k : ℕ => k * m) atTop atTop :=
      tendsto_atTop_mono (fun k => Nat.le_mul_of_pos_right k hm) tendsto_id
    have h0 : ∀ᶠ M : ℕ in atTop, fY K M < pg K + δ :=
      eventually_lt_of_limsup_lt (by show pg K < pg K + δ; linarith) (fY_bdd hK hK' ht)
    filter_upwards [h1.eventually h0, eventually_ge_atTop 1] with k hk hk1
    have hk0 : (0 : ℝ) < k := by exact_mod_cast hk1
    obtain ⟨X, hX, hX1, hX2⟩ := htile k
    obtain ⟨h3, h4⟩ := card_tiles (fun x hx u hu => (hX1 x hx u hu).1) hX2
    set T := X.biUnion fun x => tr x G with hT
    set R := box (k * m) \ T with hR
    set D := R.filter fun u => ∃ v ∈ T, Nbr v u with hD
    set R' := R \ D with hR'
    have hfar : ∀ x ∈ X, Far (tr x G) R' := by
      intro x hx
      have h5 : ∀ u ∈ tr x G, u ∈ T := fun u hu => mem_biUnion.mpr ⟨x, hx, hu⟩
      refine ⟨disjoint_left.mpr fun u hu hu' => ?_, fun u hu v hv huv => ?_⟩
      · exact (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hu').1).2 (h5 u hu)
      · exact (Finset.mem_sdiff.mp hv).2
          (mem_filter.mpr ⟨(Finset.mem_sdiff.mp hv).1, u, h5 u hu, huv⟩)
    have h5 := Yg_tiles hK hKt (fun x hx u hu => (hX1 x hx u hu).1) hX2
      (R := R') (sdiff_subset.trans sdiff_subset) hfar
    -- the number of removed sites
    have hDc : D.card ≤ k ^ 2 * bd (G : Set Site) := by
      have h6 : D ⊆ X.biUnion fun x => ((tr x G ×ˢ dirs).filter fun e => e.1 + e.2 ∉ tr x G).image
          fun e => e.1 + e.2 := by
        intro u hu
        obtain ⟨huR, v, hv, huv⟩ := mem_filter.mp hu
        obtain ⟨x, hx, hvx⟩ := mem_biUnion.mp hv
        obtain ⟨d, hd, rfl⟩ := nbr_iff_dir.mp huv
        refine mem_biUnion.mpr ⟨x, hx, mem_image.mpr ⟨(v, d), mem_filter.mpr
          ⟨mem_product.mpr ⟨hvx, mem_dirs.mpr hd⟩, fun hn => ?_⟩, rfl⟩⟩
        exact (mem_sdiff.mp huR).2 (mem_biUnion.mpr ⟨x, hx, hn⟩)
      refine (card_le_card h6).trans (card_biUnion_le.trans ?_)
      rw [← hX, ← smul_eq_mul, ← sum_const]
      refine sum_le_sum fun x _ => card_image_le.trans ?_
      rw [← bd_eq_card, bd_tr]
    have h6 := gas_lower hK hKt hK' ht R'
    have h7 : R'.card + D.card = R.card := card_sdiff_add_card_eq_card (filter_subset _ _)
    have h8 := bd_sdiff_le (R := R) (D := D) (filter_subset _ _)
    rw [← hR'] at h8
    have h9 := bd_box_le (k * m)
    rw [hX, card_box] at h3
    rw [hX] at h4
    have h10 : ((k : ℝ) * m) ^ 2 - (k : ℝ) ^ 2 * G.card - (k : ℝ) ^ 2 * b ≤ R'.card := by
      have h11 : (k * m) ^ 2 ≤ R'.card + k ^ 2 * G.card + k ^ 2 * bd (G : Set Site) := by omega
      have h12 : ((k : ℝ) * m) ^ 2 ≤ R'.card + (k : ℝ) ^ 2 * G.card + (k : ℝ) ^ 2 * b := by
        rw [hb]; exact_mod_cast h11
      linarith
    have h11 : (bd (R' : Set Site) : ℝ) ≤ 4 * (k * m) + 5 * ((k : ℝ) ^ 2 * b) := by
      have h12 : bd (R' : Set Site) ≤ 4 * (k * m) + 5 * (k ^ 2 * bd (G : Set Site)) := by omega
      rw [hb]; exact_mod_cast h12
    have h12 := Real.log_le_log (mul_pos (pow_pos (Yg_pos hK G) _) (Yg_pos hK R')) h5
    rw [Real.log_mul (pow_pos (Yg_pos hK G) _).ne' (Yg_pos hK R').ne', Real.log_pow, hX] at h12
    have hkm : (0 : ℝ) < ((k * m : ℕ) : ℝ) ^ 2 := by push_cast; positivity
    have h13 := ((div_lt_iff₀ hkm).mp hk).le
    push_cast at h12 h13
    have h14 := mul_le_mul_of_nonneg_left h10 hp0
    have h15 := mul_le_mul_of_nonneg_left h11 hε.le
    have h16 : pg K * ((k : ℝ) ^ 2 * b) ≤ eg t * ((k : ℝ) ^ 2 * b) :=
      mul_le_mul_of_nonneg_right hp1 (by positivity)
    have h17 : (k : ℝ) ^ 2 * Real.log (Yg K G) ≤ (k : ℝ) ^ 2 * (pg K * G.card + 6 * eg t * b +
        δ * (m : ℝ) ^ 2 + eg t * (4 * m) / k) := by
      have h18 : (k : ℝ) ^ 2 * (eg t * (4 * m) / k) = eg t * (4 * m) * k := by field_simp
      rw [mul_add, h18]
      linarith
    exact le_of_mul_le_mul_left h17 (by positivity)
  refine le_of_forall_pos_le_add fun η hη => ?_
  have hδ : 0 < η / (2 * (m : ℝ) ^ 2) := by positivity
  obtain ⟨N, hN⟩ := exists_nat_gt (eg t * (4 * m) / (η / 2))
  obtain ⟨k, h2, h3⟩ := ((key _ hδ).and (eventually_ge_atTop (max N 1))).exists
  have hk0 : (0 : ℝ) < k := by exact_mod_cast (le_max_right N 1).trans h3
  have h4 : (N : ℝ) ≤ k := by exact_mod_cast (le_max_left N 1).trans h3
  have h5 : eg t * (4 * m) / k ≤ η / 2 := by
    rw [div_le_iff₀ hk0]
    have := (div_lt_iff₀ (half_pos hη)).mp (hN.trans_le h4)
    linarith
  have h6 : η / (2 * (m : ℝ) ^ 2) * (m : ℝ) ^ 2 = η / 2 := by field_simp
  linarith

end phase

/-! ### The truncated activities -/

/-- The truncated activities (14.12), by recursion on the number of sites. -/
noncomputable def Kt (t : ℝ) (F : Finset Site → ℝ) : ℕ → Finset Site → ℝ
  | 0 => fun _ => 0
  | n + 1 => fun Λ => if Λ.card = n + 1 then
      min (F Λ / gas Comp (Kt t F n) (cs Λ)) (Real.exp (-t * bd (Λ : Set Site)))
      else Kt t F n Λ

/-- The activities `K'`. -/
noncomputable def Ks (t : ℝ) (F : Finset Site → ℝ) (Λ : Finset Site) : ℝ := Kt t F Λ.card Λ

variable {F : Finset Site → ℝ}

lemma Kt_succ_eq {n : ℕ} {Λ : Finset Site} (h : Λ.card = n + 1) : Kt t F (n + 1) Λ =
    min (F Λ / gas Comp (Kt t F n) (cs Λ)) (Real.exp (-t * bd (Λ : Set Site))) := by
  rw [Kt]; exact ite_eq_left h

lemma Kt_succ_ne {n : ℕ} {Λ : Finset Site} (h : Λ.card ≠ n + 1) : Kt t F (n + 1) Λ = Kt t F n Λ := by
  conv_lhs => rw [Kt]
  exact ite_eq_right h

lemma Kt_eq_Ks {n : ℕ} {Λ : Finset Site} (h : Λ.card ≤ n) : Kt t F n Λ = Ks t F Λ := by
  induction n, h using Nat.le_induction with
  | base => rfl
  | succ n hn ih => rw [Kt_succ_ne (by omega), ih]

lemma Kt_nonneg (hF : ∀ Λ, 0 ≤ F Λ) (n : ℕ) (Λ : Finset Site) : 0 ≤ Kt t F n Λ := by
  induction n generalizing Λ with
  | zero => exact le_rfl
  | succ n ih =>
    by_cases h : Λ.card = n + 1
    · rw [Kt_succ_eq h]
      exact le_min (div_nonneg (hF Λ) (zero_le_one.trans (one_le_gas ih _))) (Real.exp_pos _).le
    · rw [Kt_succ_ne h]; exact ih Λ

lemma Ks_nonneg (hF : ∀ Λ, 0 ≤ F Λ) (Λ : Finset Site) : 0 ≤ Ks t F Λ := Kt_nonneg hF _ _

lemma Ks_le (Λ : Finset Site) : Ks t F Λ ≤ Real.exp (-t * bd (Λ : Set Site)) := by
  rw [Ks]
  rcases Nat.eq_zero_or_eq_succ_pred Λ.card with h | h
  · rw [h]; exact (Real.exp_pos _).le
  · rw [h, Kt_succ_eq h]; exact min_le_right _ _

lemma Kt_tr (hF : ∀ x Λ, F (tr x Λ) = F Λ) (n : ℕ) (x : Site) (Λ : Finset Site) :
    Kt t F n (tr x Λ) = Kt t F n Λ := by
  induction n generalizing x Λ with
  | zero => rfl
  | succ n ih =>
    by_cases h : Λ.card = n + 1
    · have h1 : gas Comp (Kt t F n) (cs (tr x Λ)) = gas Comp (Kt t F n) (cs Λ) := by
        rw [cs_eq, cs_eq, intr_tr]
        exact Yg_tr ih x _
      rw [Kt_succ_eq h, Kt_succ_eq (by rw [card_tr]; exact h), hF, bd_tr, h1]
    · rw [Kt_succ_ne h, Kt_succ_ne (by rw [card_tr]; exact h), ih]

lemma Ks_tr (hF : ∀ x Λ, F (tr x Λ) = F Λ) (x : Site) (Λ : Finset Site) :
    Ks t F (tr x Λ) = Ks t F Λ := by
  rw [Ks, Ks, card_tr, Kt_tr hF]

lemma Ks_eq {Λ : Finset Site} (hΛ : Λ.Nonempty) : Ks t F Λ =
    min (F Λ / gas Comp (Ks t F) (cs Λ)) (Real.exp (-t * bd (Λ : Set Site))) := by
  obtain ⟨n, hn⟩ : ∃ n, Λ.card = n + 1 := ⟨Λ.card - 1, by have := card_pos.mpr hΛ; omega⟩
  have h1 : gas Comp (Kt t F n) (cs Λ) = gas Comp (Ks t F) (cs Λ) := by
    refine gas_congr fun Λ' hΛ' => Kt_eq_Ks ?_
    have := card_lt_of_subset_intr hΛ (mem_cs.mp hΛ').1
    omega
  rw [Ks, hn, Kt_succ_eq hn, h1]

/-- The product `K'(Λ) Z'(Λ)`. -/
noncomputable def KZ (t : ℝ) (F : Finset Site → ℝ) (Λ : Finset Site) : ℝ :=
  Ks t F Λ * gas Comp (Ks t F) (cs Λ)

lemma KZ_nonneg (hF : ∀ Λ, 0 ≤ F Λ) (Λ : Finset Site) : 0 ≤ KZ t F Λ :=
  mul_nonneg (Ks_nonneg hF Λ) (zero_le_one.trans (one_le_gas (Ks_nonneg hF) _))

lemma KZ_le (hF : ∀ Λ, 0 ≤ F Λ) {Λ : Finset Site} (hΛ : Λ.Nonempty) : KZ t F Λ ≤ F Λ := by
  have h1 : 0 < gas Comp (Ks t F) (cs Λ) := zero_lt_one.trans_le (one_le_gas (Ks_nonneg hF) _)
  rw [KZ, Ks_eq hΛ]
  calc _ ≤ F Λ / gas Comp (Ks t F) (cs Λ) * gas Comp (Ks t F) (cs Λ) :=
        mul_le_mul_of_nonneg_right (min_le_left _ _) h1.le
    _ = F Λ := div_mul_cancel₀ _ h1.ne'

/-- For stable `Λ` nothing is truncated. -/
lemma KZ_eq (hF : ∀ Λ, 0 ≤ F Λ) {Λ : Finset Site} (hΛ : Λ.Nonempty)
    (h : F Λ ≤ Real.exp (-t * bd (Λ : Set Site)) * gas Comp (Ks t F) (cs Λ)) : KZ t F Λ = F Λ := by
  have h1 : 0 < gas Comp (Ks t F) (cs Λ) := zero_lt_one.trans_le (one_le_gas (Ks_nonneg hF) _)
  rw [KZ, Ks_eq hΛ, min_eq_left ((div_le_iff₀ h1).mpr h), div_mul_cancel₀ _ h1.ne']

end LJ.Low
