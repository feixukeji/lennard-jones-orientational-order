import LJLow.Shift

/-!
# Weights of solid sets, and filling of holes

`wz β l C = exp (l |C| - β b(C) / 2) / τ(C)` is the weight `w(C) / v` of the paper, with `l = λ + 𝔥`,
and `SS β l U E` is `S_U(E) / v`.

* `SS_glue_far`, `SS_glue`, `SS_fill`: gluing (14.3);
* `hole_sum_le`: the weight of the solid sets with a given hole;
* `SS_extend`: allowing more holes.
-/

namespace LJ.Low

open Finset
open SimpleGraph (Reachable Adj)

variable {β l : ℝ} {U : Finset Site → ℝ}

/-- The weight of a cluster, without the factor `v`. -/
noncomputable def wz (β l : ℝ) (C : Finset Site) : ℝ :=
  Real.exp (l * C.card - β / 2 * bd (C : Set Site)) / tau (gr (C : Set Site))

/-- The solid partition function with hole weights `U`, without the factor `v`. -/
noncomputable def SS (β l : ℝ) (U : Finset Site → ℝ) (E : Finset Site) : ℝ :=
  ∑ C ∈ Sol E, wz β l C * ∏ H ∈ scs (E \ C), U H

lemma tau_gr_pos (C : Finset Site) : (0 : ℝ) < tau (gr (C : Set Site)) := by
  exact_mod_cast tau_pos (gr_edgeSet_finite C.finite_toSet)

lemma wz_pos (C : Finset Site) : 0 < wz β l C := div_pos (Real.exp_pos _) (tau_gr_pos C)

lemma SS_nonneg (hU : ∀ H, 0 ≤ U H) (E : Finset Site) : 0 ≤ SS β l U E :=
  sum_nonneg fun C _ => mul_nonneg (wz_pos C).le (prod_nonneg fun H _ => hU H)

lemma wz_le_SS (hU : ∀ H, 0 ≤ U H) (E : Finset Site) : wz β l E ≤ SS β l U E := by
  have h := single_le_sum (f := fun C => wz β l C * ∏ H ∈ scs (E \ C), U H)
    (fun C _ => mul_nonneg (wz_pos C).le (prod_nonneg fun H _ => hU H))
    (mem_Sol.mpr (isSol_self E))
  have h0 : scs (E \ E) = ∅ := by rw [sdiff_self]; exact image_empty _
  have h1 : wz β l E * ∏ H ∈ scs (E \ E), U H ≤ SS β l U E := h
  rwa [h0, prod_empty, mul_one] at h1

lemma SS_pos (hU : ∀ H, 0 ≤ U H) (E : Finset Site) : 0 < SS β l U E :=
  (wz_pos E).trans_le (wz_le_SS hU E)

lemma SS_mono {U' : Finset Site → ℝ} (hU : ∀ H, 0 ≤ U H) (h : ∀ H, U H ≤ U' H) (E : Finset Site) :
    SS β l U E ≤ SS β l U' E :=
  sum_le_sum fun C _ => mul_le_mul_of_nonneg_left
    (prod_le_prod₀ (fun H _ => hU H) fun H _ => h H) (wz_pos C).le

lemma wz_tr (x : Site) (C : Finset Site) : wz β l (tr x C) = wz β l C := by
  rw [wz, wz, card_tr, bd_tr, tau_tr]

lemma SS_tr (hU : ∀ x H, U (tr x H) = U H) (x : Site) (E : Finset Site) :
    SS β l U (tr x E) = SS β l U E := by
  symm
  refine sum_nbij' (tr x) (tr (-x)) ?_ ?_ ?_ ?_ ?_
  · intro C hC; exact mem_Sol.mpr ((mem_Sol.mp hC).tr x)
  · intro C hC
    have := (mem_Sol.mp hC).tr (-x)
    rw [tr_neg_tr] at this
    exact mem_Sol.mpr this
  · intro C _; exact tr_neg_tr x C
  · intro C _; exact tr_tr_neg x C
  · intro C _
    rw [wz_tr, ← tr_sdiff, scs_tr, prod_image (tr_injective x).injOn]
    simp_rw [hU]

/-- Sums and injections. -/
lemma sum_le_sum_inj {ι κ : Type*} [DecidableEq κ] {s : Finset ι} {t : Finset κ} {f : ι → ℝ} {g : κ → ℝ}
    (i : ι → κ) (hi : ∀ a ∈ s, i a ∈ t) (hinj : Set.InjOn i s) (h : ∀ a ∈ s, f a ≤ g (i a))
    (hg : ∀ b ∈ t, 0 ≤ g b) : ∑ a ∈ s, f a ≤ ∑ b ∈ t, g b := by
  calc ∑ a ∈ s, f a ≤ ∑ a ∈ s, g (i a) := sum_le_sum h
    _ = ∑ b ∈ s.image i, g b := (sum_image hinj).symm
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (image_subset_iff.mpr hi) fun b hb _ => hg b hb

/-! ### Gluing -/

lemma cr_sol {E₁ E₂ C₁ C₂ : Finset Site} (hd : Disjoint E₁ E₂) (h₁ : IsSol E₁ C₁)
    (h₂ : IsSol E₂ C₂) : cr C₁ C₂ = cr E₁ E₂ := by
  rw [cr, cr]
  congr 1
  ext ⟨x, d⟩
  simp only [mem_filter, mem_product, mem_dirs]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3⟩
    exact ⟨⟨h₁.sub h1, h2⟩, h₂.sub h3⟩
  · rintro ⟨⟨h1, h2⟩, h3⟩
    have hs := (h2.nbr x).star
    exact ⟨⟨h₁.rim (mem_rim.mpr ⟨h1, _, fun h => disjoint_left.mp hd h h3, hs⟩), h2⟩,
      h₂.rim (mem_rim.mpr ⟨h3, x, fun h => disjoint_left.mp hd h1 h, hs.symm⟩)⟩

/-- Gluing, for an abstract bound on the number of trees. -/
lemma SS_glue_aux (hU : ∀ H, 0 ≤ U H) {E₁ E₂ : Finset Site} (hd : Disjoint E₁ E₂)
    (ht : ∀ C₁ C₂, IsSol E₁ C₁ → IsSol E₂ C₂ → tau (gr ((C₁ ∪ C₂ : Finset Site) : Set Site)) ≤
      4 ^ cr E₁ E₂ * (tau (gr (C₁ : Set Site)) * tau (gr (C₂ : Set Site)))) :
    SS β l U E₁ * SS β l U E₂ * Real.exp ((β - Real.log 4) * cr E₁ E₂) ≤ SS β l U (E₁ ∪ E₂) := by
  classical
  rw [SS, SS, sum_mul_sum, ← sum_product', sum_mul]
  refine sum_le_sum_inj (fun p => p.1 ∪ p.2) ?_ ?_ ?_ ?_
  · rintro ⟨C₁, C₂⟩ hp
    obtain ⟨h1, h2⟩ := mem_product.mp hp
    exact mem_Sol.mpr ((mem_Sol.mp h1).glue hd (mem_Sol.mp h2)).1
  · rintro ⟨C₁, C₂⟩ hp ⟨C₁', C₂'⟩ hp' h
    have h1 : C₁ ∈ Sol E₁ := (mem_product.mp hp).1
    have h2 : C₂ ∈ Sol E₂ := (mem_product.mp hp).2
    have h1' : C₁' ∈ Sol E₁ := (mem_product.mp hp').1
    have h2' : C₂' ∈ Sol E₂ := (mem_product.mp hp').2
    have e1 : ∀ {C₁ C₂ : Finset Site}, C₁ ⊆ E₁ → C₂ ⊆ E₂ → (C₁ ∪ C₂) ∩ E₁ = C₁ ∧
        (C₁ ∪ C₂) ∩ E₂ = C₂ := by
      intro C₁ C₂ hC₁ hC₂
      constructor
      · rw [union_inter_distrib_right, inter_eq_left.mpr hC₁, disjoint_iff_inter_eq_empty.mp
          (disjoint_of_subset_left hC₂ hd.symm), union_empty]
      · rw [union_inter_distrib_right, inter_eq_left.mpr hC₂, disjoint_iff_inter_eq_empty.mp
          (disjoint_of_subset_left hC₁ hd), empty_union]
    have h3 := e1 (mem_Sol.mp h1).sub (mem_Sol.mp h2).sub
    have h4 := e1 (mem_Sol.mp h1').sub (mem_Sol.mp h2').sub
    have h5 : C₁ ∪ C₂ = C₁' ∪ C₂' := h
    refine Prod.ext ?_ ?_
    · show C₁ = C₁'
      rw [← h3.1, h5, h4.1]
    · show C₂ = C₂'
      rw [← h3.2, h5, h4.2]
  · rintro ⟨C₁, C₂⟩ hp
    obtain ⟨h1, h2⟩ := mem_product.mp hp
    rw [mem_Sol] at h1 h2
    obtain ⟨h3, h4, h5⟩ := h1.glue hd h2
    show (wz β l C₁ * ∏ H ∈ scs (E₁ \ C₁), U H) * (wz β l C₂ * ∏ H ∈ scs (E₂ \ C₂), U H) *
      Real.exp ((β - Real.log 4) * cr E₁ E₂) ≤ wz β l (C₁ ∪ C₂) *
        ∏ H ∈ scs ((E₁ ∪ E₂) \ (C₁ ∪ C₂)), U H
    rw [h4, prod_union h5]
    have h6 : wz β l C₁ * wz β l C₂ * Real.exp ((β - Real.log 4) * cr E₁ E₂) ≤
        wz β l (C₁ ∪ C₂) := by
      have hdC : Disjoint C₁ C₂ := disjoint_of_subset_left h1.sub (disjoint_of_subset_right h2.sub hd)
      have e1 := bd_union hdC
      rw [cr_sol hd h1 h2] at e1
      have e2 : (bd ((C₁ ∪ C₂ : Finset Site) : Set Site) : ℝ) =
          bd (C₁ : Set Site) + bd (C₂ : Set Site) - 2 * cr E₁ E₂ := by
        have : ((bd ((C₁ ∪ C₂ : Finset Site) : Set Site) + 2 * cr E₁ E₂ : ℕ) : ℝ) =
          (bd (C₁ : Set Site) + bd (C₂ : Set Site) : ℕ) := by rw [e1]
        rw [Nat.cast_add, Nat.cast_mul, Nat.cast_add, Nat.cast_ofNat] at this
        linarith
      have ht' : (tau (gr ((C₁ ∪ C₂ : Finset Site) : Set Site)) : ℝ) ≤
          Real.exp (Real.log 4 * cr E₁ E₂) *
            (tau (gr (C₁ : Set Site)) * tau (gr (C₂ : Set Site))) := by
        have h7 : Real.exp (Real.log 4 * cr E₁ E₂) = 4 ^ cr E₁ E₂ := by
          rw [mul_comm, Real.exp_nat_mul, Real.exp_log (by norm_num)]
        rw [h7]
        exact_mod_cast ht C₁ C₂ h1 h2
      rw [wz, wz, wz, le_div_iff₀ (tau_gr_pos _), card_union_of_disjoint hdC, e2]
      have p1 := tau_gr_pos C₁
      have p2 := tau_gr_pos C₂
      calc _ ≤ Real.exp (l * C₁.card - β / 2 * bd (C₁ : Set Site)) / tau (gr (C₁ : Set Site)) *
            (Real.exp (l * C₂.card - β / 2 * bd (C₂ : Set Site)) / tau (gr (C₂ : Set Site))) *
            Real.exp ((β - Real.log 4) * cr E₁ E₂) * (Real.exp (Real.log 4 * cr E₁ E₂) *
              (tau (gr (C₁ : Set Site)) * tau (gr (C₂ : Set Site)))) := by gcongr
        _ = Real.exp (l * C₁.card - β / 2 * bd (C₁ : Set Site)) *
            Real.exp (l * C₂.card - β / 2 * bd (C₂ : Set Site)) *
            Real.exp ((β - Real.log 4) * cr E₁ E₂) * Real.exp (Real.log 4 * cr E₁ E₂) := by
            field_simp
        _ = _ := by
            rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
            push_cast
            ring_nf
    calc _ = wz β l C₁ * wz β l C₂ * Real.exp ((β - Real.log 4) * cr E₁ E₂) *
          ((∏ H ∈ scs (E₁ \ C₁), U H) * ∏ H ∈ scs (E₂ \ C₂), U H) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right h6 (mul_nonneg (prod_nonneg fun H _ => hU H)
          (prod_nonneg fun H _ => hU H))
  · intro C _
    exact mul_nonneg (wz_pos C).le (prod_nonneg fun H _ => hU H)

/-- Two regions which are not adjacent. -/
lemma SS_glue_far (hU : ∀ H, 0 ≤ U H) {E₁ E₂ : Finset Site} (hd : Disjoint E₁ E₂)
    (hn : ∀ x ∈ E₁, ∀ y ∈ E₂, ¬ Nbr x y) :
    SS β l U E₁ * SS β l U E₂ ≤ SS β l U (E₁ ∪ E₂) := by
  have h0 : cr E₁ E₂ = 0 := cr_eq_zero hn
  have h := SS_glue_aux (β := β) (l := l) hU hd (fun C₁ C₂ h1 h2 => by
    rw [h0, pow_zero, one_mul]
    have e : gr ((C₁ ∪ C₂ : Finset Site) : Set Site) = gr (C₁ : Set Site) ⊔ gr (C₂ : Set Site) := by
      ext x y
      simp only [SimpleGraph.sup_adj]
      constructor
      · rintro ⟨hx, hy, hxy⟩
        rcases mem_union.mp (mem_coe.mp hx) with hx | hx <;>
          rcases mem_union.mp (mem_coe.mp hy) with hy | hy
        · exact Or.inl ⟨hx, hy, hxy⟩
        · exact absurd hxy (hn x (h1.sub hx) y (h2.sub hy))
        · exact absurd hxy.symm (hn y (h1.sub hy) x (h2.sub hx))
        · exact Or.inr ⟨hx, hy, hxy⟩
      · rintro (⟨hx, hy, hxy⟩ | ⟨hx, hy, hxy⟩)
        · exact ⟨mem_union_left _ hx, mem_union_left _ hy, hxy⟩
        · exact ⟨mem_union_right _ hx, mem_union_right _ hy, hxy⟩
    rw [e]
    exact tau_sup_le_mul (gr_edgeSet_finite C₁.finite_toSet) (gr_edgeSet_finite C₂.finite_toSet)
      fun u v w h h' => disjoint_left.mp hd (h1.sub h.1) (h2.sub h'.1))
  rw [h0] at h
  simpa using h

/-- Two regions separated by the boundary of `D`. -/
lemma SS_glue (hU : ∀ H, 0 ≤ U H) {D : Set Site} (hD : PConn D) (hD' : SConn Dᶜ)
    (hne : (bondsOf D).Nonempty) {E₁ E₂ : Finset Site} (h1 : (E₁ : Set Site) ⊆ D)
    (h2 : (E₂ : Set Site) ⊆ Dᶜ) (h3 : outer D ⊆ E₁) (h4 : outer Dᶜ ⊆ E₂) :
    SS β l U E₁ * SS β l U E₂ * Real.exp ((β - Real.log 4) * bd D) ≤ SS β l U (E₁ ∪ E₂) := by
  have hd : Disjoint E₁ E₂ := disjoint_left.mpr fun x hx hx' => h2 hx' (h1 hx)
  have hcr : cr E₁ E₂ = bd D := by
    rw [cr, bd, ← Set.ncard_coe_finset]
    congr 1
    ext ⟨x, d⟩
    simp only [bondsOf, coe_filter, mem_product, mem_dirs, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨⟨hx, hd⟩, hy⟩
      exact ⟨hd, h1 hx, h2 hy⟩
    · rintro ⟨hd, hx, hy⟩
      have hs := (hd.nbr x).star
      refine ⟨⟨h3 ⟨hx, _, hy, hs⟩, hd⟩, h4 ⟨hy, x, ?_, hs.symm⟩⟩
      exact fun hn => hn hx
  rw [← hcr]
  refine SS_glue_aux hU hd fun C₁ C₂ hC₁ hC₂ => ?_
  rw [hcr, coe_union]
  have ho1 : outer D ⊆ C₁ := fun x hx => hC₁.rim (mem_rim.mpr ⟨h3 hx, by
    obtain ⟨_, y, hy, hxy⟩ := hx
    exact ⟨y, fun h => hy (h1 h), hxy⟩⟩)
  have ho2 : outer Dᶜ ⊆ C₂ := fun x hx => hC₂.rim (mem_rim.mpr ⟨h4 hx, by
    obtain ⟨_, y, hy, hxy⟩ := hx
    exact ⟨y, fun h => hy (h2 h), hxy⟩⟩)
  refine (tau_glue hD hD' hne ((coe_subset.mpr hC₁.sub).trans h1) ((coe_subset.mpr hC₂.sub).trans h2)
    C₁.finite_toSet C₂.finite_toSet ho1 ho2).trans ?_
  exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by norm_num) (Nat.sub_le _ _))

lemma InH.bonds_nonempty {H : Finset Site} (hH : InH H) : (bondsOf (H : Set Site)ᶜ).Nonempty := by
  have h1 := four_le_bd H.finite_toSet (coe_nonempty.mpr hH.1)
  rw [← bd_compl] at h1
  exact Set.nonempty_of_ncard_ne_zero (by unfold bd at h1; omega)

lemma InC.bonds_nonempty {H : Finset Site} (hH : InC H) : (bondsOf (H : Set Site)).Nonempty := by
  have h1 := four_le_bd H.finite_toSet (coe_nonempty.mpr hH.1)
  exact Set.nonempty_of_ncard_ne_zero (by unfold bd at h1; omega)

/-- Filling a hole. -/
lemma SS_fill (hU : ∀ H, 0 ≤ U H) {E H : Finset Site} (hH : InH H) (hsub : H ⊆ E)
    (hr : Disjoint H (rim E)) :
    SS β l U (E \ H) * SS β l U H * Real.exp ((β - Real.log 4) * bd (H : Set Site)) ≤
      SS β l U E := by
  have h := SS_glue (β := β) (l := l) hU (D := (H : Set Site)ᶜ) (E₁ := E \ H) (E₂ := H) hH.2.2
    (by rw [compl_compl]; exact hH.2.1) hH.bonds_nonempty
    (fun x hx => (mem_sdiff.mp hx).2) (by rw [compl_compl])
    (by
      rintro x ⟨hx, y, hy, hxy⟩
      have hy' : y ∈ H := by simpa using hy
      exact mem_coe.mpr (mem_sdiff.mpr ⟨mem_of_not_rim (hsub hy')
        (fun h => disjoint_left.mp hr hy' h) hxy.symm, hx⟩))
    (by rw [compl_compl]; exact fun x hx => hx.1)
  rwa [bd_compl, sdiff_union_of_subset hsub] at h

/-! ### Solid sets with a given hole -/

open Classical in
/-- The weight of the solid sets with the hole `H`, without the factor `U H`. -/
noncomputable def holeSum (β l : ℝ) (U : Finset Site → ℝ) (E H : Finset Site) : ℝ :=
  ∑ C ∈ (Sol E).filter (fun C => H ∈ scs (E \ C)), wz β l C * ∏ K ∈ (scs (E \ C)).erase H, U K

lemma holeSum_nonneg (hU : ∀ H, 0 ≤ U H) (E H : Finset Site) : 0 ≤ holeSum β l U E H :=
  sum_nonneg fun C _ => mul_nonneg (wz_pos C).le (prod_nonneg fun H _ => hU H)

lemma holeSum_le (hU : ∀ H, 0 ≤ U H) (E H : Finset Site) :
    holeSum β l U E H ≤ SS β l U (E \ H) := by
  classical
  rw [holeSum, SS]
  refine sum_le_sum_inj id ?_ (fun _ _ _ _ h => h) ?_ ?_
  · intro C hC
    obtain ⟨h1, h2⟩ := mem_filter.mp hC
    have h3 := ((mem_Sol.mp h1).unfill (singleton_subset_iff.mpr h2)).1
    rw [singleton_biUnion] at h3
    exact mem_Sol.mpr h3
  · intro C hC
    obtain ⟨h1, h2⟩ := mem_filter.mp hC
    have h3 := ((mem_Sol.mp h1).unfill (singleton_subset_iff.mpr h2)).2
    rw [singleton_biUnion, sdiff_singleton_eq_erase] at h3
    show _ ≤ wz β l C * ∏ K ∈ scs ((E \ H) \ C), U K
    have h4 : (E \ id H) \ C = (E \ H) \ C := rfl
    rw [← h4, h3]
  · intro C _
    exact mul_nonneg (wz_pos C).le (prod_nonneg fun H _ => hU H)

/-- The estimate (14.6) for one hole. -/
theorem holeSum_mul_le (hU : ∀ H, 0 ≤ U H) {E : Finset Site} (hE : PConn (E : Set Site))
    (hne : E.Nonempty) (H : Finset Site) :
    holeSum β l U E H * (SS β l U H * Real.exp ((β - Real.log 4) * bd (H : Set Site))) ≤
      SS β l U E := by
  classical
  by_cases h : ((Sol E).filter fun C => H ∈ scs (E \ C)).Nonempty
  · obtain ⟨C, hC⟩ := h
    obtain ⟨h1, h2⟩ := mem_filter.mp hC
    rw [mem_Sol] at h1
    have hH := h1.inH hE (h1.nonempty hne) h2
    obtain ⟨h3, h4⟩ := h1.hole_disjoint_rim h2
    refine le_trans ?_ (SS_fill hU hH h3 h4)
    rw [← mul_assoc]
    have := SS_nonneg (β := β) (l := l) hU H
    gcongr
    exact holeSum_le hU E H
  · rw [not_nonempty_iff_eq_empty] at h
    rw [holeSum, h, sum_empty, zero_mul]
    exact SS_nonneg hU E

/-- Allowing one more hole. -/
lemma SS_update (hU : ∀ H, 0 ≤ U H) (E H : Finset Site) {a : ℝ} (ha : 0 ≤ a) :
    SS β l (Function.update U H a) E ≤ SS β l U E + a * holeSum β l U E H := by
  classical
  rw [SS, ← sum_filter_add_sum_filter_not (Sol E) (fun C => H ∈ scs (E \ C)), add_comm]
  refine add_le_add ?_ (le_of_eq ?_)
  · rw [SS]
    refine le_trans (le_of_eq (sum_congr rfl fun C hC => ?_))
      (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun C _ _ =>
        mul_nonneg (wz_pos C).le (prod_nonneg fun H _ => hU H))
    congr 1
    refine prod_congr rfl fun K hK => Function.update_of_ne ?_ _ _
    rintro rfl
    exact (mem_filter.mp hC).2 hK
  · rw [holeSum, mul_sum]
    refine sum_congr (by congr) fun C hC => ?_
    rw [← mul_prod_erase _ _ (mem_filter.mp hC).2, Function.update_self]
    have : ∏ K ∈ (scs (E \ C)).erase H, Function.update U H a K = ∏ K ∈ (scs (E \ C)).erase H, U K :=
      prod_congr rfl fun K hK => Function.update_of_ne (mem_erase.mp hK).1 _ _
    rw [this]
    ring

open Classical in
/-- Allowing the holes from the finite set `K`: the upper bound in `(L_l)`. -/
theorem SS_extend (hU : ∀ H, 0 ≤ U H) {V r : Finset Site → ℝ} (hV : ∀ H, 0 ≤ V H)
    (hr : ∀ H, 0 ≤ r H) {E : Finset Site} (hE : PConn (E : Set Site)) (hne : E.Nonempty)
    (K : Finset (Finset Site)) (hUV : ∀ H ∈ K, U H ≤ V H)
    (hK : ∀ H ∈ K, V H ≤ r H * (SS β l U H * Real.exp ((β - Real.log 4) * bd (H : Set Site)))) :
    SS β l (fun H => if H ∈ K then V H else U H) E ≤ SS β l U E * Real.exp (∑ H ∈ K, r H) := by
  induction K using Finset.induction_on with
  | empty => simp
  | @insert H K hH ih =>
    have ih' := ih (fun L hL => hUV L (mem_insert_of_mem hL)) fun L hL => hK L (mem_insert_of_mem hL)
    set W : Finset Site → ℝ := fun H => if H ∈ K then V H else U H with hW
    have hW0 : ∀ L, 0 ≤ W L := by
      intro L; simp only [hW]; split_ifs; exacts [hV L, hU L]
    have hUW : ∀ L, U L ≤ W L := by
      intro L; simp only [hW]; split_ifs with h
      exacts [hUV L (mem_insert_of_mem h), le_rfl]
    have e : (fun L => if L ∈ insert H K then V L else U L) = Function.update W H (V H) := by
      funext L
      by_cases h : L = H
      · subst h; simp
      · rw [Function.update_of_ne h]; simp [hW, mem_insert, h]
    rw [e, sum_insert hH, Real.exp_add]
    have h1 := SS_update (β := β) (l := l) hW0 E H (hV H)
    have h2 := holeSum_mul_le (β := β) (l := l) hW0 hE hne H
    have h3 : V H * holeSum β l W E H ≤ r H * SS β l W E := by
      have h4 := hK H (mem_insert_self _ _)
      have h5 := SS_mono (β := β) (l := l) hU hUW H
      have h6 := holeSum_nonneg (β := β) (l := l) hW0 E H
      calc V H * holeSum β l W E H ≤ r H * (SS β l U H *
            Real.exp ((β - Real.log 4) * bd (H : Set Site))) * holeSum β l W E H := by gcongr
        _ ≤ r H * (SS β l W H * Real.exp ((β - Real.log 4) * bd (H : Set Site))) *
            holeSum β l W E H := by
            have := hr H
            gcongr
        _ = r H * (holeSum β l W E H * (SS β l W H *
            Real.exp ((β - Real.log 4) * bd (H : Set Site)))) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left h2 (hr H)
    have h7 := SS_nonneg (β := β) (l := l) hW0 E
    calc _ ≤ SS β l W E + r H * SS β l W E := h1.trans (by linarith)
      _ = (r H + 1) * SS β l W E := by ring
      _ ≤ Real.exp (r H) * (SS β l U E * Real.exp (∑ H ∈ K, r H)) :=
          mul_le_mul (Real.add_one_le_exp _) ih' h7 (Real.exp_pos _).le
      _ = _ := by ring

end LJ.Low
