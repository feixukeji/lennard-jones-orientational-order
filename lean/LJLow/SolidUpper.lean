import LJLow.Trunc

/-!
# Tilings and the upper bound for solid partition functions (Proposition 14.4)
-/

namespace LJ.Low

open Finset Filter
open SimpleGraph (Reachable Adj)

/-! ### Tilings -/

/-- The square `Q_{km}` contains `k²` well separated translates of `G`. -/
lemma exists_tiling (G : Finset Site) : ∃ m : ℕ, 1 ≤ m ∧ ∀ k : ℕ, ∃ X : Finset Site,
    X.card = k ^ 2 ∧
    (∀ x ∈ X, ∀ u ∈ tr x G, u ∈ box (k * m) ∧ ∀ v, Star u v → v ∈ box (k * m)) ∧
    ∀ x ∈ X, ∀ x' ∈ X, x ≠ x' → ∀ u ∈ tr x G, ∀ v ∈ tr x' G, u ≠ v ∧ ¬ Star u v := by
  classical
  obtain ⟨R', hR', hGR⟩ := exists_box G.finite_toSet
  obtain ⟨R, rfl⟩ := Int.eq_ofNat_of_zero_le hR'
  have hG : ∀ e ∈ G, (-(R : ℤ) ≤ e.1 ∧ e.1 ≤ R) ∧ -(R : ℤ) ≤ e.2 ∧ e.2 ≤ R := fun e he =>
    ⟨abs_le.mp (hGR e he).1, abs_le.mp (hGR e he).2⟩
  refine ⟨2 * R + 4, by omega, fun k => ?_⟩
  set m := 2 * R + 4 with hm
  let g : ℕ × ℕ → Site := fun p => (((p.1 * m + R + 2 : ℕ) : ℤ), ((p.2 * m + R + 2 : ℕ) : ℤ))
  have hinj : Function.Injective g := by
    rintro ⟨a, b⟩ ⟨c, d⟩ h
    simp only [g, Prod.mk.injEq, Nat.cast_inj] at h
    have hm0 : 0 < m := by omega
    have h1 : a * m = c * m := by omega
    have h2 : b * m = d * m := by omega
    exact Prod.ext (Nat.eq_of_mul_eq_mul_right hm0 h1) (Nat.eq_of_mul_eq_mul_right hm0 h2)
  have hle : ∀ i j : ℕ, i < j → i * m + m ≤ j * m := fun i j h => by
    have := Nat.mul_le_mul_right m (Nat.succ_le_of_lt h)
    rwa [Nat.succ_mul] at this
  have hmem : ∀ (p : ℕ × ℕ) u, u ∈ tr (g p) G → (((p.1 * m : ℕ) : ℤ) + 2 ≤ u.1 ∧
      u.1 ≤ ((p.1 * m : ℕ) : ℤ) + m - 2) ∧ ((p.2 * m : ℕ) : ℤ) + 2 ≤ u.2 ∧
      u.2 ≤ ((p.2 * m : ℕ) : ℤ) + m - 2 := by
    intro p u hu
    have h1 := hG _ (mem_tr.mp hu)
    simp only [g, Prod.fst_sub, Prod.snd_sub] at h1
    push_cast at h1 ⊢
    omega
  have hstar : ∀ {u v : Site}, Star u v → (-1 ≤ u.1 - v.1 ∧ u.1 - v.1 ≤ 1) ∧
      -1 ≤ u.2 - v.2 ∧ u.2 - v.2 ≤ 1 := by
    intro u v h
    unfold Star at h
    exact ⟨abs_le.mp ((le_max_left _ _).trans h.le), abs_le.mp ((le_max_right _ _).trans h.le)⟩
  refine ⟨(range k ×ˢ range k).image g, ?_, ?_, ?_⟩
  · rw [card_image_of_injective _ hinj, card_product, card_range, sq]
  · intro x hx u hu
    obtain ⟨p, hp, rfl⟩ := mem_image.mp hx
    obtain ⟨h1, h2⟩ := mem_product.mp hp
    have h3 := hle _ _ (mem_range.mp h1)
    have h4 := hle _ _ (mem_range.mp h2)
    have h5 := hmem p u hu
    have h3' : ((p.1 * m : ℕ) : ℤ) + m ≤ ((k * m : ℕ) : ℤ) := by exact_mod_cast h3
    have h4' : ((p.2 * m : ℕ) : ℤ) + m ≤ ((k * m : ℕ) : ℤ) := by exact_mod_cast h4
    have h6 : (0 : ℤ) ≤ ((p.1 * m : ℕ) : ℤ) := Int.natCast_nonneg _
    have h7 : (0 : ℤ) ≤ ((p.2 * m : ℕ) : ℤ) := Int.natCast_nonneg _
    refine ⟨mem_box.mpr (by omega), fun v hv => mem_box.mpr ?_⟩
    have := hstar hv
    omega
  · intro x hx x' hx' hne u hu v hv
    obtain ⟨p, _, rfl⟩ := mem_image.mp hx
    obtain ⟨p', _, rfl⟩ := mem_image.mp hx'
    have h1 := hmem p u hu
    have h2 := hmem p' v hv
    have hpp : p.1 ≠ p'.1 ∨ p.2 ≠ p'.2 := by
      by_contra hn
      push Not at hn
      exact hne (congrArg g (Prod.ext hn.1 hn.2))
    have hsep : ∀ i j : ℕ, i ≠ j → ((i * m : ℕ) : ℤ) + m ≤ ((j * m : ℕ) : ℤ) ∨
        ((j * m : ℕ) : ℤ) + m ≤ ((i * m : ℕ) : ℤ) := by
      intro i j hij
      rcases Nat.lt_or_gt_of_ne hij with h | h
      · left; exact_mod_cast hle _ _ h
      · right; exact_mod_cast hle _ _ h
    constructor
    · rintro rfl
      rcases hpp with h | h <;> rcases hsep _ _ h with h3 | h3 <;> omega
    · intro hs
      have := hstar hs
      rcases hpp with h | h <;> rcases hsep _ _ h with h3 | h3 <;> omega

/-! ### The upper bound -/

variable {β l p : ℝ} {U : Finset Site → ℝ}

lemma SS_tiles (hU : ∀ H, 0 ≤ U H) (hUt : ∀ x H, U (tr x H) = U H) {Λ : Finset Site} (hΛ : InC Λ)
    {Q X : Finset Site} (h1 : ∀ x ∈ X, ∀ u ∈ tr x Λ, u ∈ Q ∧ ∀ v, Star u v → v ∈ Q)
    (h2 : ∀ x ∈ X, ∀ x' ∈ X, x ≠ x' → ∀ u ∈ tr x Λ, ∀ v ∈ tr x' Λ, u ≠ v ∧ ¬ Star u v) :
    SS β l U (Q \ X.biUnion fun x => tr x Λ) *
      (SS β l U Λ * Real.exp ((β - Real.log 4) * bd (Λ : Set Site))) ^ X.card ≤ SS β l U Q := by
  classical
  set R := Q \ X.biUnion fun x => tr x Λ with hR
  suffices key : ∀ X' ⊆ X, SS β l U R *
      (SS β l U Λ * Real.exp ((β - Real.log 4) * bd (Λ : Set Site))) ^ X'.card ≤
        SS β l U (R ∪ X'.biUnion fun x => tr x Λ) by
    have h3 := key X (Subset.refl _)
    rwa [hR, sdiff_union_of_subset] at h3
    intro u hu
    obtain ⟨x, hx, hux⟩ := mem_biUnion.mp hu
    exact (h1 x hx u hux).1
  intro X' hX'
  induction X' using Finset.induction_on with
  | empty => simp
  | @insert x X' hx ih =>
    have ih' := ih fun y hy => hX' (mem_insert_of_mem hy)
    have hxX := hX' (mem_insert_self x X')
    have hΛx := hΛ.tr x
    set E₂ := R ∪ X'.biUnion fun x => tr x Λ with hE₂
    have hdis : ∀ u ∈ E₂, u ∉ tr x Λ := by
      intro u hu hux
      rcases mem_union.mp hu with hu | hu
      · exact (mem_sdiff.mp hu).2 (mem_biUnion.mpr ⟨x, hxX, hux⟩)
      · obtain ⟨y, hy, huy⟩ := mem_biUnion.mp hu
        have hne : x ≠ y := fun h => hx (h ▸ hy)
        exact (h2 x hxX y (hX' (mem_insert_of_mem hy)) hne u hux u huy).1 rfl
    have hglue := SS_glue (β := β) (l := l) hU (D := (tr x Λ : Set Site)) (E₁ := tr x Λ) (E₂ := E₂)
      hΛx.2.1 hΛx.2.2 hΛx.bonds_nonempty (Set.Subset.refl _) (fun u hu => hdis u hu)
      (fun u hu => hu.1) (by
        rintro u ⟨hu, v, hv, huv⟩
        have hv' : v ∈ tr x Λ := by simpa using hv
        refine mem_coe.mpr (mem_union_left _ (mem_sdiff.mpr ⟨(h1 x hxX v hv').2 u huv.symm, ?_⟩))
        intro hn
        obtain ⟨y, hy, huy⟩ := mem_biUnion.mp hn
        by_cases hxy : x = y
        · exact hu (hxy ▸ huy)
        · exact (h2 x hxX y hy hxy v hv' u huy).2 huv.symm)
    have e : tr x Λ ∪ E₂ = R ∪ (insert x X').biUnion fun x => tr x Λ := by
      rw [biUnion_insert, hE₂, ← union_assoc, ← union_assoc, union_comm (tr x Λ) R]
    rw [e, SS_tr hUt, bd_tr] at hglue
    rw [card_insert_of_notMem hx, pow_succ]
    have h3 : 0 ≤ SS β l U Λ * Real.exp ((β - Real.log 4) * bd (Λ : Set Site)) :=
      mul_nonneg (SS_nonneg hU _) (Real.exp_pos _).le
    calc _ = SS β l U R * (SS β l U Λ * Real.exp ((β - Real.log 4) * bd (Λ : Set Site))) ^ X'.card *
          (SS β l U Λ * Real.exp ((β - Real.log 4) * bd (Λ : Set Site))) := by ring
      _ ≤ SS β l U E₂ * (SS β l U Λ * Real.exp ((β - Real.log 4) * bd (Λ : Set Site))) :=
          mul_le_mul_of_nonneg_right ih' h3
      _ = SS β l U Λ * SS β l U E₂ * Real.exp ((β - Real.log 4) * bd (Λ : Set Site)) := by ring
      _ ≤ _ := hglue

lemma card_tiles {Λ : Finset Site} {Q X : Finset Site} (h1 : ∀ x ∈ X, ∀ u ∈ tr x Λ, u ∈ Q)
    (h2 : ∀ x ∈ X, ∀ x' ∈ X, x ≠ x' → ∀ u ∈ tr x Λ, ∀ v ∈ tr x' Λ, u ≠ v ∧ ¬ Star u v) :
    ((Q \ X.biUnion fun x => tr x Λ).card + X.card * Λ.card = Q.card) ∧
      bd ((Q \ X.biUnion fun x => tr x Λ : Finset Site) : Set Site) ≤
        bd (Q : Set Site) + X.card * bd (Λ : Set Site) := by
  classical
  set T := X.biUnion fun x => tr x Λ with hT
  have hTQ : T ⊆ Q := by
    intro u hu
    obtain ⟨x, hx, hux⟩ := mem_biUnion.mp hu
    exact h1 x hx u hux
  have hcard : T.card = X.card * Λ.card := by
    rw [hT, card_biUnion, sum_congr rfl fun x _ => card_tr x Λ, sum_const, smul_eq_mul]
    intro x hx x' hx' hne
    exact disjoint_left.mpr fun u hu hu' => (h2 x hx x' hx' hne u hu u hu').1 rfl
  have hbd : bd (T : Set Site) = X.card * bd (Λ : Set Site) := by
    rcases Λ.eq_empty_or_nonempty with rfl | hne
    · have : T = ∅ := by
        rw [hT]; ext u; simp [tr]
      rw [this, bd_empty, mul_zero]
    · have hinj : Set.InjOn (fun x => tr x Λ) X := by
        intro x hx x' hx' h
        by_contra hne'
        obtain ⟨u, hu⟩ := hne
        have h3 : u + x ∈ tr x Λ := add_mem_tr.mpr hu
        have h4 : u + x ∈ tr x' Λ := by have h5 : tr x Λ = tr x' Λ := h; rwa [← h5]
        exact (h2 x hx x' hx' hne' _ h3 _ h4).1 rfl
      have h3 : T = (X.image fun x => tr x Λ).biUnion id := by
        rw [image_biUnion]; rfl
      rw [h3, bd_family, sum_image hinj, sum_congr rfl fun x _ => bd_tr x Λ, sum_const, smul_eq_mul]
      intro H hH H' hH' hne'
      obtain ⟨x, hx, rfl⟩ := mem_image.mp hH
      obtain ⟨x', hx', rfl⟩ := mem_image.mp hH'
      have hxx : x ≠ x' := fun h => hne' (h ▸ rfl)
      exact ⟨disjoint_left.mpr fun u hu hu' => (h2 x hx x' hx' hxx u hu u hu').1 rfl,
        fun u hu v hv => (h2 x hx x' hx' hxx u hu v hv).2⟩
  constructor
  · rw [← hcard]; exact card_sdiff_add_card_eq_card hTQ
  · have h3 := bd_union (disjoint_sdiff (s := T) (t := Q))
    rw [union_sdiff_of_subset hTQ] at h3
    have h4 : cr T (Q \ T) ≤ bd (T : Set Site) := by
      rw [cr, bd_eq_card]
      refine card_le_card fun e he => ?_
      obtain ⟨h5, h6⟩ := mem_filter.mp he
      exact mem_filter.mpr ⟨h5, (mem_sdiff.mp h6).2⟩
    rw [← hbd]
    omega

/-- **Proposition 14.4, the upper bound** for `Λ ∈ 𝒞`. -/
theorem solid_upper (hβ : 0 ≤ β) (hU : ∀ H, 0 ≤ U H) (hUt : ∀ x H, U (tr x H) = U H)
    (hlow : ∀ E : Finset Site,
      p * E.card - (β / 2 + 5) * bd (E : Set Site) ≤ Real.log (SS β l U E))
    (hup : ∀ δ > 0, ∀ᶠ M : ℕ in atTop, fU β l U M ≤ p + δ) {Λ : Finset Site} (hΛ : InC Λ) :
    Real.log (SS β l U Λ) ≤ p * Λ.card - (β / 2 - 7) * bd (Λ : Set Site) := by
  obtain ⟨m, hm, htile⟩ := exists_tiling Λ
  set b : ℝ := (bd (Λ : Set Site) : ℝ) with hb
  have hb0 : 0 ≤ b := Nat.cast_nonneg _
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  have key : ∀ δ > 0, ∀ᶠ k : ℕ in atTop, Real.log (SS β l U Λ) ≤
      p * Λ.card - (β / 2 - 5 - Real.log 4) * b + δ * (m : ℝ) ^ 2 + (β / 2 + 5) * (4 * m) / k := by
    intro δ hδ
    have h1 : Tendsto (fun k : ℕ => k * m) atTop atTop :=
      tendsto_atTop_mono (fun k => Nat.le_mul_of_pos_right k hm) tendsto_id
    filter_upwards [h1.eventually (hup δ hδ), eventually_ge_atTop 1] with k hk hk1
    have hk0 : (0 : ℝ) < k := by exact_mod_cast hk1
    obtain ⟨X, hX, hX1, hX2⟩ := htile k
    have h2 := SS_tiles (β := β) (l := l) hU hUt hΛ hX1 hX2
    obtain ⟨h3, h4⟩ := card_tiles (fun x hx u hu => (hX1 x hx u hu).1) hX2
    set R := box (k * m) \ X.biUnion fun x => tr x Λ with hR
    have hS := SS_pos (β := β) (l := l) hU Λ
    have h5 := Real.log_le_log (mul_pos (SS_pos hU R) (pow_pos (mul_pos hS (Real.exp_pos _)) _)) h2
    rw [Real.log_mul (SS_pos hU R).ne' (pow_pos (mul_pos hS (Real.exp_pos _)) _).ne', Real.log_pow,
      Real.log_mul hS.ne' (Real.exp_pos _).ne', Real.log_exp, hX] at h5
    have h6 := hlow R
    have hkm : (0 : ℝ) < ((k * m : ℕ) : ℝ) ^ 2 := by push_cast; positivity
    have h7 := (div_le_iff₀ hkm).mp hk
    rw [hX, card_box] at h3
    rw [hX] at h4
    have h8 : (R.card : ℝ) = ((k : ℝ) * m) ^ 2 - (k : ℝ) ^ 2 * Λ.card := by
      have : (R.card : ℝ) + (k : ℝ) ^ 2 * Λ.card = ((k : ℝ) * m) ^ 2 := by exact_mod_cast h3
      linarith
    have h9 : (bd (R : Set Site) : ℝ) ≤ 4 * (k * m) + (k : ℝ) ^ 2 * b := by
      have h10 := bd_box_le (k * m)
      have h11 : bd (R : Set Site) ≤ 4 * (k * m) + k ^ 2 * bd (Λ : Set Site) := by omega
      rw [hb]; exact_mod_cast h11
    have h10 : (β / 2 + 5) * bd (R : Set Site) ≤ (β / 2 + 5) * (4 * (k * m) + (k : ℝ) ^ 2 * b) :=
      mul_le_mul_of_nonneg_left h9 (by linarith)
    rw [h8] at h6
    push_cast at h5 h7
    have h11 : (k : ℝ) ^ 2 * Real.log (SS β l U Λ) ≤ (k : ℝ) ^ 2 * (p * Λ.card -
        (β / 2 - 5 - Real.log 4) * b + δ * (m : ℝ) ^ 2 + (β / 2 + 5) * (4 * m) / k) := by
      have h12 : (k : ℝ) ^ 2 * ((β / 2 + 5) * (4 * m) / k) = (β / 2 + 5) * (4 * m) * k := by
        field_simp
      rw [mul_add, h12]
      linarith
    exact le_of_mul_le_mul_left h11 (by positivity)
  have h1 : Real.log (SS β l U Λ) ≤ p * Λ.card - (β / 2 - 5 - Real.log 4) * b := by
    refine le_of_forall_pos_le_add fun η hη => ?_
    have hδ : 0 < η / (2 * (m : ℝ) ^ 2) := by positivity
    obtain ⟨N, hN⟩ := exists_nat_gt ((β / 2 + 5) * (4 * m) / (η / 2))
    obtain ⟨k, h2, h3⟩ := ((key _ hδ).and (eventually_ge_atTop (max N 1))).exists
    have hk0 : (0 : ℝ) < k := by exact_mod_cast (le_max_right N 1).trans h3
    have h4 : (N : ℝ) ≤ k := by exact_mod_cast (le_max_left N 1).trans h3
    have h5 : (β / 2 + 5) * (4 * m) / k ≤ η / 2 := by
      rw [div_le_iff₀ hk0]
      have := (div_lt_iff₀ (half_pos hη)).mp (hN.trans_le h4)
      linarith
    have h6 : η / (2 * (m : ℝ) ^ 2) * (m : ℝ) ^ 2 = η / 2 := by field_simp
    linarith
  have h2 := log_four_le
  have h3 := mul_le_mul_of_nonneg_right h2 hb0
  linarith

/-- Filling several holes. -/
lemma SS_fill_many (hU : ∀ H, 0 ≤ U H) {E : Finset Site} (Y : Finset (Finset Site))
    (h1 : ∀ H ∈ Y, InH H) (h2 : ∀ H ∈ Y, H ⊆ E) (h3 : ∀ H ∈ Y, Disjoint H (rim E))
    (h4 : ∀ H ∈ Y, ∀ H' ∈ Y, H ≠ H' → Disjoint H H' ∧ ∀ x ∈ H, ∀ y ∈ H', ¬ Star x y) :
    SS β l U (E \ Y.biUnion id) *
      ∏ H ∈ Y, (SS β l U H * Real.exp ((β - Real.log 4) * bd (H : Set Site))) ≤ SS β l U E := by
  classical
  induction Y using Finset.induction_on with
  | empty => simp
  | @insert H Y hH ih =>
    have ih' := ih (fun K hK => h1 K (mem_insert_of_mem hK)) (fun K hK => h2 K (mem_insert_of_mem hK))
      (fun K hK => h3 K (mem_insert_of_mem hK))
      fun K hK K' hK' => h4 K (mem_insert_of_mem hK) K' (mem_insert_of_mem hK')
    have hHm := mem_insert_self H Y
    have hsep : ∀ K ∈ Y, Disjoint H K ∧ ∀ x ∈ H, ∀ y ∈ K, ¬ Star x y := fun K hK =>
      h4 H hHm K (mem_insert_of_mem hK) fun h => hH (h ▸ hK)
    set E' := E \ Y.biUnion id with hE'
    have hHE' : H ⊆ E' := by
      intro x hx
      refine mem_sdiff.mpr ⟨h2 H hHm hx, fun hn => ?_⟩
      obtain ⟨K, hK, hxK⟩ := mem_biUnion.mp hn
      exact disjoint_left.mp (hsep K hK).1 hx hxK
    have hr : Disjoint H (rim E') := by
      rw [disjoint_left]
      intro x hx hxr
      obtain ⟨_, y, hy, hxy⟩ := mem_rim.mp hxr
      have hyE : y ∈ E := mem_of_not_rim (h2 H hHm hx) (disjoint_left.mp (h3 H hHm) hx) hxy
      have hy' : y ∈ Y.biUnion id := by
        by_contra hn; exact hy (mem_sdiff.mpr ⟨hyE, hn⟩)
      obtain ⟨K, hK, hyK⟩ := mem_biUnion.mp hy'
      exact (hsep K hK).2 x hx y hyK hxy
    have h5 := SS_fill (β := β) (l := l) hU (h1 H hHm) hHE' hr
    have h6 : E \ (insert H Y).biUnion id = E' \ H := by
      rw [biUnion_insert, hE', sdiff_sdiff_left, sup_eq_union, union_comm]; rfl
    rw [h6, prod_insert hH]
    have h7 : 0 ≤ ∏ K ∈ Y, (SS β l U K * Real.exp ((β - Real.log 4) * bd (K : Set Site))) :=
      prod_nonneg fun K _ => mul_nonneg (SS_nonneg hU _) (Real.exp_pos _).le
    calc _ = SS β l U (E' \ H) * SS β l U H * Real.exp ((β - Real.log 4) * bd (H : Set Site)) *
          ∏ K ∈ Y, (SS β l U K * Real.exp ((β - Real.log 4) * bd (K : Set Site))) := by ring
      _ ≤ _ := (mul_le_mul_of_nonneg_right h5 h7).trans ih'

/-- The upper bound for `Λ ∖ ⋃ H_j`. -/
theorem solid_upper_sub (hU : ∀ H, 0 ≤ U H)
    (hlow : ∀ E : Finset Site,
      p * E.card - (β / 2 + 5) * bd (E : Set Site) ≤ Real.log (SS β l U E))
    {Λ : Finset Site}
    (hΛ : Real.log (SS β l U Λ) ≤ p * Λ.card - (β / 2 - 7) * bd (Λ : Set Site))
    (Y : Finset (Finset Site))
    (h1 : ∀ H ∈ Y, InH H) (h2 : ∀ H ∈ Y, H ⊆ Λ) (h3 : ∀ H ∈ Y, Disjoint H (rim Λ))
    (h4 : ∀ H ∈ Y, ∀ H' ∈ Y, H ≠ H' → Disjoint H H' ∧ ∀ x ∈ H, ∀ y ∈ H', ¬ Star x y) :
    SS β l U (Λ \ Y.biUnion id) ≤ Real.exp (p * Λ.card - (β / 2 - 7) * bd (Λ : Set Site)) *
      ∏ H ∈ Y, Real.exp (-p * H.card - (β / 2 - 7) * bd (H : Set Site)) := by
  have h5 := SS_fill_many (β := β) (l := l) hU Y h1 h2 h3 h4
  have h6 : ∀ H ∈ Y, Real.exp (p * H.card + (β / 2 - 7) * bd (H : Set Site)) ≤
      SS β l U H * Real.exp ((β - Real.log 4) * bd (H : Set Site)) := by
    intro H _
    have h7 : Real.exp (p * H.card - (β / 2 + 5) * bd (H : Set Site)) ≤ SS β l U H := by
      rw [← Real.log_le_log_iff (Real.exp_pos _) (SS_pos hU H), Real.log_exp]; exact hlow H
    calc _ ≤ Real.exp (p * H.card - (β / 2 + 5) * bd (H : Set Site)) *
          Real.exp ((β - Real.log 4) * bd (H : Set Site)) := by
          rw [← Real.exp_add, Real.exp_le_exp]
          have := mul_le_mul_of_nonneg_right log_four_le (Nat.cast_nonneg (bd (H : Set Site)) : (0:ℝ) ≤ _)
          linarith
      _ ≤ _ := mul_le_mul_of_nonneg_right h7 (Real.exp_pos _).le
  have h7 := prod_le_prod₀ (fun H _ => (Real.exp_pos _).le) h6
  have h8 : SS β l U Λ ≤ Real.exp (p * Λ.card - (β / 2 - 7) * bd (Λ : Set Site)) := by
    rw [← Real.log_le_log_iff (SS_pos hU Λ) (Real.exp_pos _), Real.log_exp]; exact hΛ
  have h9 := (mul_le_mul_of_nonneg_left h7 (SS_nonneg (β := β) (l := l) hU
    (Λ \ Y.biUnion id))).trans (h5.trans h8)
  have h10 : (∏ H ∈ Y, Real.exp (p * H.card + (β / 2 - 7) * bd (H : Set Site))) *
      ∏ H ∈ Y, Real.exp (-p * H.card - (β / 2 - 7) * bd (H : Set Site)) = 1 := by
    rw [← prod_mul_distrib]
    refine prod_eq_one fun H _ => ?_
    rw [← Real.exp_add, Real.exp_eq_one_iff]; ring
  have h11 : 0 ≤ ∏ H ∈ Y, Real.exp (-p * H.card - (β / 2 - 7) * bd (H : Set Site)) :=
    prod_nonneg fun _ _ => (Real.exp_pos _).le
  calc _ = SS β l U (Λ \ Y.biUnion id) *
        (∏ H ∈ Y, Real.exp (p * H.card + (β / 2 - 7) * bd (H : Set Site))) *
        ∏ H ∈ Y, Real.exp (-p * H.card - (β / 2 - 7) * bd (H : Set Site)) := by
        rw [mul_assoc, h10, mul_one]
    _ ≤ _ := mul_le_mul_of_nonneg_right h9 h11

end LJ.Low
