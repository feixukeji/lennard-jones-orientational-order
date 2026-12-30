import LJLow.Cover

/-!
# The upper bound for configurations with many translates

For periodic configurations the local lower bound for the excess is obtained from finite configurations
which contain many disjoint translates of the configuration `X ⊆ D`.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace LJ.Low

open LJ

lemma mem_Sq_add {q x t : Plane} {M : ℝ} : x + t ∈ Sq (q + t) M ↔ x ∈ Sq q M := by
  unfold Sq
  simp only [Set.mem_ofPred_eq, PiLp.add_apply]
  refine forall_congr' fun i => ?_
  constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith

lemma mem_Sqi_add {q x t : Plane} {M r : ℝ} : x + t ∈ Sqi (q + t) M r ↔ x ∈ Sqi q M r := by
  unfold Sqi
  simp only [Set.mem_ofPred_eq, PiLp.add_apply]
  refine forall_congr' fun i => ?_
  constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith

open Classical in
/-- The translate of a finite set. -/
noncomputable def trP (t : Plane) (X : Finset Plane) : Finset Plane := X.image (· + t)

lemma mem_trP {t z : Plane} {X : Finset Plane} : z ∈ trP t X ↔ z - t ∈ X := by
  unfold trP
  rw [Finset.mem_image]
  constructor
  · rintro ⟨x, hx, rfl⟩; rwa [add_sub_cancel_right]
  · exact fun h => ⟨z - t, h, sub_add_cancel _ _⟩

lemma add_mem_trP {t x : Plane} {X : Finset Plane} : x + t ∈ trP t X ↔ x ∈ X := by rw [mem_trP, add_sub_cancel_right]

lemma card_trP (t : Plane) (X : Finset Plane) : (trP t X).card = X.card :=
  Finset.card_image_of_injective _ (add_left_injective t)

lemma sum_tr (t : Plane) (X : Finset Plane) (f : Plane → ℝ) : ∑ y ∈ trP t X, f y = ∑ y ∈ X, f (y + t) :=
  Finset.sum_image fun _ _ _ _ h => add_left_injective t h

lemma HexS_add {ℓ θ : ℝ} {Y Z : Set Plane} {p t : Plane} (hYZ : ∀ x, x + t ∈ Z ↔ x ∈ Y) (h : HexS ℓ θ Y p) :
    HexS ℓ θ Z (p + t) := by
  obtain ⟨ν, h1, h2, h3, h4, h5⟩ := h
  refine ⟨fun k => ν k + t, fun k => ⟨(hYZ _).mpr (h1 k).1, fun h => (h1 k).2 (add_right_cancel h)⟩, fun q hq hqp hd => ?_,
    fun k => ?_, fun k => ?_, fun k => ?_⟩
  · have e : q = q - t + t := (sub_add_cancel _ _).symm
    obtain ⟨k, hk⟩ := h2 (q - t) ((hYZ _).mp (e ▸ hq)) (fun h => hqp (by rw [e, h]))
      (by rw [show q - t - p = q - (p + t) by abel]; exact hd)
    exact ⟨k, (congrArg (· + t) hk).trans (sub_add_cancel _ _)⟩
  · rw [add_sub_add_right_eq_sub]; exact h3 k
  · rw [add_sub_add_right_eq_sub]; exact h4 k
  · rw [add_sub_add_right_eq_sub, add_sub_add_right_eq_sub]; exact h5 k

lemma HexS_add_iff {ℓ θ : ℝ} {X : Finset Plane} {p t : Plane} :
    HexS ℓ θ (trP t X : Set Plane) (p + t) ↔ HexS ℓ θ (X : Set Plane) p := by
  constructor
  · intro h
    have h1 := HexS_add (Y := (trP t X : Set Plane)) (Z := (X : Set Plane)) (t := -t) (fun x => by
      rw [Finset.mem_coe, Finset.mem_coe, mem_trP, sub_eq_add_neg]) h
    rwa [add_neg_cancel_right] at h1
  · exact HexS_add fun x => by rw [Finset.mem_coe, Finset.mem_coe, add_mem_trP]

lemma nh_tr (ℓ : ℝ) (q t : Plane) (M r : ℝ) (X : Finset Plane) : nh ℓ (q + t) M r (trP t X) = nh ℓ q M r X := by
  classical
  unfold nh
  rw [← card_trP t (X.filter fun p => p ∈ Sqi q M r ∧ ¬ HexS ℓ (1 / 50) (X : Set Plane) p)]
  congr 1
  ext z
  obtain ⟨x, rfl⟩ : ∃ x, z = x + t := ⟨z - t, (sub_add_cancel _ _).symm⟩
  rw [add_mem_trP, Finset.mem_filter, Finset.mem_filter, add_mem_trP, mem_Sqi_add, HexS_add_iff]

namespace SPair
variable {m n ℓ : ℝ} (S : SPair m n ℓ)

lemma En_tr (G : Ker) (q t : Plane) (M r : ℝ) (X : Finset Plane) : S.En G (q + t) M r (trP t X) = S.En G q M r X := by
  classical
  unfold En
  have h1 : ∑ p ∈ (trP t X).offDiag, S.w (p.1 - p.2) = ∑ p ∈ X.offDiag, S.w (p.1 - p.2) := by
    refine Finset.sum_nbij' (fun p => (p.1 - t, p.2 - t)) (fun p => (p.1 + t, p.2 + t)) ?_ ?_ ?_ ?_ ?_
    · intro p hp
      rw [Finset.mem_offDiag, mem_trP, mem_trP] at hp
      exact Finset.mem_offDiag.mpr ⟨hp.1, hp.2.1, fun h => hp.2.2 (sub_left_injective h)⟩
    · intro p hp
      rw [Finset.mem_offDiag] at hp
      exact Finset.mem_offDiag.mpr ⟨add_mem_trP.mpr hp.1, add_mem_trP.mpr hp.2.1, fun h => hp.2.2 (add_left_injective t h)⟩
    · intro p _; simp
    · intro p _; simp
    · intro p _; rw [sub_sub_sub_cancel_right]
  have h2 : ∫ x in Sqi (q + t) M r, (∑ y ∈ trP t X, G.F (x - y)) ^ 2 = ∫ x in Sqi q M r, (∑ y ∈ X, G.F (x - y)) ^ 2 := by
    have h3 := (measurePreserving_add_right (volume : Measure Plane) t).setIntegral_preimage_emb
      (measurableEmbedding_addRight t) (fun x => (∑ y ∈ trP t X, G.F (x - y)) ^ 2) (Sqi (q + t) M r)
    rw [← h3]
    have h4 : (fun x => x + t) ⁻¹' Sqi (q + t) M r = Sqi q M r := by ext x; exact mem_Sqi_add
    rw [h4]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    simp only [sum_tr, add_sub_add_right_eq_sub]
  rw [h1, h2]

/-- What is used about a configuration `X ⊆ D` which is repeated in the configurations `Y k`. -/
def HasRep (c₀ : ℝ) (D : Set Plane) (X : Finset Plane) (δ : ℝ) : Prop :=
  ∃ (T : ℕ → Finset Plane) (Y : ℕ → Set Plane) (d : ℕ → ℝ), (∀ k, IsCfg S c₀ (Y k) (d k)) ∧
    (∀ k, (T k : Set Plane).Pairwise fun s t => ∀ x ∈ D, ∀ y ∈ D, x + s ≠ y + t) ∧
    (∀ k, ∀ t ∈ T k, ∀ x ∈ D, (x + t ∈ Y k ↔ x ∈ X)) ∧ (∀ᶠ k in atTop, 0 < (T k).card) ∧
    Tendsto (fun k => d k / (T k).card) atTop (𝓝 δ)

theorem upper_rep (hn : 2 < n) (hm : n < m) (hℓ : 0 < ℓ) {c₀ η K₀ : ℝ} (hc₀ : 0 < c₀) (hη : 0 < η) :
    ∃ b₁ : ℝ, 2 ≤ b₁ ∧ ∀ b, b₁ ≤ b →
      ∀ μ : ℝ, |μ| ≤ K₀ → ∀ D : Set Plane, Bornology.IsBounded D → MeasurableSet D → ∀ δ : Finset Plane → ℝ,
      (∀ X : Finset Plane, (X : Set Plane) ⊆ D → S.HasRep c₀ D X (δ X)) →
      cI D (fun X => ENNReal.ofReal ((b ^ 60 * Real.exp (thL m n ℓ + μ)) ^ X.card) *
        ENNReal.ofReal (Real.exp (-(b ^ 60 * δ X)))) ≤
        ENNReal.ofReal (Real.exp ((volume D).toReal * (rhoL ℓ * max μ 0 + η) +
          62 * ⌈2 * b ^ 2 / ℓ⌉₊ ^ 2 * Real.log b * bsq D (b ^ 2))) := by
  classical
  obtain ⟨w₀, hw₀, hlow⟩ : ∃ w₀ : ℝ, 0 < w₀ ∧ ∀ x : Plane, x ≠ 0 → ‖x‖ ≤ 9 / 10 * ℓ → w₀ ≤ S.w x := S.low
  obtain ⟨G, hr, hG, hG0, b₁, hb₁, h⟩ := S.upper_dom hn hm hℓ (K₀ := K₀) hc₀ hw₀ hη
  obtain ⟨b₀, hb₀, hloc⟩ := S.loc hℓ hc₀ hw₀ hlow hr hG hG0
  refine ⟨max b₁ b₀, hb₁.trans (le_max_left _ _), fun b hb μ hμ D hD hDm δ hδ =>
    h b ((le_max_left _ _).trans hb) μ hμ D hD hDm δ fun X hX I J _ _ q c h1 h2 h4 h5 h6 h7 => ?_⟩
  obtain ⟨T, Y, d, hcfg, hT, hY, hT0, hd⟩ := hδ X hX
  unfold LocIneq
  set A := (b ^ 60 - 3 * b ^ 30) * (∑ i, S.En G (q i) (b ^ 2) b (X.filter (· ∈ Sq (q i) (b ^ 2))) +
      w₀ / 2 * ∑ j, ((X.filter (· ∈ c j)).card : ℝ) * ((X.filter (· ∈ c j)).card - 1)) +
    c₀ / 2 * b ^ 30 * ∑ i, (nh ℓ (q i) (b ^ 2) (2 * b) (X.filter (· ∈ Sq (q i) (b ^ 2))) : ℝ) with hA
  have key : ∀ᶠ k in atTop, A ≤ b ^ 60 * (d k / (T k).card) + Fintype.card I := by
    filter_upwards [hT0] with k hk
    have hk' : (0 : ℝ) < (T k).card := by exact_mod_cast hk
    have h8 := hloc b ((le_max_right _ _).trans hb) (Y k) (d k) (hcfg k) (I := I × T k) (J := J × T k)
      (fun p => q p.1 + p.2.1) (fun p => {x | x - p.2.1 ∈ c p.1}) (fun p => trP p.2.1 (X.filter (· ∈ Sq (q p.1) (b ^ 2))))
      (fun p => trP p.2.1 (X.filter (· ∈ c p.1))) (fun p => by
        ext z
        obtain ⟨x, rfl⟩ : ∃ x, z = x + p.2.1 := ⟨z - p.2.1, (sub_add_cancel _ _).symm⟩
        rw [Finset.mem_coe, add_mem_trP, Finset.mem_filter, Set.mem_inter_iff, mem_Sq_add]
        constructor
        · exact fun h => ⟨(hY k _ p.2.2 x (hX h.1)).mpr h.1, h.2⟩
        · exact fun h => ⟨(hY k _ p.2.2 x (h1 _ h.2)).mp h.1, h.2⟩) (fun p z hz => by
        rw [Finset.mem_coe, mem_trP, Finset.mem_filter] at hz
        refine ⟨?_, hz.2⟩
        have := (hY k _ p.2.2 _ (hX hz.1)).mpr hz.1
        rwa [sub_add_cancel] at this) (fun p x hx y hy => by
        have := h4 p.1 _ hx _ hy
        rwa [sub_sub_sub_cancel_right] at this) (fun p p' hpp => by
        refine Set.disjoint_left.mpr fun z hz hz' => ?_
        obtain ⟨x, rfl⟩ : ∃ x, z = x + p.2.1 := ⟨z - p.2.1, (sub_add_cancel _ _).symm⟩
        obtain ⟨y, hy⟩ : ∃ y, x + p.2.1 = y + p'.2.1 := ⟨x + p.2.1 - p'.2.1, (sub_add_cancel _ _).symm⟩
        rw [mem_Sq_add] at hz
        rw [hy, mem_Sq_add] at hz'
        by_cases ht : p.2 = p'.2
        · rw [ht] at hy
          have hxy := add_right_cancel hy
          subst hxy
          exact Set.disjoint_left.mp (h5 fun h => hpp (Prod.ext h ht)) hz hz'
        · exact hT k p.2.2 p'.2.2 (fun h => ht (Subtype.ext h)) x (h1 _ hz) y (h1 _ hz') hy) (fun p p' hpp => by
        refine Set.disjoint_left.mpr fun z hz hz' => ?_
        by_cases ht : p.2 = p'.2
        · rw [Set.mem_ofPred_eq] at hz hz'
          rw [ht] at hz
          exact Set.disjoint_left.mp (h6 fun h => hpp (Prod.ext h ht)) hz hz'
        · exact hT k p.2.2 p'.2.2 (fun h => ht (Subtype.ext h)) _ (h2 _ hz) _ (h2 _ hz') (by
            rw [sub_add_cancel, sub_add_cancel])) (fun p p' => by
        refine Set.disjoint_left.mpr fun z hz hz' => ?_
        obtain ⟨x, rfl⟩ : ∃ x, z = x + p.2.1 := ⟨z - p.2.1, (sub_add_cancel _ _).symm⟩
        rw [mem_Sq_add] at hz
        rw [Set.mem_ofPred_eq] at hz'
        by_cases ht : p.2 = p'.2
        · rw [ht, add_sub_cancel_right] at hz'
          exact Set.disjoint_left.mp (h7 p.1 p'.1) hz hz'
        · exact hT k p.2.2 p'.2.2 (fun h => ht (Subtype.ext h)) x (h1 _ hz) _ (h2 _ hz') (by rw [sub_add_cancel]))
    simp only [En_tr, nh_tr, card_trP] at h8
    rw [Fintype.sum_prod_type, Fintype.sum_prod_type, Fintype.sum_prod_type] at h8
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul, Fintype.card_prod, Nat.cast_mul,
      ← Finset.mul_sum] at h8
    have h9 : (T k).card * A ≤ b ^ 60 * d k + (T k).card * Fintype.card I := by
      refine le_trans (le_of_eq ?_) (h8.trans (le_of_eq ?_))
      · rw [hA]; ring
      · ring
    have h10 : b ^ 60 * (d k / (T k).card) + Fintype.card I =
        (b ^ 60 * d k + (T k).card * Fintype.card I) / (T k).card := by field_simp
    rw [h10, le_div_iff₀ hk', mul_comm]
    exact h9
  exact ge_of_tendsto ((hd.const_mul _).add_const _) key

end SPair

end LJ.Low