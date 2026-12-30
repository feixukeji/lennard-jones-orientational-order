import LJLow.HeatV

/-!
# The number of particles which are not good

The number of particles which are farther than `r₀` from the complement of the domain and are not good is
bounded by a multiple of the excess energy.
-/

open MeasureTheory Set Filter Topology

set_option linter.unusedSectionVars false

namespace LJ.Low

open LJ LJ.Local LowStatement

lemma HexS.sep {ℓ : ℝ} (hℓ : 0 < ℓ) {Y : Set Plane} {p q : Plane} (h : HexS ℓ (1 / 50) Y p) (hq : q ∈ Y) (hne : q ≠ p) :
    9 / 10 * ℓ < ‖q - p‖ := by
  by_contra hc
  push Not at hc
  obtain ⟨ν, -, h2, h3, -, -⟩ := h
  obtain ⟨k, rfl⟩ := h2 q hq hne (by linarith)
  have h4 := (abs_le.mp (h3 k)).1
  have h5 := pow_le_pow_left₀ (norm_nonneg _) hc 2
  nlinarith [pow_pos hℓ 2]

/-- A set which is mapped to a small set with small fibres is small. -/
lemma card_fiber_le {α β : Type*} [DecidableEq β] {T : Finset α} {P : Finset β} {h : α → β} {K : ℕ} (hP : ∀ a ∈ T, h a ∈ P)
    (hK : ∀ q ∈ P, (T.filter fun a => h a = q).card ≤ K) : T.card ≤ K * P.card := by
  rw [Finset.card_eq_sum_card_fiberwise hP, mul_comm]
  exact (Finset.sum_le_card_nsmul _ _ _ hK).trans (le_of_eq (by rw [smul_eq_mul]))

namespace Sys

variable {N : ℕ} {A : Sys N} {ℓ : ℝ}

/-- Hexagonal particles are separated from all other points. -/
lemma hex_sep (hℓ : 0 < ℓ) {x : Fin N → Plane} (hx : A.Inj x) {i : Fin N} (h : HexS ℓ (1 / 50) (range (A.pt x)) (x i)) {j : A.J}
    (hj : j ≠ Sum.inl (i, 0)) : 9 / 10 * ℓ < ‖x i - A.pt x j‖ := by
  have e : A.pt x (Sum.inl (i, 0)) = x i := by rw [pt_inl, map_zero, add_zero]
  rw [norm_sub_rev]
  exact h.sep hℓ ⟨j, rfl⟩ fun h1 => hj (hx (h1.trans e.symm))

/-- The same for the translates. -/
lemma hex_sep' (hℓ : 0 < ℓ) (htriv : ∀ (_ : A.F) (k : A.K), k = 0) {x : Fin N → Plane} (hx : A.Inj x) {i : Fin N}
    (h : HexS ℓ (1 / 50) (range (A.pt x)) (x i)) {k : A.K} {j : A.J} (hj : j ≠ Sum.inl (i, k)) :
    9 / 10 * ℓ < ‖A.pt x (Sum.inl (i, k)) - A.pt x j‖ := by
  rcases j with ⟨i', k'⟩ | p
  · have h1 := hex_sep hℓ hx h (j := Sum.inl (i', k' - k)) fun h1 => hj (by
      have h2 := Sum.inl.inj h1
      have h3 := congrArg Prod.fst h2
      have h4 := congrArg Prod.snd h2
      simp only at h3 h4
      rw [h3, sub_eq_zero.mp h4])
    rw [pt_inl, map_sub] at h1
    rw [pt_inl, pt_inl]
    refine h1.trans_le (le_of_eq (congrArg _ ?_)); abel
  · have h1 := hex_sep hℓ hx h (j := Sum.inr p) fun h1 => by cases h1
    rw [pt_inl, htriv p k, map_zero, add_zero]; exact h1

/-- The patch near a particle all of whose neighbours are nearly hexagonal. -/
lemma exists_patch {m n : ℝ} (S : SPair m n ℓ) (hℓ : 0 < ℓ) (L : ℕ) : ∃ r₀ Eτ : ℝ, ℓ ≤ r₀ ∧ 0 < Eτ ∧
    ∀ {N : ℕ} {A : Sys N} {Λ : Set Plane} {x : Fin N → Plane}, A.Inj x → (∀ j, A.pt x j ∈ Λ → ∃ i, j = Sum.inl (i, 0)) →
    ∀ i, Metric.closedBall (x i) r₀ ⊆ Λ → (∀ i', ‖x i' - x i‖ ≤ r₀ → HexS ℓ (1 / 50) (range (A.pt x)) (x i')) →
    (∀ i' i'', i' ≠ i'' → ‖x i' - x i‖ ≤ r₀ → ‖x i'' - x i‖ ≤ r₀ → S.w (x i' - x i'') ≤ Eτ) →
    ∃ g : Plane, ‖g‖ = ℓ ∧ ∃ φ : ℤ × ℤ → Fin N, φ 0 = i ∧ ∀ v, Bx L v → ‖x (φ v) - (x i + lat g v)‖ ≤ ℓ / 1000 := by
  classical
  obtain ⟨cq, hcq, hquad⟩ : ∃ c : ℝ, 0 < c ∧ ∀ x : Plane, |‖x‖ ^ 2 / ℓ ^ 2 - 1| ≤ 1 / 50 → c * (‖x‖ ^ 2 / ℓ ^ 2 - 1) ^ 2 ≤ S.w x := S.quad
  obtain ⟨b, hb⟩ : ∃ b : ℝ, b = 12 + 2 * ℓ + L * ℓ := ⟨_, rfl⟩
  have hLℓ : 0 ≤ (L : ℝ) * ℓ := by positivity
  have hb12 : 12 ≤ b := by rw [hb]; linarith
  have hb2 : 2 * ℓ ≤ b := by rw [hb]; linarith
  have hbL : L * ℓ ≤ b := by rw [hb]; linarith
  obtain ⟨τ, hτ⟩ : ∃ τ : ℝ, τ = min (1 / 50) (ℓ / 1000 / ((58 / ℓ + 4) * b ^ 4)) := ⟨_, rfl⟩
  have hτ0 : 0 < τ := by rw [hτ]; exact lt_min (by norm_num) (by positivity)
  have hτ50 : τ ≤ 1 / 50 := by rw [hτ]; exact min_le_left _ _
  have hτK : (58 / ℓ + 4) * τ * b ^ 4 ≤ ℓ / 1000 := by
    have h1 : τ ≤ ℓ / 1000 / ((58 / ℓ + 4) * b ^ 4) := by rw [hτ]; exact min_le_right _ _
    rw [le_div_iff₀ (by positivity)] at h1
    linarith
  have hbb : 12 * b ≤ b ^ 2 := by nlinarith
  refine ⟨b ^ 2 + ℓ, cq * τ ^ 2, by nlinarith, by positivity, fun {N A Λ x} hx hout i hi hhex hw => ?_⟩
  obtain ⟨q, hq⟩ : ∃ q : Plane, ∀ a, q a = x i a - b ^ 2 / 2 := ⟨WithLp.toLp 2 fun a => x i a - b ^ 2 / 2, fun a => rfl⟩
  have near : ∀ z ∈ Sq q (b ^ 2), ‖z - x i‖ ≤ b ^ 2 + ℓ := fun z hz => by
    refine le_of_sq_le_sq ?_ (by positivity)
    rw [norm_two]; simp only [PiLp.sub_apply]
    have h0 := hz 0
    have h1 := hz 1
    rw [hq] at h0 h1
    have h2 : 0 < b ^ 2 := by positivity
    nlinarith [h0.1, h0.2, h1.1, h1.2]
  obtain ⟨X, hX⟩ : ∃ X : Finset Plane, X = (Finset.univ.filter fun i' => x i' ∈ Sq q (b ^ 2)).image x := ⟨_, rfl⟩
  have memX : ∀ z, z ∈ X ↔ ∃ i', x i' = z ∧ z ∈ Sq q (b ^ 2) := fun z => by
    rw [hX, Finset.mem_image]
    constructor
    · rintro ⟨i', hi', rfl⟩; exact ⟨i', rfl, (Finset.mem_filter.mp hi').2⟩
    · rintro ⟨i', rfl, h⟩; exact ⟨i', Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩, rfl⟩
  have pt0 : ∀ i', A.pt x (Sum.inl (i', 0)) = x i' := fun i' => by rw [pt_inl, map_zero, add_zero]
  have hXY : range (A.pt x) ∩ Sq q (b ^ 2) = (X : Set Plane) := by
    ext z
    rw [Finset.mem_coe, memX]
    constructor
    · rintro ⟨⟨j, rfl⟩, hz⟩
      obtain ⟨i', rfl⟩ := hout j (hi (by rw [Metric.mem_closedBall, dist_eq_norm]; exact near _ hz))
      exact ⟨i', (pt0 i').symm, hz⟩
    · rintro ⟨i', rfl, hz⟩; exact ⟨⟨_, pt0 i'⟩, hz⟩
  have hexX : ∀ z ∈ X, HexS ℓ (1 / 50) (range (A.pt x)) z := fun z hz => by
    obtain ⟨i', rfl, h⟩ := (memX z).mp hz
    exact hhex i' (near _ h)
  have subX : ∀ z ∈ X, z ∈ range (A.pt x) := fun z hz => by
    have : z ∈ (X : Set Plane) := hz
    rw [← hXY] at this; exact this.1
  have hxi : x i ∈ X := (memX _).mpr ⟨i, rfl, fun a => by rw [hq]; constructor <;> nlinarith⟩
  obtain ⟨g, hg, h1, -⟩ := SPair.struct_core (ω := ℓ / 1000) hℓ (by linarith) hb2 hτ0.le hτ50 hτK (by linarith) (q := q) (X := X)
    (fun p hp p' hp' hne => by
      rw [norm_sub_rev]; exact (hexX p hp).sep hℓ (subX p' hp') (Ne.symm hne))
    (fun p hp hpi => by
      have h1 := (hexX p hp).restrict hℓ le_rfl hb2 (Sqi_mono (show b ≤ 2 * b by linarith) hpi) |>.congr_near hℓ le_rfl (Y := (X : Set Plane)) (fun z _ => by rw [hXY])
      refine SPair.upgrade hℓ hcq hτ0.le le_rfl hquad (fun e he => ?_) hp h1
      obtain ⟨h2, h3, h4⟩ := Finset.mem_offDiag.mp he
      obtain ⟨i', e1, h5⟩ := (memX _).mp h2
      obtain ⟨i'', e2, h6⟩ := (memX _).mp h3
      rw [← e1, ← e2]
      refine hw i' i'' (fun h => h4 (by rw [← e1, ← e2, h])) (near _ (by rw [e1]; exact h5)) (near _ (by rw [e2]; exact h6)))
    hxi (fun a => by rw [hq]; constructor <;> nlinarith)
  have h2 : ∀ v, Bx L v → ∃ i', ‖x i' - (x i + lat g v)‖ ≤ ℓ / 1000 := fun v hv => by
    have h3 : ‖lat g v‖ ≤ 2 * b := by
      refine (norm_lat_le g v).trans ?_
      rw [hg]
      have h4 : |(v.1 : ℝ)| ≤ L := by exact_mod_cast hv.1
      have h5 : |(v.2 : ℝ)| ≤ L := by exact_mod_cast hv.2
      nlinarith
    obtain ⟨p, hp, hd⟩ := h1 v fun a => by
      have h4 := abs_le.mp ((abs_apply_le (lat g v) a).trans h3)
      rw [PiLp.add_apply, hq]
      constructor <;> linarith [h4.1, h4.2]
    obtain ⟨i', rfl, -⟩ := (memX _).mp hp
    exact ⟨i', hd⟩
  refine ⟨g, hg, fun v => if h : v ≠ 0 ∧ Bx L v then (h2 v h.2).choose else i, by simp, fun v hv => ?_⟩
  by_cases h0 : v = 0
  · subst h0; simp [lat]; positivity
  · have e : (v ≠ 0 ∧ Bx L v) := ⟨h0, hv⟩
    dsimp only
    rw [dite_eq_left e]; exact (h2 v hv).choose_spec

/-- **The number of particles which are not good.** -/
theorem good_count {m n : ℝ} (hn : 2 < n) (S : SPair m n ℓ) (hℓ : 0 < ℓ) (K : ℕ) : ∃ r₀ K₀ : ℝ, ℓ ≤ r₀ ∧ 0 ≤ K₀ ∧
    ∀ c₀ : ℝ, 0 < c₀ → ∃ C : ℝ, 0 ≤ C ∧ ∀ {N : ℕ} {A : Sys N} {c : ℝ} {Λ : Set Plane} {U : (Fin N → Plane) → ℝ}, A.Hyp S c₀ c Λ U →
    ∀ x ∈ confs Λ N, A.Inj x → ∀ T : Finset (Fin N),
      (∀ i ∈ T, Metric.closedBall (x i) r₀ ⊆ Λ ∧ ¬ A.Good n ℓ r₀ K₀ (32 * K + 6) Λ x i) → T.card ≤ C * (U x - c) := by
  classical
  obtain ⟨r₀, Eτ, hr₀, hEτ, hpatch⟩ := exists_patch S hℓ (32 * K + 6)
  obtain ⟨Ks, hKs, hdcy⟩ := sep_dcy (show 0 < 9 / 10 * ℓ by positivity) hn
  obtain ⟨Kf, hKf⟩ := sep_ball (show 0 < 9 / 10 * ℓ by positivity) r₀
  refine ⟨r₀, Ks + 1, hr₀, by positivity, fun c₀ hc₀ => ⟨(1 + Ks + Kf) * c₀⁻¹ + Kf * (2 / Eτ), by positivity,
    fun {N A c Λ U} H x hxΛ hx T hT => ?_⟩⟩
  obtain ⟨δ, hδ⟩ : ∃ δ, δ = U x - c := ⟨_, rfl⟩
  have k1 := H.k1 x hxΛ hx
  have k2 := H.k2 x hxΛ hx
  rw [← hδ] at k1 k2 ⊢
  obtain ⟨B, hB⟩ : ∃ B : Finset (Fin N), B = Finset.univ.filter fun i => ¬ HexS ℓ (1 / 50) (range (A.pt x)) (x i) := ⟨_, rfl⟩
  have memB : ∀ i, i ∈ B ↔ ¬ HexS ℓ (1 / 50) (range (A.pt x)) (x i) := fun i => by rw [hB]; simp
  have hex : ∀ i, i ∉ B → HexS ℓ (1 / 50) (range (A.pt x)) (x i) := fun i hi => by rw [memB, not_not] at hi; exact hi
  have cB : (B.card : ℝ) ≤ c₀⁻¹ * δ := by
    rw [inv_mul_eq_div, le_div_iff₀ hc₀, mul_comm]
    exact k2 B fun i hi => (memB i).mp hi
  have pt0 : ∀ i', A.pt x (Sum.inl (i', 0)) = x i' := fun i' => by rw [pt_inl, map_zero, add_zero]
  have sepx : ∀ i ∉ B, ∀ i', i ≠ i' → 9 / 10 * ℓ ≤ ‖x i - x i'‖ := fun i hi i' hne => by
    have := hex_sep hℓ hx (hex i hi) (j := Sum.inl (i', 0)) fun h => hne (by
      have := congrArg Prod.fst (Sum.inl.inj h); exact this.symm)
    rw [pt0] at this; exact this.le
  -- the pairs with large energy
  obtain ⟨P, hP⟩ : ∃ P : Finset (Fin N × Fin N), P = Finset.univ.filter fun q => q.1 ≠ q.2 ∧ Eτ < S.w (x q.1 - x q.2) := ⟨_, rfl⟩
  have cP : (P.card : ℝ) ≤ 2 / Eτ * δ := by
    have h1 := k1 P fun q hq => by rw [hP] at hq; exact (Finset.mem_filter.mp hq).2.1
    have h2 : (P.card : ℝ) * Eτ ≤ ∑ q ∈ P, S.w (x q.1 - x q.2) := by
      rw [← nsmul_eq_mul]
      exact Finset.card_nsmul_le_sum _ _ _ fun q hq => by rw [hP] at hq; exact (Finset.mem_filter.mp hq).2.2.le
    rw [div_mul_eq_mul_div, le_div_iff₀ hEτ]; linarith
  -- the particles with a large interaction
  obtain ⟨T₂, hT₂⟩ : ∃ T₂ : Finset (Fin N), T₂ = Finset.univ.filter fun i => i ∉ B ∧ ¬ ∀ T : Finset A.J, ∑ j ∈ T, dcy n (x i - A.pt x j) ≤ Ks + 1 := ⟨_, rfl⟩
  have cT₂ : (T₂.card : ℝ) ≤ Ks * B.card := by
    have h1 : ∀ i ∈ T₂, i ∉ B ∧ ∃ T : Finset A.J, Ks + 1 < ∑ j ∈ T, dcy n (x i - A.pt x j) := fun i hi => by
      rw [hT₂] at hi
      have := (Finset.mem_filter.mp hi).2
      push Not at this; exact this
    choose! TT hTT using fun i (hi : i ∈ T₂) => (h1 i hi).2
    -- the translations which occur
    obtain ⟨Kfin, hKfin⟩ : ∃ Kfin : Finset A.K, Kfin = (T₂.biUnion TT).biUnion fun j => Sum.elim (fun q => {q.2}) (fun _ => ∅) j := ⟨_, rfl⟩
    -- the part of the interaction with the points which are not hexagonal
    have h2 : ∀ i ∈ T₂, 1 ≤ ∑ q ∈ B ×ˢ Kfin, dcy n (x i - A.pt x (Sum.inl q)) := fun i hi => by
      have h3 := hTT i hi
      have h4 := Finset.sum_filter_add_sum_filter_not (TT i) (fun j => ∃ q ∈ B ×ˢ Kfin, j = Sum.inl q) fun j => dcy n (x i - A.pt x j)
      have h5 : ∑ j ∈ (TT i).filter (fun j => ¬ ∃ q ∈ B ×ˢ Kfin, j = Sum.inl q), dcy n (x i - A.pt x j) ≤ Ks := by
        have typ : ∀ i' k, (Sum.inl (i', k) : A.J) ∈ (TT i).filter (fun j => ¬ ∃ q ∈ B ×ˢ Kfin, j = Sum.inl q) → i' ∉ B := fun i' k hj hb => by
          obtain ⟨h6, h7⟩ := Finset.mem_filter.mp hj
          refine h7 ⟨(i', k), Finset.mem_product.mpr ⟨hb, ?_⟩, rfl⟩
          rw [hKfin]
          exact Finset.mem_biUnion.mpr ⟨_, Finset.mem_biUnion.mpr ⟨i, hi, h6⟩, by simp⟩
        refine hdcy _ (A.pt x) (x i) fun j hj j' hj' hne => ?_
        rcases j with ⟨i₁, k₁⟩ | p
        · exact (hex_sep' hℓ H.triv hx (hex i₁ (typ i₁ k₁ hj)) (Ne.symm hne)).le
        · rcases j' with ⟨i₁, k₁⟩ | p'
          · rw [norm_sub_rev]; exact (hex_sep' hℓ H.triv hx (hex i₁ (typ i₁ k₁ hj')) hne).le
          · have := H.sepF p p' fun h => hne (by rw [h])
            rw [pt_inr, pt_inr]; linarith
      have h6 : ∑ j ∈ (TT i).filter (fun j => ∃ q ∈ B ×ˢ Kfin, j = Sum.inl q), dcy n (x i - A.pt x j) ≤
          ∑ q ∈ B ×ˢ Kfin, dcy n (x i - A.pt x (Sum.inl q)) := by
        refine le_trans ?_ (le_of_eq (Finset.sum_map (B ×ˢ Kfin) Function.Embedding.inl fun j : A.J => dcy n (x i - A.pt x j)))
        refine Finset.sum_le_sum_of_subset_of_nonneg (fun j hj => ?_) fun _ _ _ => (dcy_pos _ _).le
        obtain ⟨-, q, hq, rfl⟩ := Finset.mem_filter.mp hj
        exact Finset.mem_map.mpr ⟨q, hq, rfl⟩
      linarith
    have h3 : (T₂.card : ℝ) ≤ ∑ i ∈ T₂, ∑ q ∈ B ×ˢ Kfin, dcy n (x i - A.pt x (Sum.inl q)) := by
      have := Finset.card_nsmul_le_sum T₂ _ 1 h2
      rwa [nsmul_eq_mul, mul_one] at this
    refine h3.trans ?_
    simp_rw [Finset.sum_product]
    rw [Finset.sum_comm]
    refine (Finset.sum_le_card_nsmul _ _ Ks fun i' _ => ?_).trans (le_of_eq (by rw [nsmul_eq_mul, mul_comm]))
    rw [← Finset.sum_product' T₂ Kfin fun i k => dcy n (x i - A.pt x (Sum.inl (i', k)))]
    have h4 := hdcy (T₂ ×ˢ Kfin) (fun q => A.pt x (Sum.inl (q.1, -q.2))) (x i') fun q hq q' hq' hne => by
      refine (hex_sep' hℓ H.triv hx (hex q.1 (h1 _ (Finset.mem_product.mp hq).1).1) fun h => hne ?_).le
      have h5 := Sum.inl.inj h
      have h6 := congrArg Prod.fst h5
      have h7 := congrArg Prod.snd h5
      simp only at h6 h7
      exact Prod.ext h6.symm (neg_injective h7).symm
    refine le_trans (le_of_eq (Finset.sum_congr rfl fun q _ => ?_)) h4
    rw [pt_inl, pt_inl, dcy_sub_comm, map_neg]
    congr 1; abel
  -- the particles near a point which is not hexagonal
  obtain ⟨T₃, hT₃⟩ : ∃ T₃ : Finset (Fin N), T₃ = Finset.univ.filter fun i => i ∉ B ∧ ∃ i', i' ∈ B ∧ ‖x i' - x i‖ ≤ r₀ := ⟨_, rfl⟩
  have cT₃ : (T₃.card : ℝ) ≤ Kf * B.card := by
    have h1 : ∀ i ∈ T₃, i ∉ B ∧ ∃ i', i' ∈ B ∧ ‖x i' - x i‖ ≤ r₀ := fun i hi => by rw [hT₃] at hi; exact (Finset.mem_filter.mp hi).2
    have h2 : ∃ h : Fin N → Fin N, ∀ i ∈ T₃, h i ∈ B ∧ ‖x (h i) - x i‖ ≤ r₀ := by
      choose! h hh using fun i (hi : i ∈ T₃) => (h1 i hi).2
      exact ⟨h, hh⟩
    obtain ⟨h, hh⟩ := h2
    exact_mod_cast card_fiber_le (h := h) (fun i hi => (hh i hi).1) fun i' _ => by
      refine hKf _ x (x i') (fun i hi i₁ hi₁ hne => sepx i (h1 i (Finset.mem_filter.mp hi).1).1 i₁ hne) fun i hi => ?_
      obtain ⟨h3, h4⟩ := Finset.mem_filter.mp hi
      rw [norm_sub_rev, ← h4]; exact (hh i h3).2
  -- the particles near a pair with large energy
  obtain ⟨T₄, hT₄⟩ : ∃ T₄ : Finset (Fin N), T₄ = Finset.univ.filter fun i => i ∉ B ∧ ∃ q, q ∈ P ∧ ‖x q.1 - x i‖ ≤ r₀ := ⟨_, rfl⟩
  have cT₄ : (T₄.card : ℝ) ≤ Kf * P.card := by
    have h1 : ∀ i ∈ T₄, i ∉ B ∧ ∃ q, q ∈ P ∧ ‖x q.1 - x i‖ ≤ r₀ := fun i hi => by rw [hT₄] at hi; exact (Finset.mem_filter.mp hi).2
    have h2 : ∃ h : Fin N → Fin N × Fin N, ∀ i ∈ T₄, h i ∈ P ∧ ‖x (h i).1 - x i‖ ≤ r₀ := by
      refine ⟨fun i => if hi : i ∈ T₄ then (h1 i hi).2.choose else (i, i), fun i hi => ?_⟩
      dsimp only
      rw [dite_eq_left hi]; exact (h1 i hi).2.choose_spec
    obtain ⟨h, hh⟩ := h2
    exact_mod_cast card_fiber_le (h := h) (fun i hi => (hh i hi).1) fun q _ => by
      refine hKf _ x (x q.1) (fun i hi i₁ hi₁ hne => sepx i (h1 i (Finset.mem_filter.mp hi).1).1 i₁ hne) fun i hi => ?_
      obtain ⟨h3, h4⟩ := Finset.mem_filter.mp hi
      rw [norm_sub_rev, ← h4]; exact (hh i h3).2
  -- the other particles are good
  have cover : T ⊆ B ∪ (T₂ ∪ (T₃ ∪ T₄)) := fun i hi => by
    by_contra hc
    simp only [Finset.mem_union, not_or] at hc
    obtain ⟨h1, h2, h3, h4⟩ := hc
    obtain ⟨hball, hbad⟩ := hT i hi
    refine hbad ⟨fun j hj => (hex_sep hℓ hx (hex i h1) hj).le, ?_, hball, ?_⟩
    · by_contra h5
      exact h2 (by rw [hT₂]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1, h5⟩)
    · refine hpatch hx (H.out x hxΛ) i hball (fun i' hi' => ?_) fun i' i'' hne hi' _ => ?_
      · by_contra h5
        exact h3 (by rw [hT₃]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1, i', (memB i').mpr h5, hi'⟩)
      · by_contra h5
        push Not at h5
        have h6 : (i', i'') ∈ P := by rw [hP]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne, h5⟩
        exact h4 (by rw [hT₄]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1, (i', i''), h6, hi'⟩)
  have h1 : (T.card : ℝ) ≤ B.card + (T₂.card + (T₃.card + T₄.card)) := by
    have : T.card ≤ B.card + (T₂.card + (T₃.card + T₄.card)) :=
      (Finset.card_le_card cover).trans ((Finset.card_union_le _ _).trans (Nat.add_le_add_left
        ((Finset.card_union_le _ _).trans (Nat.add_le_add_left (Finset.card_union_le _ _) _)) _))
    exact_mod_cast this
  have h2 := mul_le_mul_of_nonneg_left cB (show 0 ≤ 1 + Ks + (Kf : ℝ) by positivity)
  have h3 := mul_le_mul_of_nonneg_left cP (show 0 ≤ (Kf : ℝ) by positivity)
  linarith

end Sys

end LJ.Low