import LJLow.Cfg

/-!
# The localization lemma

The inverse temperature is `β = b ^ 60`, the squares have side `b ^ 2`, and the boundary layer has
width `b`.
-/

open MeasureTheory Set Filter Topology

namespace LJ.Low

open LJ

lemma sum_offDiag_biUnion {K : Type*} [Fintype K] [DecidableEq K] (W : K → Finset Plane)
    (hd : Pairwise fun i j => Disjoint (W i) (W j)) (f : Plane × Plane → ℝ) :
    ∑ q ∈ Finset.univ.biUnion (fun k => (W k).offDiag), f q = ∑ k, ∑ q ∈ (W k).offDiag, f q := by
  refine Finset.sum_biUnion fun i _ j _ hij => ?_
  rw [Function.onFun, Finset.disjoint_left]
  intro q h1 h2
  exact Finset.disjoint_left.mp (hd hij) (Finset.mem_offDiag.mp h1).1 (Finset.mem_offDiag.mp h2).1

lemma offDiag_card_real (X : Finset Plane) [DecidableEq Plane] :
    (X.offDiag.card : ℝ) = X.card * (X.card - 1) := by
  rw [Finset.offDiag_card, Nat.cast_sub (Nat.le_mul_self _)]; push_cast; ring

lemma loc_arith {b C w₀ c₀ δ c1 E A Z ZW T I H : ℝ} (hb2 : 2 ≤ b) (hC : 0 ≤ C) (hw₀ : 0 < w₀)
    (hbκ : C * (1 + 2 / w₀) ≤ b) (hc10 : 0 ≤ c1) (hδ : 0 ≤ δ) (hE : 0 ≤ E) (hA : 0 ≤ A) (hZ : 0 ≤ Z)
    (hT : 0 ≤ T) (sZ : w₀ * Z ≤ ZW) (ht : T ≤ C * (b ^ 120)⁻¹ * (c1 * b ^ 4 + 2 * δ / w₀))
    (hf : (1 - (b ^ 30)⁻¹) * A - b ^ 30 * T ≤ I) (hp : E + ZW + I ≤ 2 * δ) (hH : c₀ * H ≤ δ) :
    (b ^ 60 - 3 * b ^ 30) * (1 / 2 * E + 1 / 2 * A + w₀ / 2 * Z) + c₀ / 2 * b ^ 30 * H ≤
      b ^ 60 * δ + c1 := by
  have hb0 : 0 < b := by linarith
  have hb1 : 1 ≤ b := by linarith
  have hb30 : 0 < b ^ 30 := by positivity
  set s : ℝ := (b ^ 30)⁻¹ with hs
  have hs0 : 0 < s := by positivity
  have hsb : s * b ^ 30 = 1 := inv_mul_cancel₀ hb30.ne'
  have herr : b ^ 60 * (b ^ 30 * T) ≤ c1 + δ := by
    have h2 : C * (c1 * b ^ 4 + 2 * δ / w₀) ≤ C * (1 + 2 / w₀) * b ^ 4 * (c1 + δ) := by
      have hb4 : 1 ≤ b ^ 4 := one_le_pow₀ hb1
      have e1 : C * (1 + 2 / w₀) * b ^ 4 * (c1 + δ) - C * (c1 * b ^ 4 + 2 * δ / w₀) =
          C * (2 / w₀ * c1 * b ^ 4 + b ^ 4 * δ + 2 / w₀ * δ * (b ^ 4 - 1)) := by ring
      have : 0 ≤ C * (2 / w₀ * c1 * b ^ 4 + b ^ 4 * δ + 2 / w₀ * δ * (b ^ 4 - 1)) := by
        have : 0 ≤ b ^ 4 - 1 := by linarith
        positivity
      linarith
    have h3 : C * (1 + 2 / w₀) * b ^ 4 * (c1 + δ) ≤ b ^ 5 * (c1 + δ) := by
      refine mul_le_mul_of_nonneg_right ?_ (by linarith)
      calc C * (1 + 2 / w₀) * b ^ 4 ≤ b * b ^ 4 := mul_le_mul_of_nonneg_right hbκ (by positivity)
        _ = b ^ 5 := by ring
    calc b ^ 60 * (b ^ 30 * T)
        ≤ b ^ 60 * (b ^ 30 * (C * (b ^ 120)⁻¹ * (c1 * b ^ 4 + 2 * δ / w₀))) := by gcongr
      _ = (b ^ 30)⁻¹ * (C * (c1 * b ^ 4 + 2 * δ / w₀)) := by field_simp
      _ ≤ (b ^ 30)⁻¹ * (b ^ 5 * (c1 + δ)) :=
          mul_le_mul_of_nonneg_left (h2.trans h3) (by positivity)
      _ = (b ^ 25)⁻¹ * (c1 + δ) := by field_simp
      _ ≤ 1 * (c1 + δ) := mul_le_mul_of_nonneg_right
          (inv_le_one_of_one_le₀ (one_le_pow₀ hb1)) (by linarith)
      _ = _ := one_mul _
  have hs1 : s ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ hb1)
  set EE : ℝ := 1 / 2 * E + 1 / 2 * A + w₀ / 2 * Z with hEE
  have hEE0 : 0 ≤ EE := by positivity
  have h1 : 2 * (1 - s) * EE - b ^ 30 * T ≤ 2 * δ := by
    have e1 : 2 * (1 - s) * EE = (1 - s) * E + (1 - s) * A + (1 - s) * (w₀ * Z) := by
      rw [hEE]; ring
    have h2 : (1 - s) * E ≤ E := by nlinarith
    have h3 : (1 - s) * (w₀ * Z) ≤ w₀ * Z := by nlinarith [mul_nonneg hw₀.le hZ]
    linarith
  have hbb : 4 ≤ b ^ 30 := by
    calc (4 : ℝ) ≤ 2 ^ 30 := by norm_num
      _ ≤ b ^ 30 := pow_le_pow_left₀ (by norm_num) hb2 30
  have hb60 : b ^ 60 = b ^ 30 * b ^ 30 := by ring
  rw [hb60] at herr ⊢
  generalize b ^ 30 = B at *
  have hb60' : B ≤ B * B := by nlinarith
  have e2 : (B * B - B) * (1 - s) = B * B - 2 * B + 1 := by
    linear_combination (1 - B) * hsb
  have h2 : (B * B - B) * (2 * (1 - s) * EE - B * T) ≤ (B * B - B) * (2 * δ) :=
    mul_le_mul_of_nonneg_left h1 (by linarith)
  have h3 : (B * B - B) * (B * T) ≤ B * B * (B * T) :=
    mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  have h4 : (B * B - 3 * B) * EE ≤ (B * B - B) * (1 - s) * EE := by
    rw [e2]; exact mul_le_mul_of_nonneg_right (by linarith) hEE0
  have h5 : c₀ / 2 * B * H ≤ B / 2 * δ := by
    have := mul_le_mul_of_nonneg_left hH (show 0 ≤ B / 2 by positivity)
    calc c₀ / 2 * B * H = B / 2 * (c₀ * H) := by ring
      _ ≤ _ := this
  have h6 : δ / 2 ≤ B / 2 * δ := by nlinarith
  have e3 : (B * B - B) * (2 * (1 - s) * EE - B * T) =
      2 * ((B * B - B) * (1 - s) * EE) - (B * B - B) * (B * T) := by ring
  have e4 : (B * B - B) * (2 * δ) = 2 * (B * B * δ) - 2 * (B * δ) := by ring
  have e5 : B / 2 * δ = B * δ / 2 := by ring
  rw [e3, e4] at h2
  rw [e5] at h5 h6
  linarith

namespace SPair
variable {m n ℓ : ℝ} (S : SPair m n ℓ)

theorem loc (hℓ : 0 < ℓ) {c₀ w₀ : ℝ} (hc₀ : 0 < c₀) (hw₀ : 0 < w₀)
    (hlow : ∀ x : Plane, x ≠ 0 → ‖x‖ ≤ 9 / 10 * ℓ → w₀ ≤ S.w x)
    {G : Ker} (hr : G.Rapid) (hG : ∀ ξ, G.k ξ ^ 2 ≤ S.K.k ξ) (hG0 : G.k 0 = 0) :
    ∃ b₀ : ℝ, 2 ≤ b₀ ∧ ∀ b : ℝ, b₀ ≤ b → ∀ (Y : Set Plane) (δ : ℝ), IsCfg S c₀ Y δ →
    ∀ {I J : Type} [Fintype I] [Fintype J] (q : I → Plane) (c : J → Set Plane)
      (X : I → Finset Plane) (Z : J → Finset Plane),
    (∀ i, (X i : Set Plane) = Y ∩ Sq (q i) (b ^ 2)) → (∀ j, (Z j : Set Plane) ⊆ Y ∩ c j) →
    (∀ j, ∀ x ∈ c j, ∀ y ∈ c j, ‖x - y‖ ≤ 9 / 10 * ℓ) →
    (Pairwise fun i j => Disjoint (Sq (q i) (b ^ 2)) (Sq (q j) (b ^ 2))) →
    (Pairwise fun i j => Disjoint (c i) (c j)) → (∀ i j, Disjoint (Sq (q i) (b ^ 2)) (c j)) →
    (b ^ 60 - 3 * b ^ 30) * (∑ i, S.En G (q i) (b ^ 2) b (X i) +
        w₀ / 2 * ∑ j, ((Z j).card : ℝ) * ((Z j).card - 1)) +
      c₀ / 2 * b ^ 30 * ∑ i, (nh ℓ (q i) (b ^ 2) (2 * b) (X i) : ℝ) ≤
      b ^ 60 * δ + Fintype.card I := by
  classical
  obtain ⟨C, hC, htail⟩ := tail_int hℓ hr
  set κ : ℝ := C * (1 + 2 / w₀) with hκ
  have hκ0 : 0 ≤ κ := by positivity
  refine ⟨max 2 (max ℓ κ), le_max_left _ _, fun b hb Y δ hY I J _ _ q c X Z hX hZ hdc hdq hdcc hdqc => ?_⟩
  have hb2 : 2 ≤ b := (le_max_left _ _).trans hb
  have hbℓ : ℓ ≤ b := (le_max_left _ _).trans ((le_max_right _ _).trans hb)
  have hbκ : κ ≤ b := (le_max_right _ _).trans ((le_max_right _ _).trans hb)
  have hb0 : 0 < b := by linarith
  have hb1 : 1 ≤ b := by linarith
  have hδ := hY.nonneg
  obtain ⟨Γ, hΓc, hΓs, hΓi, hk1⟩ := hY.k1 G hr hG hG0
  have hΓ0 : 0 ≤ ∫ x, Γ x ^ 2 := integral_nonneg fun x => sq_nonneg _
  -- close pairs
  have hP : ∀ T : Finset (Plane × Plane), (∀ q ∈ T, q.1 ∈ Y ∧ q.2 ∈ Y ∧ q.1 ≠ q.2 ∧
      ‖q.1 - q.2‖ ≤ 9 / 10 * ℓ) → (T.card : ℝ) ≤ 2 * δ / w₀ := by
    intro T hT
    have h1 := hk1 T fun q hq => ⟨(hT q hq).1, (hT q hq).2.1, (hT q hq).2.2.1⟩
    have h2 : T.card * w₀ ≤ ∑ q ∈ T, S.w (q.1 - q.2) := by
      rw [← nsmul_eq_mul, ← Finset.sum_const]
      exact Finset.sum_le_sum fun q hq => hlow _ (sub_ne_zero.mpr (hT q hq).2.2.1) (hT q hq).2.2.2
    rw [le_div_iff₀ hw₀]; linarith
  have ht := htail Y (2 * δ / w₀) (by positivity) hP b hb1 Γ hΓc hΓs q X hX hdq
  set t : I → ℝ := fun i => ∫ x in Sqi (q i) (b ^ 2) b, (Γ x - ∑ y ∈ X i, G.F (x - y)) ^ 2 with htdef
  set A : I → ℝ := fun i => ∫ x in Sqi (q i) (b ^ 2) b, (∑ y ∈ X i, G.F (x - y)) ^ 2 with hA
  have hA0 : ∀ i, 0 ≤ A i := fun i => integral_nonneg fun x => sq_nonneg _
  set s : ℝ := (b ^ 30)⁻¹ with hs
  have hb30 : 0 < b ^ 30 := by positivity
  have hs0 : 0 < s := by positivity
  have hsb : s * b ^ 30 = 1 := inv_mul_cancel₀ hb30.ne'
  -- the field
  have hcX : ∀ i, Continuous fun x => ∑ y ∈ X i, G.F (x - y) := fun i =>
    continuous_finsetSum _ fun y _ => G.continuous_F.comp (continuous_id.sub continuous_const)
  have hfield : ∑ i, ((1 - s) * A i - b ^ 30 * t i) ≤ ∫ x, Γ x ^ 2 := by
    have h1 : ∀ i, (1 - s) * A i - b ^ 30 * t i ≤ ∫ x in Sqi (q i) (b ^ 2) b, Γ x ^ 2 := by
      intro i
      have hcpt := isCompact_Sqi (q i) (b ^ 2) b
      have i1 : IntegrableOn (fun x => (1 - s) * (∑ y ∈ X i, G.F (x - y)) ^ 2)
          (Sqi (q i) (b ^ 2) b) :=
        (continuous_const.mul ((hcX i).pow 2)).continuousOn.integrableOn_compact hcpt
      have i2 : IntegrableOn (fun x => b ^ 30 * (Γ x - ∑ y ∈ X i, G.F (x - y)) ^ 2)
          (Sqi (q i) (b ^ 2) b) :=
        (continuous_const.mul ((hΓc.sub (hcX i)).pow 2)).continuousOn.integrableOn_compact hcpt
      rw [hA, htdef]
      dsimp only
      rw [← integral_const_mul, ← integral_const_mul, ← integral_sub i1 i2]
      refine setIntegral_mono (i1.sub i2) hΓi.integrableOn fun x => ?_
      dsimp only
      set a := ∑ y ∈ X i, G.F (x - y)
      set g := Γ x
      have h3 : 0 ≤ s * (a + b ^ 30 * (g - a)) ^ 2 := by positivity
      have h4 : s * (a + b ^ 30 * (g - a)) ^ 2 =
          s * a ^ 2 + 2 * (s * b ^ 30) * a * (g - a) + (s * b ^ 30) * b ^ 30 * (g - a) ^ 2 := by ring
      rw [h4, hsb] at h3
      nlinarith [sq_nonneg (g - a)]
    refine (Finset.sum_le_sum fun i _ => h1 i).trans ?_
    rw [← integral_iUnion_fintype (fun i => (isClosed_Sqi (q i) (b ^ 2) b).measurableSet)
      (fun i j hij => (hdq hij).mono (Sqi_subset hb0) (Sqi_subset hb0))
      (fun i => hΓi.integrableOn)]
    exact setIntegral_le_integral hΓi (Eventually.of_forall fun x => sq_nonneg _)
  -- the pairs
  set W : I ⊕ J → Finset Plane := Sum.elim X Z with hW
  set D : I ⊕ J → Set Plane := Sum.elim (fun i => Sq (q i) (b ^ 2)) c with hD
  have hWD : ∀ k, (W k : Set Plane) ⊆ Y ∩ D k := by
    rintro (i | j)
    · exact (hX i).le
    · exact hZ j
  have hDd : Pairwise fun i j => Disjoint (D i) (D j) := by
    rintro (i | i) (j | j) hij
    · exact hdq fun h => hij (congrArg _ h)
    · exact hdqc i j
    · exact (hdqc j i).symm
    · exact hdcc fun h => hij (congrArg _ h)
  have hWd : Pairwise fun i j => Disjoint (W i) (W j) := fun i j hij => by
    refine Finset.disjoint_coe.mp ?_
    exact (hDd hij).mono (fun x hx => (hWD i hx).2) fun x hx => (hWD j hx).2
  have hpair := hk1 (Finset.univ.biUnion fun k => (W k).offDiag) fun p hp => by
    obtain ⟨k, -, hk⟩ := Finset.mem_biUnion.mp hp
    obtain ⟨h1, h2, h3⟩ := Finset.mem_offDiag.mp hk
    exact ⟨(hWD k h1).1, (hWD k h2).1, h3⟩
  rw [sum_offDiag_biUnion W hWd (fun p => S.w (p.1 - p.2)), Fintype.sum_sum_type] at hpair
  set E : I → ℝ := fun i => ∑ p ∈ (X i).offDiag, S.w (p.1 - p.2) with hE
  have hE0 : ∀ i, 0 ≤ E i := fun i => Finset.sum_nonneg fun p hp =>
    S.w_nonneg (sub_ne_zero.mpr (Finset.mem_offDiag.mp hp).2.2)
  have hZw : ∀ j, w₀ * (((Z j).card : ℝ) * ((Z j).card - 1)) ≤
      ∑ p ∈ (Z j).offDiag, S.w (p.1 - p.2) := by
    intro j
    rw [← offDiag_card_real, mul_comm, ← nsmul_eq_mul, ← Finset.sum_const]
    refine Finset.sum_le_sum fun p hp => ?_
    obtain ⟨h2, h3, h4⟩ := Finset.mem_offDiag.mp hp
    exact hlow _ (sub_ne_zero.mpr h4) (hdc j _ (hZ j h2).2 _ (hZ j h3).2)
  -- the points which are not hexagonal
  have hnh : c₀ * ∑ i, (nh ℓ (q i) (b ^ 2) (2 * b) (X i) : ℝ) ≤ δ := by
    set N : I → Finset Plane := fun i => (X i).filter fun p =>
      p ∈ Sqi (q i) (b ^ 2) (2 * b) ∧ ¬ HexS ℓ (1 / 50) (X i : Set Plane) p with hN
    have h1 : ((Finset.univ.biUnion N).card : ℝ) = ∑ i, (nh ℓ (q i) (b ^ 2) (2 * b) (X i) : ℝ) := by
      rw [Finset.card_biUnion fun i _ j _ hij => ?_]
      · rw [Nat.cast_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        unfold nh
        congr!
      · have h2 := hWd (show (Sum.inl i : I ⊕ J) ≠ Sum.inl j from fun h => hij (Sum.inl_injective h))
        exact h2.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)
    rw [← h1]
    refine hY.k2 _ fun p hp => ?_
    obtain ⟨i, -, hi⟩ := Finset.mem_biUnion.mp hp
    obtain ⟨h2, h3, h4⟩ := Finset.mem_filter.mp hi
    have h5 : p ∈ (X i : Set Plane) := h2
    refine ⟨((hX i).le h5).1, fun h => h4 ?_⟩
    rw [hX i]
    exact h.restrict hℓ le_rfl (by linarith) h3
  -- combination
  have hEn : ∑ i, S.En G (q i) (b ^ 2) b (X i) = 1 / 2 * ∑ i, E i + 1 / 2 * ∑ i, A i := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => rfl
  have sZ : w₀ * ∑ j, ((Z j).card : ℝ) * ((Z j).card - 1) ≤
      ∑ j, ∑ p ∈ (Z j).offDiag, S.w (p.1 - p.2) := by
    rw [Finset.mul_sum]; exact Finset.sum_le_sum fun j _ => hZw j
  have sZ0 : 0 ≤ ∑ j, ((Z j).card : ℝ) * ((Z j).card - 1) := Finset.sum_nonneg fun j _ => by
    rw [← offDiag_card_real]; exact Nat.cast_nonneg _
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at hfield
  rw [hEn]
  exact loc_arith hb2 hC hw₀ hbκ (Nat.cast_nonneg _) hδ (Finset.sum_nonneg fun i _ => hE0 i)
    (Finset.sum_nonneg fun i _ => hA0 i) sZ0
    (Finset.sum_nonneg fun i _ => integral_nonneg fun x => sq_nonneg _) sZ ht hfield hpair hnh
end SPair

end LJ.Low
