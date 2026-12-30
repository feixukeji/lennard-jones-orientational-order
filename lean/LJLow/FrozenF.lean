import LJLow.Lower
import LJLow.CellLower
import LJLow.Vor
import LJLow.Therm
import LJLow.Dom

/-!
# The free energy with frozen boundary conditions

`frozen_LZ`: Theorem 1.1 (a) in terms of `b = β^(1/60)`.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace LJ.Low

open LJ LowStatement

/-- Relabelling of the energy. -/
lemma HB_comp (m n ℓ : ℝ) (S : Finset Site) {ι κ : Type*} [Fintype ι] [Fintype κ] (e : κ ≃ ι) (x : ι → Plane) :
    HB m n ℓ S (x ∘ e) = HB m n ℓ S x := by
  unfold HB
  congr 1
  · congr 1
    exact Fintype.sum_equiv e _ _ fun i => Fintype.sum_equiv e _ _ fun j => rfl
  · exact Fintype.sum_equiv e _ _ fun i => rfl

/-- Relabelling of integrals. -/
lemma lint_equiv {κ κ' : Type} [Fintype κ] [Fintype κ'] (e : κ ≃ κ') (D : Set Plane) (g : (κ' → Plane) → ℝ≥0∞) :
    ∫⁻ x in {x : κ' → Plane | ∀ i, x i ∈ D}, g x = ∫⁻ x in {x : κ → Plane | ∀ i, x i ∈ D}, g (x ∘ e.symm) := by
  have h := (volume_measurePreserving_piCongrLeft (fun _ : κ' => Plane) e)
  have h1 := h.setLIntegral_comp_preimage_emb
    (MeasurableEquiv.piCongrLeft (fun _ : κ' => Plane) e).measurableEmbedding g {x : κ' → Plane | ∀ i, x i ∈ D}
  rw [← h1]
  have hv : ∀ (x : κ → Plane) (i : κ'), (MeasurableEquiv.piCongrLeft (fun _ : κ' => Plane) e) x i = x (e.symm i) :=
    fun x i => by
      obtain ⟨j, rfl⟩ := e.surjective i
      rw [e.symm_apply_apply]
      exact Equiv.piCongrLeft_apply_apply (fun _ : κ' => Plane) e x j
  have h2 : (MeasurableEquiv.piCongrLeft (fun _ : κ' => Plane) e) ⁻¹' {x : κ' → Plane | ∀ i, x i ∈ D} =
      {x : κ → Plane | ∀ i, x i ∈ D} := by
    ext x
    simp only [mem_preimage, Set.mem_ofPred_eq, hv]
    exact e.symm.forall_congr_right (q := fun j => x j ∈ D)
  rw [h2]
  refine lintegral_congr fun x => ?_
  congr 1
  funext i
  exact hv x i

lemma ae_injective {κ : Type} [Fintype κ] : ∀ᵐ x : κ → Plane, Function.Injective x := by
  rw [ae_iff]; exact volume_not_injective

section
variable {m n ℓ : ℝ} (hn : 2 < n) (hm : n < m) (hℓ : 0 < ℓ) (S : Finset Site)

include hℓ in
/-- Mobile particles in the union of the Voronoi cells do not coincide with the frozen ones. -/
lemma elim_injective {κ : Type*} {x : κ → Plane} (hx : Function.Injective x) (hS : ∀ i, x i ∈ voronoiUnion ℓ S) :
    Function.Injective (Sum.elim x fun p : {p : Site // p ∉ S} => triPoint ℓ p.1) := by
  refine hx.sumElim (fun p q h => Subtype.ext (triPoint_injective hℓ h)) fun i p h => ?_
  exact p.2 (site_voronoiUnion hℓ S (h ▸ hS i))

lemma dB_val (P : SPair m n ℓ) {κ : Type} [Fintype κ] {x : κ → Plane} (hx : Function.Injective x) :
    P.dB S (Subtype.val : im x → Plane) = P.dB S x := by
  have hb : Function.Bijective (fun i : κ => (⟨x i, mem_im.mpr ⟨i, rfl⟩⟩ : im x)) := by
    refine ⟨fun i j h => hx (congrArg Subtype.val h), fun z => ?_⟩
    obtain ⟨i, hi⟩ := mem_im.mp z.2
    exact ⟨i, Subtype.ext hi⟩
  have h1 := HB_comp m n ℓ S (Equiv.ofBijective _ hb) (Subtype.val : im x → Plane)
  unfold SPair.dB
  rw [← h1, Fintype.card_coe, card_im hx]
  rfl

include hn hm hℓ

/-- The ensemble with frozen boundary conditions. -/
lemma frozen_ens (hℓa : ℓ ≤ Gen.spacing m n) (hS : S.Nonempty) {Λ : Set Plane} (hΛ : FrozenBox ℓ S Λ) :
    Ens Λ (N := S.card) (HB m n ℓ S) (HB m n ℓ S (sites ℓ S)) := by
  obtain ⟨P, -, c₀, -, hP⟩ := exists_good hn hm hℓ hℓa
  refine ⟨hΛ.meas, ((measure_mono hΛ.sub).trans_lt (voronoiUnion_bounded hℓ S).measure_lt_top).ne, ?_,
    measurable_HB hn hm hℓ S, 0, ?_⟩
  · obtain ⟨p, hp⟩ := hS
    have h1 : 0 < volume (Metric.closedBall (triPoint ℓ p) (ℓ / 100)) :=
      Metric.measure_closedBall_pos _ _ (by positivity)
    exact (h1.trans_le (measure_mono (hΛ.discs p hp))).ne'
  · have hmb : MeasurableSet (confs Λ S.card) := by rw [confs_eq_pi]; exact MeasurableSet.univ_pi fun _ => hΛ.meas
    filter_upwards [ae_restrict_of_ae ae_injective, ae_restrict_mem hmb] with x hx hxΛ
    have h1 := (hP S x (elim_injective hℓ S hx fun i => hΛ.sub (hxΛ i))).nonneg
    unfold SPair.dB at h1
    rw [Fintype.card_fin, sub_self, mul_zero, sub_zero] at h1
    linarith

/-- The upper bound for the partition function. -/
theorem frozen_LZ_le (hℓa : ℓ ≤ Gen.spacing m n) {η : ℝ} (hη : 0 < η) : ∃ b₁ : ℝ, 1 ≤ b₁ ∧ ∀ b, b₁ ≤ b → ∃ r C : ℝ, 0 ≤ C ∧
    ∀ S : Finset Site, S.Nonempty → ∀ Λ : Set Plane, FrozenBox ℓ S Λ →
      LZ Λ (N := S.card) (HB m n ℓ S) (HB m n ℓ S (sites ℓ S)) (b ^ 60) + S.card * (60 * Real.log b) +
        S.card * thL m n ℓ ≤ η * S.card + C * (bdr ℓ r S).card := by
  obtain ⟨P, -, c₀, hc₀, hP⟩ := exists_good hn hm hℓ hℓa
  set v := (volume (Metric.closedBall (0 : Plane) ℓ)).toReal with hv
  have hv0 : 0 ≤ v := ENNReal.toReal_nonneg
  obtain ⟨b₁, hb₁, h⟩ := SPair.upper_cfg P hn hm hℓ (η := η / (v + 1)) (K₀ := 0) hc₀ (by positivity)
  refine ⟨b₁, by linarith, fun b hb => ?_⟩
  have hb0 : 0 < b := by linarith
  have hb1 : 1 ≤ b := by linarith
  have hlb : 0 ≤ Real.log b := Real.log_nonneg hb1
  refine ⟨2 * ℓ + 3 / 2 * b ^ 2, 62 * ⌈2 * b ^ 2 / ℓ⌉₊ ^ 2 * Real.log b * (⌈2 * ℓ / b ^ 2⌉₊ + 2) ^ 2, by positivity,
    fun S hS Λ hΛ => ?_⟩
  have hE := frozen_ens hn hm hℓ S hℓa hS hΛ
  have hb60 : 0 < b ^ 60 := pow_pos hb0 60
  set D := voronoiUnion ℓ S with hD
  have hDm : MeasurableSet D := (isClosed_voronoiUnion S).measurableSet
  have h1 := h b hb 0 (by simp) D (voronoiUnion_bounded hℓ S) hDm (fun X => P.dB S (Subtype.val : X → Plane)) fun X hX => by
    refine ⟨SPair.frY ℓ S (Subtype.val : X → Plane), ?_, hP S _ (elim_injective hℓ S Subtype.val_injective fun i => hX i.2)⟩
    ext z
    unfold SPair.frY
    rw [Set.Sum.elim_range]
    constructor
    · rintro ⟨⟨i, rfl⟩ | ⟨p, rfl⟩, h2⟩
      · exact i.2
      · exact absurd (site_voronoiUnion hℓ S h2) p.2
    · exact fun hz => ⟨Or.inl ⟨⟨z, hz⟩, rfl⟩, hX hz⟩
  set B : ℝ := (volume D).toReal * (rhoL ℓ * max 0 0 + η / (v + 1)) +
    62 * ⌈2 * b ^ 2 / ℓ⌉₊ ^ 2 * Real.log b * bsq D (b ^ 2) with hB
  set N := S.card with hN
  -- the term with `N` particles
  have h2 : ENNReal.ofReal (Real.exp (N * (60 * Real.log b + thL m n ℓ))) * ((N.factorial : ℝ≥0∞)⁻¹ *
      ∫⁻ x in confs Λ N, ENNReal.ofReal (Real.exp (-b ^ 60 * (HB m n ℓ S x - HB m n ℓ S (sites ℓ S))))) ≤
        ENNReal.ofReal (Real.exp B) := by
    refine le_trans ?_ h1
    unfold cI
    refine le_trans ?_ (ENNReal.le_tsum N)
    rw [mul_left_comm]
    refine mul_le_mul_right ?_ _
    unfold cT
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine le_trans (lintegral_mono_set (fun x hx i => hΛ.sub (hx i) : confs Λ N ⊆ {x : Fin N → Plane | ∀ i, x i ∈ D})) ?_
    refine lintegral_mono_ae ?_
    filter_upwards [ae_restrict_of_ae ae_injective] with x hx
    rw [dB_val S P hx, card_im hx, Fintype.card_fin]
    refine mul_le_mul' (le_of_eq ?_) (le_of_eq ?_)
    · congr 1
      have e : b ^ 60 = Real.exp (60 * Real.log b) := by
        rw [show 60 * Real.log b = ((60 : ℕ) : ℝ) * Real.log b by norm_num, Real.exp_nat_mul, Real.exp_log hb0]
      rw [e, add_zero, ← Real.exp_add, ← Real.exp_nat_mul]
    · unfold SPair.dB
      rw [Fintype.card_fin, ← hN, sub_self, mul_zero, sub_zero, neg_mul]
  have h3 : (N.factorial : ℝ≥0∞)⁻¹ * ∫⁻ x in confs Λ N,
      ENNReal.ofReal (Real.exp (-b ^ 60 * (HB m n ℓ S x - HB m n ℓ S (sites ℓ S)))) ≤
        ENNReal.ofReal (Real.exp (B - N * (60 * Real.log b + thL m n ℓ))) := by
    refine (ENNReal.mul_le_mul_iff_right (a := ENNReal.ofReal (Real.exp (N * (60 * Real.log b + thL m n ℓ))))
      (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne' ENNReal.ofReal_ne_top).mp (h2.trans (le_of_eq ?_))
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
    congr 2; ring
  have h4 := hE.LZ_le hb60.le h3
  have h5 : (volume D).toReal ≤ N * v := ENNReal.toReal_le_of_le_ofReal (by positivity) (volume_voronoiUnion hℓ S)
  have h6 : (bsq D (b ^ 2) : ℝ) ≤ (bdr ℓ (2 * ℓ + 3 / 2 * b ^ 2) S).card * (⌈2 * ℓ / b ^ 2⌉₊ + 2) ^ 2 := by
    exact_mod_cast bsq_voronoi hℓ S (pow_pos hb0 2)
  have h7 : (volume D).toReal * (rhoL ℓ * max 0 0 + η / (v + 1)) ≤ η * N := by
    rw [max_self, mul_zero, zero_add]
    calc (volume D).toReal * (η / (v + 1)) ≤ N * v * (η / (v + 1)) := by gcongr
      _ = η * N * (v / (v + 1)) := by ring
      _ ≤ η * N * 1 := by
          refine mul_le_mul_of_nonneg_left ((div_le_one (by positivity)).mpr (by linarith)) (by positivity)
      _ = _ := mul_one _
  have h8 := mul_le_mul_of_nonneg_left h6
    (show 0 ≤ 62 * (⌈2 * b ^ 2 / ℓ⌉₊ : ℝ) ^ 2 * Real.log b by positivity)
  rw [hB] at h4
  linarith

/-- The lower bound for the partition function. -/
theorem le_frozen_LZ (hℓa : ℓ ≤ Gen.spacing m n) {η : ℝ} (hη : 0 < η) : ∃ r C b₁ : ℝ, 0 ≤ C ∧ 0 ≤ r ∧ 1 ≤ b₁ ∧ ∀ b, b₁ ≤ b →
    ∀ S : Finset Site, S.Nonempty → ∀ Λ : Set Plane, FrozenBox ℓ S Λ →
      -(η * S.card + C * (bdr ℓ r S).card) ≤ LZ Λ (N := S.card) (HB m n ℓ S) (HB m n ℓ S (sites ℓ S)) (b ^ 60) +
        S.card * (60 * Real.log b) + S.card * thL m n ℓ := by
  classical
  obtain ⟨P, -, c₀, hc₀, hP⟩ := exists_good hn hm hℓ hℓa
  obtain ⟨C, r, b₁, hC, hr, hb₁, h⟩ := frozen_lower P hn hm hℓ hη
  have e1 : 0 < 100 / ℓ := by positivity
  refine ⟨r, C, b₁ + 100 / ℓ, hC, hr, by linarith, fun b hb S hS Λ hΛ => ?_⟩
  have hb1 : 1 ≤ b := by linarith
  have hb0 : 0 < b := by linarith
  have hω : (b ^ 23)⁻¹ ≤ ℓ / 100 := by
    have h2 : 100 / ℓ ≤ b ^ 23 := by
      have : b ≤ b ^ 23 := le_self_pow₀ hb1 (by norm_num)
      linarith
    calc (b ^ 23)⁻¹ ≤ (100 / ℓ)⁻¹ := inv_anti₀ e1 h2
      _ = ℓ / 100 := inv_div _ _
  have hE := frozen_ens hn hm hℓ S hℓa hS hΛ
  have hb60 : 0 < b ^ 60 := pow_pos hb0 60
  have h1 := h b (by linarith) S
  have h2 := cell_lower (D := Dr ((b ^ 23)⁻¹)) (Λ := Λ) (measurableSet_Dr _) (y := sites ℓ S) (fun i u hu => by
      refine hΛ.discs i.1 i.2 (mem_closedBall_iff_norm.mpr ?_)
      rw [sites, add_sub_cancel_left]
      exact (mem_Dr.mp hu).trans hω) (fun i j hij u hu v hv he => by
      have h3 : triPoint ℓ (i.1 - j.1) = v - u := by
        rw [triPoint_sub']
        have : triPoint ℓ i.1 + u = triPoint ℓ j.1 + v := he
        rw [sub_eq_sub_iff_add_eq_add, this, add_comm]
      have h4 := norm_triPoint_pos hℓ (sub_ne_zero.mpr fun h => hij (Subtype.ext h))
      rw [h3] at h4
      have h5 := (norm_sub_le v u).trans (add_le_add (mem_Dr.mp hv) (mem_Dr.mp hu))
      linarith)
    (g := fun x : S → Plane => ENNReal.ofReal (Real.exp (-b ^ 60 * (HB m n ℓ S x - HB m n ℓ S (sites ℓ S)))))
    fun σ x => by rw [HB_comp]
  have h3 := lint_equiv (S.equivFin) Λ
    (fun x : Fin S.card → Plane => ENNReal.ofReal (Real.exp (-b ^ 60 * (HB m n ℓ S x - HB m n ℓ S (sites ℓ S)))))
  simp only [HB_comp] at h3
  rw [← h3, Fintype.card_coe] at h2
  have h4 := hE.le_LZ hb60.le (B := -(S.card * (60 * Real.log b + (thL m n ℓ + η))) - C * (bdr ℓ r S).card) (by
    refine h1.trans ?_
    rw [← ENNReal.div_eq_inv_mul, ENNReal.le_div_iff_mul_le (Or.inl (by exact_mod_cast S.card.factorial_ne_zero))
      (Or.inl (ENNReal.natCast_ne_top _)), mul_comm]
    exact h2)
  linarith

end

end LJ.Low