import LJLow.Walls
import LJLow.ProofPer
import LJLow.StatementWalls

/-!
# Hard walls: the upper bound for the partition function
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal Real

namespace LJ.Low

open LJ LowStatement Local

lemma sqrt_small (c : ℝ) {ε : ℝ} (hε : 0 < ε) : ∀ᶠ N : ℕ in atTop, c * √N ≤ ε * N := by
  have h1 : Tendsto (fun N : ℕ => √(N : ℝ)) atTop atTop := Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [h1.eventually_ge_atTop (c / ε)] with N hN
  rw [div_le_iff₀ hε] at hN
  have h2 : (0 : ℝ) ≤ √N := Real.sqrt_nonneg _
  calc c * √N ≤ √N * ε * √N := mul_le_mul_of_nonneg_right hN h2
    _ = ε * (√N * √N) := by ring
    _ = ε * N := by rw [Real.mul_self_sqrt (Nat.cast_nonneg _)]

lemma HF_comp (m n : ℝ) {ι κ : Type*} [Fintype ι] [Fintype κ] (e : κ ≃ ι) (x : ι → Plane) : HF m n (x ∘ e) = HF m n x := by
  unfold HF
  congr 1
  exact Fintype.sum_equiv e _ _ fun i => Fintype.sum_equiv e _ _ fun j => rfl

lemma HF_energy {m n : ℝ} (hn : 2 < n) (hm : n < m) {N : ℕ} (x : Fin N → Plane) : HF m n x = Gen.energy m n x := by
  have e1 : 2 * Gen.energy m n x = ∑ i, ∑ j ∈ Finset.univ.erase i, Gen.V m n ‖x i - x j‖ := by
    unfold Gen.energy
    rw [← Gen.sum_erase_eq_two (fun i j => Gen.V m n (dist (x i) (x j))) (fun i j => by rw [dist_comm])]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by rw [dist_eq_norm]
  have e2 : ∀ i, ∑ j ∈ Finset.univ.erase i, Gen.V m n ‖x i - x j‖ = ∑ j, Gen.V m n ‖x i - x j‖ := fun i => by
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i), sub_self, V_zero hn hm, add_zero]
  simp_rw [e2] at e1
  unfold HF
  linarith

/-- From integrals over finite configurations to the partition function with `N` particles; the energies differ by at most `e`. -/
lemma LZ_le_of_cI' {N : ℕ} {Λ : Set Plane} {U : (Fin N → Plane) → ℝ} {c b θ B e : ℝ} {δ : Finset Plane → ℝ} (hE : Ens Λ U c)
    (hb : 0 < b) (hδ : ∀ x : Fin N → Plane, (∀ i, x i ∈ Λ) → Function.Injective x → δ (im x) - e ≤ U x - c)
    (h : cI Λ (fun X => ENNReal.ofReal ((b ^ 60 * Real.exp (θ + 0)) ^ X.card) * ENNReal.ofReal (Real.exp (-(b ^ 60 * δ X)))) ≤
      ENNReal.ofReal (Real.exp B)) :
    LZ Λ U c (b ^ 60) + N * (60 * Real.log b) + N * θ ≤ B + b ^ 60 * e := by
  have h2 : ENNReal.ofReal (Real.exp (N * (60 * Real.log b + θ) - b ^ 60 * e)) * ((N.factorial : ℝ≥0∞)⁻¹ *
      ∫⁻ x in confs Λ N, ENNReal.ofReal (Real.exp (-b ^ 60 * (U x - c)))) ≤ ENNReal.ofReal (Real.exp B) := by
    refine le_trans ?_ h
    unfold cI
    refine le_trans ?_ (ENNReal.le_tsum N)
    rw [mul_left_comm]
    refine mul_le_mul_right ?_ _
    unfold cT
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_mono_ae ?_
    filter_upwards [ae_restrict_of_ae ae_injective, ae_restrict_mem (measurableSet_pi hE.meas)] with x hx hxD
    rw [card_im hx, Fintype.card_fin, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have e1 : b ^ 60 = Real.exp (60 * Real.log b) := by
      rw [show 60 * Real.log b = ((60 : ℕ) : ℝ) * Real.log b by norm_num, Real.exp_nat_mul, Real.exp_log hb]
    have e2 : (b ^ 60 * Real.exp (θ + 0)) ^ N = Real.exp (N * (60 * Real.log b + θ)) := by
      rw [e1, add_zero, ← Real.exp_add, ← Real.exp_nat_mul]
    rw [e2, ← Real.exp_add, ← Real.exp_add]
    refine Real.exp_le_exp.mpr ?_
    have h3 := mul_le_mul_of_nonneg_left (hδ x hxD hx) (pow_pos hb 60).le
    linarith
  have h3 : (N.factorial : ℝ≥0∞)⁻¹ * ∫⁻ x in confs Λ N, ENNReal.ofReal (Real.exp (-b ^ 60 * (U x - c))) ≤
        ENNReal.ofReal (Real.exp (B - (N * (60 * Real.log b + θ) - b ^ 60 * e))) := by
    refine (ENNReal.mul_le_mul_iff_right (a := ENNReal.ofReal (Real.exp (N * (60 * Real.log b + θ) - b ^ 60 * e)))
      (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne' ENNReal.ofReal_ne_top).mp (h2.trans (le_of_eq ?_))
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
    congr 2; ring
  have := hE.LZ_le (pow_pos hb 60).le h3
  linarith

section
variable {m n : ℝ} (hn : 2 < n) (hm : n < m)
include hn hm

lemma energy_lb (N : ℕ) : ∃ K : ℝ, ∀ x : Fin N → Plane, -K ≤ Gen.energy m n x := by
  obtain ⟨C, hC, h⟩ := V_ge_dcy hn hm
  refine ⟨1 / 2 * ∑ _i : Fin N, ∑ _j : Fin N, C, fun x => ?_⟩
  rw [← HF_energy hn hm]
  unfold HF
  rw [← mul_neg, ← Finset.sum_neg_distrib]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => ?_) (by norm_num)
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_le_sum fun j _ => (neg_le_neg ?_).trans (h _)
  exact mul_le_of_le_one_right hC (dcy_le_one (by linarith) _)

lemma hard_ens {ρ k : ℝ} (hρ : 0 < ρ) {N : ℕ} (hN : 1 ≤ N) {Λ : Set Plane} (h : HardBox ρ k N Λ) (c : ℝ) :
    Ens Λ (N := N) (Gen.energy m n) c := by
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  obtain ⟨K, hK⟩ := energy_lb hn hm N
  refine ⟨h.compact.isClosed.measurableSet, h.compact.measure_lt_top.ne, ?_, ?_, c + K, ae_of_all _ fun x => by linarith [hK x]⟩
  · rw [h.area]; exact (ENNReal.ofReal_pos.mpr (by positivity)).ne'
  · have : (Gen.energy m n : (Fin N → Plane) → ℝ) = HF m n := funext fun x => (HF_energy hn hm x).symm
    rw [this]; exact measurable_HF m n

/-- The potential is negative outside the unit disc. -/
lemma V_nonpos {r : ℝ} (hr : 1 ≤ r) : Gen.V m n r ≤ 0 := by
  unfold Gen.V
  refine div_nonpos_of_nonpos_of_nonneg ?_ (by linarith)
  have h1 : r ^ (-m) ≤ r ^ (-n) := Real.rpow_le_rpow_of_exponent_le hr (by linarith)
  have h2 : 0 ≤ r ^ (-m) := Real.rpow_nonneg (by linarith) _
  nlinarith

variable {ℓ : ℝ} (hℓ : 0 < ℓ)
include hℓ

/-- The energy of the sites of `S`. -/
lemma HB_sites_ge : ∃ C : ℝ, 0 ≤ C ∧ ∀ S : Finset Site, S.card * Gen.latEnergy m n ℓ - C * bdS n ℓ S ≤ HB m n ℓ S (sites ℓ S) := by
  obtain ⟨C, hC, h⟩ := V_ge_dcy hn hm
  refine ⟨C, hC, fun S => ?_⟩
  have h1 : ∀ i : S, ∑ j : S, Gen.V m n ‖triPoint ℓ i.1 - triPoint ℓ j.1‖ +
      ∑' p : {p : Site // p ∉ S}, Gen.V m n ‖triPoint ℓ i.1 - triPoint ℓ p.1‖ = siteSum m n ℓ := fun i => by
    have hs := summable_V hn hm hℓ (triPoint ℓ i.1)
    rw [tsum_notMem hs, add_sub_cancel]
    simp_rw [← triPoint_sub']
    rw [tsum_site_sub (fun z => Gen.V m n ‖triPoint ℓ z‖) i.1]
    have h3 := summable_V hn hm hℓ 0
    simp only [zero_sub, norm_neg] at h3
    rw [Local.tsum_split_zero h3, triPoint_zero', V_zero hn hm, zero_add]
    rfl
  have h2 : ∀ i : S, -(C * ∑' p : {p : Site // p ∉ S}, dcy n (triPoint ℓ i.1 - triPoint ℓ p.1)) ≤
      ∑' p : {p : Site // p ∉ S}, Gen.V m n ‖triPoint ℓ i.1 - triPoint ℓ p.1‖ := fun i => by
    rw [← tsum_mul_left, ← tsum_neg]
    exact Summable.tsum_le_tsum (fun p => h _) ((((summable_dcy hℓ hn _).subtype _).mul_left C).neg)
      ((summable_V hn hm hℓ (triPoint ℓ i.1)).subtype _)
  have h3 : HB m n ℓ S (sites ℓ S) = ∑ i : S, (1 / 2 * siteSum m n ℓ +
      1 / 2 * ∑' p : {p : Site // p ∉ S}, Gen.V m n ‖triPoint ℓ i.1 - triPoint ℓ p.1‖) := by
    unfold HB sites
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by rw [← h1 i]; ring
  have h4 : ∑ i : S, (1 / 2 * siteSum m n ℓ - C * ∑' p : {p : Site // p ∉ S}, dcy n (triPoint ℓ i.1 - triPoint ℓ p.1)) ≤
      HB m n ℓ S (sites ℓ S) := by
    rw [h3]
    refine Finset.sum_le_sum fun i _ => ?_
    have h5 : 0 ≤ C * ∑' p : {p : Site // p ∉ S}, dcy n (triPoint ℓ i.1 - triPoint ℓ p.1) :=
      mul_nonneg hC (tsum_nonneg fun _ => (dcy_pos _ _).le)
    linarith [h2 i]
  refine le_trans (le_of_eq ?_) h4
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul, ← Finset.mul_sum]
  rfl

/-- The configurations in the container can be completed to configurations in the plane, with small errors in the energy. -/
def Compl (P : SPair m n ℓ) (c₀ ρ k : ℝ) : Prop := ∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in atTop, ∀ Λ : Set Plane, HardBox ρ k N Λ →
  ∃ δ : Finset Plane → ℝ, (∀ X : Finset Plane, (X : Set Plane) ⊆ Λ → ∃ Y : Set Plane, Y ∩ Λ = X ∧ IsCfg P c₀ Y (δ X)) ∧
    ∀ x : Fin N → Plane, (∀ i, x i ∈ Λ) → Function.Injective x → δ (im x) - ε * N ≤ Gen.energy m n x - N * Gen.latEnergy m n ℓ

omit hn hm hℓ in
lemma im_equiv {κ : Type} [Fintype κ] {x : κ → Plane} (hx : Function.Injective x) :
    ∃ e : κ ≃ im x, x = (Subtype.val : im x → Plane) ∘ e := by
  have hb : Function.Bijective (fun i : κ => (⟨x i, mem_im.mpr ⟨i, rfl⟩⟩ : im x)) := by
    refine ⟨fun i j h => hx (congrArg Subtype.val h), fun z => ?_⟩
    obtain ⟨i, hi⟩ := mem_im.mp z.2
    exact ⟨i, Subtype.ext hi⟩
  exact ⟨Equiv.ofBijective _ hb, rfl⟩

/-- Low density. -/
lemma compl_low (hℓa : ℓ = Gen.spacing m n) (ρ k : ℝ) : ∃ (P : SPair m n ℓ) (c₀ : ℝ), 0 < c₀ ∧ Compl P c₀ ρ k := by
  subst hℓa
  obtain ⟨P, hP0, -⟩ := exists_good hn hm hℓ le_rfl
  obtain ⟨c₀, hc₀, h⟩ := isCfg_free hn hm P (hP0 rfl)
  refine ⟨P, c₀, hc₀, fun ε hε => Eventually.of_forall fun N Λ _ => ⟨fun X => HF m n (Subtype.val : X → Plane) - X.card * Gen.e m n,
    fun X hX => ⟨X, inter_eq_left.mpr hX, ?_⟩, fun x _ hx => ?_⟩⟩
  · have h1 := h X.card (fun i => (X.equivFin.symm i).1) (Subtype.val_injective.comp X.equivFin.symm.injective)
    have h2 : range (fun i => (X.equivFin.symm i).1) = (X : Set Plane) := by
      ext z
      constructor
      · rintro ⟨i, rfl⟩; exact (X.equivFin.symm i).2
      · exact fun hz => ⟨X.equivFin ⟨z, hz⟩, by simp⟩
    have h3 : Gen.excess m n (fun i => (X.equivFin.symm i).1) = HF m n (Subtype.val : X → Plane) - X.card * Gen.e m n := by
      unfold Gen.excess
      rw [← HF_energy hn hm, ← HF_comp m n X.equivFin.symm (Subtype.val : X → Plane)]; rfl
    rw [h2, h3] at h1
    exact h1
  · obtain ⟨e, he⟩ := im_equiv hx
    have h1 : HF m n (Subtype.val : im x → Plane) = Gen.energy m n x := by
      rw [← HF_energy hn hm, ← HF_comp m n e, ← he]
    have h2 : Gen.latEnergy m n (Gen.spacing m n) = Gen.e m n := rfl
    change HF m n (Subtype.val : im x → Plane) - (im x).card * Gen.e m n - ε * N ≤ _
    rw [h1, card_im hx, Fintype.card_fin, h2]
    have : 0 ≤ ε * N := by positivity
    linarith

/-- High density. -/
lemma compl_high (hℓa : ℓ ≤ Gen.spacing m n) {ρ k : ℝ} (hρ : 0 < ρ) (hk : 0 < k) (hρℓ : √3 / 2 * ℓ ^ 2 = 1 / ρ) :
    ∃ (P : SPair m n ℓ) (c₀ : ℝ), 0 < c₀ ∧ Compl P c₀ ρ k := by
  classical
  obtain ⟨P, -, c₀, hc₀, hP⟩ := exists_good hn hm hℓ hℓa
  refine ⟨P, c₀, hc₀, fun ε hε => ?_⟩
  obtain ⟨C, hC, h1⟩ := HB_sites_ge hn hm hℓ
  obtain ⟨C₂, r, hC₂, hr, h2⟩ := bdS_le hn hℓ (ε := ε / (4 * (C + 1))) (by positivity)
  obtain ⟨K, hK, h3⟩ := sites_near hℓ
  obtain ⟨K', hK', h4⟩ := bdr_near hℓ hr
  have hω : 0 < √3 / 2 * ℓ ^ 2 := by positivity
  -- the total error
  set M : ℝ := 6 * (k + 1) with hM
  have hM0 : 0 < M := by positivity
  filter_upwards [eventually_ge_atTop 1, sqrt_small (|P.cst| / 2 * (K * M * ρ) + C * C₂ * (K' * M)) (half_pos hε),
    sqrt_small (K * M * ρ) one_pos] with N hN e1 e2 Λ hΛ
  obtain ⟨J, hJ, hR⟩ := hard_rim hρ hk.le hN hΛ
  obtain ⟨S, hS⟩ := exists_sites_near hℓ hΛ.compact.isBounded
  have hs0 : (0 : ℝ) ≤ √N := Real.sqrt_nonneg _
  have f1 : |(S.card : ℝ) - N| ≤ K * M * ρ * √N := by
    have g1 := h3 Λ J hR hΛ.compact S hS
    rw [hΛ.area, ENNReal.toReal_ofReal (by positivity), hρℓ] at g1
    have g2 : (S.card : ℝ) * (1 / ρ) - N / ρ = (S.card - N) / ρ := by ring
    rw [g2, abs_div, abs_of_pos hρ, div_le_iff₀ hρ] at g1
    calc _ ≤ K * J.card * ρ := g1
      _ ≤ K * (M * √N) * ρ := by gcongr
      _ = _ := by ring
  have f2 : ((bdr ℓ r S).card : ℝ) ≤ K' * M * √N := by
    calc _ ≤ K' * J.card := h4 Λ J hR S hS
      _ ≤ K' * (M * √N) := by gcongr
      _ = _ := by ring
  have f3 : (S.card : ℝ) ≤ 2 * N := by
    have := (abs_le.mp f1).2
    linarith
  have hfr : ∀ p : Site, p ∉ S → triPoint ℓ p ∉ Λ := fun p hp h =>
    hp ((hS p).mpr ⟨_, h, by rw [sub_self, norm_zero]; exact zero_le_one⟩)
  have hinj : ∀ {κ : Type} {x : κ → Plane}, Function.Injective x → (∀ i, x i ∈ Λ) →
      Function.Injective (Sum.elim x fun p : {p : Site // p ∉ S} => triPoint ℓ p.1) := fun hx hxΛ =>
    hx.sumElim (fun p q h => Subtype.ext (triPoint_injective hℓ h)) fun i p h => hfr p.1 p.2 (h ▸ hxΛ i)
  refine ⟨fun X => P.dB S (Subtype.val : X → Plane), fun X hX => ⟨SPair.frY ℓ S (Subtype.val : X → Plane), ?_,
    hP S _ (hinj Subtype.val_injective fun i => hX i.2)⟩, fun x hxΛ hx => ?_⟩
  · ext z
    unfold SPair.frY
    rw [Set.Sum.elim_range]
    constructor
    · rintro ⟨⟨i, rfl⟩ | ⟨p, rfl⟩, h2⟩
      · exact i.2
      · exact absurd h2 (hfr p.1 p.2)
    · exact fun hz => ⟨Or.inl ⟨⟨z, hz⟩, rfl⟩, hX hz⟩
  · change P.dB S (Subtype.val : im x → Plane) - ε * N ≤ _
    rw [dB_val S P hx, ← HF_energy hn hm]
    have g1 : HB m n ℓ S x ≤ HF m n x := by
      unfold HB HF
      have : ∑ i, ∑' p : {p : Site // p ∉ S}, Gen.V m n ‖x i - triPoint ℓ p.1‖ ≤ 0 :=
        Finset.sum_nonpos fun i _ => tsum_nonpos fun p => V_nonpos hn hm (by
          by_contra hlt
          push Not at hlt
          exact p.2 ((hS p.1).mpr ⟨x i, hxΛ i, by rw [norm_sub_rev]; exact hlt.le⟩))
      linarith
    have g2 := h1 S
    have g3 : C * bdS n ℓ S ≤ ε / 2 * N + C * C₂ * (K' * M) * √N := by
      have g4 := mul_le_mul_of_nonneg_left (h2 S) hC
      have g5 : C * (ε / (4 * (C + 1))) ≤ ε / 4 := by
        rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) (by norm_num)]
        nlinarith
      calc _ ≤ C * (ε / (4 * (C + 1)) * S.card + C₂ * (bdr ℓ r S).card) := g4
        _ = C * (ε / (4 * (C + 1))) * S.card + C * C₂ * (bdr ℓ r S).card := by ring
        _ ≤ ε / 4 * (2 * N) + C * C₂ * (K' * M * √N) := by gcongr
        _ = _ := by ring
    have g6 : P.cst / 2 * (S.card - N) ≤ |P.cst| / 2 * (K * M * ρ * √N) := by
      refine (le_abs_self _).trans ?_
      rw [abs_mul, abs_div, abs_two]
      exact mul_le_mul_of_nonneg_left f1 (by positivity)
    have g7 : siteSum m n ℓ / 2 = Gen.latEnergy m n ℓ := by unfold siteSum Gen.latEnergy; ring
    unfold SPair.dB
    rw [Fintype.card_fin, add_div, g7]
    linarith

/-- The upper bound for the partition function. -/
theorem hard_LZ_le {P : SPair m n ℓ} {c₀ ρ k : ℝ} (hc₀ : 0 < c₀) (hρ : 0 < ρ) (hk : 0 < k) (hP : Compl P c₀ ρ k) {η : ℝ} (hη : 0 < η) :
    ∃ b₁ : ℝ, 1 ≤ b₁ ∧ ∀ b, b₁ ≤ b → ∀ᶠ N : ℕ in atTop, ∀ Λ : Set Plane, HardBox ρ k N Λ →
      LZ Λ (N := N) (Gen.energy m n) (N * Gen.latEnergy m n ℓ) (b ^ 60) + N * (60 * Real.log b) + N * thL m n ℓ ≤ η * N := by
  obtain ⟨b₁, hb₁, h⟩ := SPair.upper_cfg P hn hm hℓ (η := η / 3 * ρ) (K₀ := 0) hc₀ (by positivity)
  refine ⟨b₁, by linarith, fun b hb => ?_⟩
  have hb0 : 0 < b := by linarith
  have hlb : 0 ≤ Real.log b := Real.log_nonneg (by linarith)
  have hβ : 0 < b ^ 60 := pow_pos hb0 60
  obtain ⟨W, hW⟩ : ∃ W, W = b ^ 60 := ⟨_, rfl⟩
  have hW0 : 0 < W := by rw [hW]; exact hβ
  obtain ⟨L, hL⟩ : ∃ L : ℝ, L = 62 * (⌈2 * b ^ 2 / ℓ⌉₊ : ℝ) ^ 2 * Real.log b := ⟨_, rfl⟩
  have hL0 : 0 ≤ L := by rw [hL]; positivity
  obtain ⟨Q, hQ⟩ : ∃ Q : ℕ, Q = (⌈2 * (3 / 2 * b ^ 2 + 1) / b ^ 2⌉₊ + 2) ^ 2 := ⟨_, rfl⟩
  filter_upwards [eventually_ge_atTop 1, hP (η / (3 * W)) (by positivity), sqrt_small (L * (6 * (k + 1) * Q)) (show 0 < η / 3 by positivity)]
    with N hN h1 h2 Λ hΛ
  obtain ⟨δ, h3, h4⟩ := h1 Λ hΛ
  have h5 := h b hb 0 (by simp) Λ hΛ.compact.isBounded hΛ.compact.isClosed.measurableSet δ h3
  have h6 := LZ_le_of_cI' (hard_ens hn hm hρ hN hΛ (N * Gen.latEnergy m n ℓ)) hb0 h4 h5
  obtain ⟨J, hJ, hR⟩ := hard_rim hρ hk.le hN hΛ
  have h7 : (bsq Λ (b ^ 2) : ℝ) ≤ 6 * (k + 1) * √N * Q := by
    have g1 : (bsq Λ (b ^ 2) : ℝ) ≤ J.card * Q := by rw [hQ]; exact_mod_cast bsq_rim (pow_pos hb0 2) Λ J hR
    exact g1.trans (mul_le_mul_of_nonneg_right hJ (Nat.cast_nonneg _))
  have h8 : (volume Λ).toReal * (rhoL ℓ * max 0 0 + η / 3 * ρ) = η / 3 * N := by
    rw [hΛ.area, ENNReal.toReal_ofReal (by positivity), max_self, mul_zero, zero_add]
    field_simp
  have h9 : b ^ 60 * (η / (3 * W) * N) = η / 3 * N := by rw [← hW]; field_simp
  have h10 : L * bsq Λ (b ^ 2) ≤ η / 3 * N := by
    refine (mul_le_mul_of_nonneg_left h7 hL0).trans (le_trans (le_of_eq ?_) h2)
    ring
  rw [h8, h9, ← hL] at h6
  linarith

end

end LJ.Low