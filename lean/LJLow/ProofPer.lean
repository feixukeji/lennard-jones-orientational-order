import LJLow.TorusB
import LJLow.TorusL
import LJLow.Rep
import LJLow.ProofFrozen

/-!
# Periodic boundary conditions

Proof of `PeriodicEquipartition` in `LJLow/StatementThermo.lean`.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace LJ.Low

open LJ LowStatement

/-- From integrals over finite configurations to the partition function with `N` particles. -/
lemma LZ_le_of_cI {N : ℕ} {Λ D : Set Plane} {U : (Fin N → Plane) → ℝ} {c b θ B : ℝ} {δ : Finset Plane → ℝ} (hE : Ens Λ U c)
    (hb : 0 < b) (hD : MeasurableSet D)
    (hΛ : ∫⁻ x in confs Λ N, ENNReal.ofReal (Real.exp (-b ^ 60 * (U x - c))) ≤
      ∫⁻ x in confs D N, ENNReal.ofReal (Real.exp (-b ^ 60 * (U x - c))))
    (hδ : ∀ x : Fin N → Plane, (∀ i, x i ∈ D) → Function.Injective x → U x - c = δ (im x))
    (h : cI D (fun X => ENNReal.ofReal ((b ^ 60 * Real.exp (θ + 0)) ^ X.card) * ENNReal.ofReal (Real.exp (-(b ^ 60 * δ X)))) ≤
      ENNReal.ofReal (Real.exp B)) :
    LZ Λ U c (b ^ 60) + N * (60 * Real.log b) + N * θ ≤ B := by
  have h2 : ENNReal.ofReal (Real.exp (N * (60 * Real.log b + θ))) * ((N.factorial : ℝ≥0∞)⁻¹ *
      ∫⁻ x in confs Λ N, ENNReal.ofReal (Real.exp (-b ^ 60 * (U x - c)))) ≤ ENNReal.ofReal (Real.exp B) := by
    refine le_trans ?_ h
    unfold cI
    refine le_trans ?_ (ENNReal.le_tsum N)
    rw [mul_left_comm]
    refine mul_le_mul_right ?_ _
    refine le_trans (mul_le_mul_right hΛ _) ?_
    unfold cT
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_mono_ae ?_
    filter_upwards [ae_restrict_of_ae ae_injective, ae_restrict_mem (measurableSet_pi hD)] with x hx hxD
    rw [card_im hx, Fintype.card_fin, ← hδ x hxD hx]
    refine mul_le_mul' (le_of_eq ?_) (le_of_eq ?_)
    · congr 1
      have e : b ^ 60 = Real.exp (60 * Real.log b) := by
        rw [show 60 * Real.log b = ((60 : ℕ) : ℝ) * Real.log b by norm_num, Real.exp_nat_mul, Real.exp_log hb]
      rw [e, add_zero, ← Real.exp_add, ← Real.exp_nat_mul]
    · rw [neg_mul]
  have h3 : (N.factorial : ℝ≥0∞)⁻¹ * ∫⁻ x in confs Λ N, ENNReal.ofReal (Real.exp (-b ^ 60 * (U x - c))) ≤
        ENNReal.ofReal (Real.exp (B - N * (60 * Real.log b + θ))) := by
    refine (ENNReal.mul_le_mul_iff_right (a := ENNReal.ofReal (Real.exp (N * (60 * Real.log b + θ))))
      (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne' ENNReal.ofReal_ne_top).mp (h2.trans (le_of_eq ?_))
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
    congr 2; ring
  have := hE.LZ_le (pow_pos hb 60).le h3
  linarith

section
variable {m n ℓ : ℝ} (hn : 2 < n) (hm : n < m) (hℓ : 0 < ℓ)

/-- The excess of a periodic configuration. -/
noncomputable def dG (P : SPair m n ℓ) (Γ : AddSubgroup Site) (S : Finset Site) {κ : Type*} [Fintype κ] (x : κ → Plane) : ℝ :=
  torusEnergy m n ℓ Γ x - torusEnergy m n ℓ Γ (sites ℓ S) - (siteSum m n ℓ + P.cst) / 2 * ((Fintype.card κ : ℝ) - S.card)

include hℓ in
lemma fundD_eq {Γ : AddSubgroup Site} {S : Finset Site} (hS : Reps Γ S) {x y : Plane} (hx : x ∈ fundD ℓ S) (hy : y ∈ fundD ℓ S)
    {p q : Site} (hp : p ∈ Γ) (hq : q ∈ Γ) (h : x + triPoint ℓ p = y + triPoint ℓ q) : p = q ∧ x = y := by
  obtain ⟨r, -, hr⟩ := fundD_unique hℓ S hS y
  have h1 := hr 0 ⟨Γ.zero_mem, by rw [triPoint_zero', add_zero]; exact hy⟩
  have h2 := hr (q - p) ⟨Γ.sub_mem hq hp, by
    rw [triPoint_sub', show y + (triPoint ℓ q - triPoint ℓ p) = y + triPoint ℓ q - triPoint ℓ p by abel, ← h, add_sub_cancel_right]
    exact hx⟩
  have h3 : q = p := sub_eq_zero.mp (h2.trans h1.symm)
  subst h3
  exact ⟨rfl, add_right_cancel h⟩

include hℓ in
/-- A small vector outside a countable set. -/
lemma exists_generic (A : Finset Plane) : ∃ τ : Plane, ‖τ‖ ≤ ℓ / 4 ∧ ∀ x ∈ A, ∀ p : Site, x - τ ≠ triPoint ℓ p := by
  have hc : (⋃ x ∈ A, range fun p : Site => x - triPoint ℓ p).Countable :=
    A.countable_toSet.biUnion fun x _ => countable_range _
  have h0 : volume (⋃ x ∈ A, range fun p : Site => x - triPoint ℓ p) = 0 := hc.measure_zero _
  have h1 : 0 < volume (Metric.closedBall (0 : Plane) (ℓ / 4)) := Metric.measure_closedBall_pos _ _ (by positivity)
  obtain ⟨τ, hτ, hτ'⟩ : ∃ τ ∈ Metric.closedBall (0 : Plane) (ℓ / 4), τ ∉ ⋃ x ∈ A, range fun p : Site => x - triPoint ℓ p := by
    by_contra hcon
    push Not at hcon
    exact absurd (measure_mono_null (fun τ hτ => hcon τ hτ) h0) h1.ne'
  refine ⟨τ, mem_closedBall_zero_iff.mp hτ, fun x hx p h => hτ' (mem_iUnion₂.mpr ⟨x, hx, p, ?_⟩)⟩
  change x - triPoint ℓ p = τ
  rw [← h]; exact sub_sub_cancel _ _

include hn hm hℓ in
/-- Periodic configurations as limits of finite ones: the blocks. -/
theorem torus_seq {P : SPair m n ℓ} {c₀ : ℝ} (hP : ∀ (Λ : Finset (ℤ × ℤ)) {ι : Type} [Fintype ι] (x : ι → Plane),
      Function.Injective (Sum.elim x fun p : {p : ℤ × ℤ // p ∉ Λ} => triPoint ℓ p.1) →
      IsCfg P c₀ (SPair.frY ℓ Λ x) (P.dB Λ x)) {Γ : AddSubgroup Site} (hΓ : Γ.index ≠ 0) {S : Finset Site} (hS : Reps Γ S)
    (X : Finset Plane) (hX : (X : Set Plane) ⊆ fundD ℓ S) :
    ∃ (φ : Site ≃+ Γ) (τ : Plane) (Y : ℕ → Set Plane) (d : ℕ → ℝ), (∀ k, IsCfg P c₀ (Y k) (d k)) ∧
      (∀ k, ∀ z ∈ box0 k, ∀ y ∈ fundD ℓ S, (y + (triPoint ℓ (φ z).1 - τ) ∈ Y k ↔ y ∈ X)) ∧
      Tendsto (fun k => d k / (k : ℝ) ^ 2) atTop (𝓝 (dG P Γ S (Subtype.val : X → Plane))) := by
  classical
  obtain ⟨φ⟩ := exists_iso Γ hΓ
  obtain ⟨τ, hτ, hτX⟩ := exists_generic hℓ X
  set x : ∀ k : ℕ, X × box0 k → Plane := fun k => blkX φ ℓ (Subtype.val : X → Plane) τ k with hx
  have hxe : ∀ k q, x k q = q.1.1 + triPoint ℓ (φ q.2.1).1 - τ := fun k q => rfl
  refine ⟨φ, τ, fun k => SPair.frY ℓ (blkS φ S k) (x k), fun k => P.dB (blkS φ S k) (x k), fun k => hP _ _ ?_,
    fun k z hz y hy => ?_, ?_⟩
  · refine Function.Injective.sumElim ?_ (fun p q h => Subtype.ext (triPoint_injective hℓ h)) ?_
    · rintro ⟨i, z⟩ ⟨j, w⟩ h
      have h1 : i.1 + triPoint ℓ (φ z.1).1 = j.1 + triPoint ℓ (φ w.1).1 := sub_left_injective h
      obtain ⟨h2, h3⟩ := fundD_eq hℓ hS (hX i.2) (hX j.2) (φ z.1).2 (φ w.1).2 h1
      exact Prod.ext (Subtype.ext h3) (Subtype.ext (φ.injective (Subtype.ext h2)))
    · rintro ⟨i, z⟩ p h
      refine hτX i.1 i.2 (p.1 - (φ z.1).1) ?_
      rw [triPoint_sub', ← h, hxe]; abel
  · change y + (triPoint ℓ (φ z).1 - τ) ∈ range (Sum.elim (x k) fun p : {p : Site // p ∉ blkS φ S k} => triPoint ℓ p.1) ↔ y ∈ X
    rw [Set.Sum.elim_range]
    constructor
    · rintro (⟨⟨i, w⟩, h⟩ | ⟨p, h⟩)
      · have h1 : i.1 + triPoint ℓ (φ w.1).1 = y + triPoint ℓ (φ z).1 := by
          have h2 : i.1 + triPoint ℓ (φ w.1).1 - τ = y + (triPoint ℓ (φ z).1 - τ) := h
          rw [← add_sub_assoc] at h2
          exact sub_left_injective h2
        rw [← (fundD_eq hℓ hS (hX i.2) hy (φ w.1).2 (φ z).2 h1).2]; exact i.2
      · exfalso
        have h1 : y = triPoint ℓ (p.1 - (φ z).1) + τ := by
          have h2 : triPoint ℓ p.1 = y + (triPoint ℓ (φ z).1 - τ) := h
          rw [triPoint_sub', h2]; abel
        rw [h1] at hy
        have h2 := site_fundD hℓ S hτ hy
        refine p.2 ?_
        have h3 := (mem_blkS φ hS (K := k) ⟨_, h2⟩ z).mpr hz
        rwa [sub_add_cancel] at h3
    · intro hyX
      refine Or.inl ⟨(⟨y, hyX⟩, ⟨z, hz⟩), ?_⟩
      rw [hxe]; exact add_sub_assoc _ _ _
  · have l1 := HB_blk φ hS hn hm hℓ (Subtype.val : X → Plane) τ
    have l2 := HB_blk_sites φ hS hn hm hℓ
    have l3 := (l1.sub l2).sub_const ((siteSum m n ℓ + P.cst) / 2 * ((X.card : ℝ) - S.card))
    unfold dG
    rw [Fintype.card_coe]
    refine l3.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with k hk
    have hk' : (k : ℝ) ≠ 0 := by exact_mod_cast hk.ne'
    unfold SPair.dB
    rw [Fintype.card_prod, Fintype.card_coe, Fintype.card_coe, card_box0, card_blkS φ hS]
    push_cast
    field_simp
    ring

include hn hm hℓ in
/-- Periodic configurations as limits of finite ones. -/
theorem torus_hasRep {P : SPair m n ℓ} {c₀ : ℝ} (hP : ∀ (Λ : Finset (ℤ × ℤ)) {ι : Type} [Fintype ι] (x : ι → Plane),
      Function.Injective (Sum.elim x fun p : {p : ℤ × ℤ // p ∉ Λ} => triPoint ℓ p.1) →
      IsCfg P c₀ (SPair.frY ℓ Λ x) (P.dB Λ x)) {Γ : AddSubgroup Site} (hΓ : Γ.index ≠ 0) {S : Finset Site} (hS : Reps Γ S)
    (X : Finset Plane) (hX : (X : Set Plane) ⊆ fundD ℓ S) :
    P.HasRep c₀ (fundD ℓ S) X (dG P Γ S (Subtype.val : X → Plane)) := by
  classical
  obtain ⟨φ, τ, Y, d, h1, h2, h3⟩ := torus_seq hn hm hℓ hP hΓ hS X hX
  have hinjT : Function.Injective fun z : Site => triPoint ℓ (φ z).1 - τ := fun z w h =>
    φ.injective (Subtype.ext (triPoint_injective hℓ (sub_left_injective h)))
  have hTc : ∀ k : ℕ, ((box0 k).image fun z => triPoint ℓ (φ z).1 - τ).card = k ^ 2 := fun k => by
    rw [Finset.card_image_of_injective _ hinjT, card_box0]
  refine ⟨fun k => (box0 k).image fun z => triPoint ℓ (φ z).1 - τ, Y, d, h1, fun k => ?_, fun k t ht y hy => ?_, ?_, ?_⟩
  · intro s hs t ht hst y hy y' hy' h
    obtain ⟨z, -, rfl⟩ := Finset.mem_image.mp hs
    obtain ⟨w, -, rfl⟩ := Finset.mem_image.mp ht
    rw [← add_sub_assoc, ← add_sub_assoc] at h
    obtain ⟨h2, -⟩ := fundD_eq hℓ hS hy hy' (φ z).2 (φ w).2 (sub_left_injective h)
    exact hst (by rw [h2])
  · obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp ht
    exact h2 k z hz y hy
  · filter_upwards [eventually_gt_atTop 0] with k hk
    rw [hTc]; positivity
  · refine h3.congr fun k => ?_
    rw [hTc]; push_cast; rfl
include hn hm in
/-- The attractive part of the potential. -/
lemma V_ge_dcy : ∃ C : ℝ, 0 ≤ C ∧ ∀ z : Plane, -(C * dcy n z) ≤ Gen.V m n ‖z‖ := by
  have hmn : 0 < m - n := by linarith
  have hn0 : 0 < n := by linarith
  have h2n : (0 : ℝ) < 2 ^ n := by positivity
  have hq : 0 ≤ m / (m - n) := div_nonneg (by linarith) hmn.le
  refine ⟨2 ^ n * (1 + m / (m - n)), by positivity, fun z => ?_⟩
  have hd := dcy_pos n z
  by_cases hz : z = 0
  · rw [hz, V_zero hn hm]; rw [hz] at hd
    have : 0 ≤ 2 ^ n * (1 + m / (m - n)) * dcy n (0 : Plane) := by positivity
    linarith
  have hr : 0 < ‖z‖ := norm_pos_iff.mpr hz
  rcases le_total 1 ‖z‖ with h1 | h1
  · have h3 : ‖z‖ ^ (-n) ≤ 2 ^ n * dcy n z := by
      have h4 : (2 * ‖z‖) ^ (-n) ≤ (1 + ‖z‖) ^ (-n) := Real.rpow_le_rpow_of_nonpos (by linarith) (by linarith) (by linarith)
      rw [Real.mul_rpow (by norm_num) hr.le, Real.rpow_neg (by norm_num), inv_mul_le_iff₀ h2n] at h4
      exact h4
    have h4 : -(m / (m - n) * ‖z‖ ^ (-n)) ≤ Gen.V m n ‖z‖ := by
      have h5 : 0 ≤ ‖z‖ ^ (-m) := Real.rpow_nonneg hr.le _
      have h6 : Gen.V m n ‖z‖ = n / (m - n) * ‖z‖ ^ (-m) - m / (m - n) * ‖z‖ ^ (-n) := by unfold Gen.V; ring
      rw [h6]
      have h7 : 0 ≤ n / (m - n) * ‖z‖ ^ (-m) := by positivity
      linarith
    have h5 := mul_le_mul_of_nonneg_left h3 hq
    have h6 : 0 ≤ 2 ^ n * dcy n z := by positivity
    nlinarith
  · have h3 : -1 ≤ Gen.V m n ‖z‖ := by
      by_cases h4 : ‖z‖ = 1
      · have : Gen.V m n 1 = -1 := by unfold Gen.V; simp only [Real.one_rpow, mul_one]; rw [div_eq_iff hmn.ne']; ring
        rw [h4, this]
      · exact (Gen.V_gt hn0 hm hr h4).le
    have h4 : 1 ≤ 2 ^ n * dcy n z := by
      have h5 : (2 : ℝ) ^ (-n) ≤ (1 + ‖z‖) ^ (-n) := Real.rpow_le_rpow_of_nonpos (by linarith) (by linarith) (by linarith)
      rw [Real.rpow_neg (by norm_num), inv_le_iff_one_le_mul₀ h2n, mul_comm] at h5
      exact h5
    have h5 : 0 ≤ m / (m - n) * (2 ^ n * dcy n z) := by positivity
    nlinarith

include hn hm hℓ

lemma torus_lb (Γ : AddSubgroup Site) {ι : Type} [Fintype ι] : ∃ K : ℝ, ∀ x : ι → Plane, -K ≤ torusEnergy m n ℓ Γ x := by
  obtain ⟨C, hC, h⟩ := V_ge_dcy hn hm
  obtain ⟨K, hK, hb⟩ := exists_dcy_bound hℓ hn
  refine ⟨1 / 2 * ∑ _i : ι, ∑ _j : ι, C * K, fun x => ?_⟩
  unfold torusEnergy
  rw [← mul_neg, ← Finset.sum_neg_distrib]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => ?_) (by norm_num)
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_le_sum fun j _ => ?_
  have s1 : Summable fun p : Site => dcy n (x i - x j - triPoint ℓ p) := summable_dcy hℓ hn _
  have h1 : ∑' p : Γ, dcy n (x i - (x j + triPoint ℓ p.1)) ≤ K := by
    refine le_trans ?_ (hb (x i - x j))
    refine Summable.tsum_le_tsum_of_inj Subtype.val Subtype.val_injective (fun _ _ => (dcy_pos _ _).le) (fun p => ?_)
      ((s1.subtype (Γ : Set Site)).congr fun p => ?_) s1
    · rw [sub_add_eq_sub_sub]
    · simp only [Function.comp_apply, sub_add_eq_sub_sub]
  have h2 := mul_le_mul_of_nonneg_left h1 hC
  refine (neg_le_neg h2).trans ?_
  rw [← tsum_mul_left, ← tsum_neg]
  refine Summable.tsum_le_tsum (fun p => h _) ?_ (summable_torus hn hm hℓ Γ (x i) (x j))
  refine (((s1.subtype (Γ : Set Site)).mul_left C).neg).congr fun p => ?_
  simp only [Function.comp_apply, sub_add_eq_sub_sub]

lemma torus_ens {Γ : AddSubgroup Site} (hΓ : Γ.index ≠ 0) {S : Finset Site} (hS : Reps Γ S) {Λ : Set Plane}
    (hΛ : TorusCell ℓ Γ Λ) (c : ℝ) : Ens Λ (N := Γ.index) (torusEnergy m n ℓ Γ) c := by
  have hv := volume_fund hΛ.meas (measurableSet_fundD ℓ S) hΛ.rep (fundD_unique hℓ S hS)
  obtain ⟨K, hK⟩ := torus_lb hn hm hℓ Γ (ι := Fin Γ.index)
  refine ⟨hΛ.meas, ?_, ?_, measurable_torus hn hm hℓ Γ, c + K, ae_of_all _ fun x => by linarith [hK x]⟩
  · rw [hv]; exact (fundD_bounded hℓ S).measure_lt_top.ne
  · rw [hv]
    obtain ⟨s, hs⟩ : S.Nonempty := Finset.card_pos.mp (by rw [card_reps hS]; omega)
    have h1 : 0 < volume (Metric.closedBall (triPoint ℓ s) (ℓ / 4)) := Metric.measure_closedBall_pos _ _ (by positivity)
    refine (h1.trans_le (measure_mono fun x hx => ?_)).ne'
    have := fundD_near hℓ S hs (u := x - triPoint ℓ s) (mem_closedBall_iff_norm.mp hx)
    rwa [add_sub_cancel] at this

omit hn hm hℓ in
/-- The integral over any cell of the torus. -/
lemma torus_int {Γ : AddSubgroup Site} {D D' : Set Plane} (hD : TorusCell ℓ Γ D) (hD' : TorusCell ℓ Γ D') (N : ℕ) (β c : ℝ) :
    ∫⁻ x in confs D N, ENNReal.ofReal (Real.exp (-β * (torusEnergy m n ℓ Γ x - c))) =
      ∫⁻ x in confs D' N, ENNReal.ofReal (Real.exp (-β * (torusEnergy m n ℓ Γ x - c))) :=
  lint_fund hD.meas hD'.meas hD.rep hD'.rep fun γ x => by rw [torus_shift]

/-- The upper bound for the partition function. -/
theorem torus_LZ_le (hℓa : ℓ ≤ Gen.spacing m n) {η : ℝ} (hη : 0 < η) : ∃ b₁ : ℝ, 1 ≤ b₁ ∧ ∀ b, b₁ ≤ b → ∃ r C : ℝ,
    0 ≤ r ∧ 0 ≤ C ∧ ∀ Γ : AddSubgroup Site, Γ.index ≠ 0 → ∀ S : Finset Site, Reps Γ S → ∀ Λ : Set Plane, TorusCell ℓ Γ Λ →
      LZ Λ (N := Γ.index) (torusEnergy m n ℓ Γ) (Γ.index * Gen.latEnergy m n ℓ) (b ^ 60) + Γ.index * (60 * Real.log b) +
        Γ.index * thL m n ℓ ≤ η * Γ.index + C * (bdr ℓ r S).card := by
  obtain ⟨P, -, c₀, hc₀, hP⟩ := exists_good hn hm hℓ hℓa
  set v := (volume (Metric.closedBall (0 : Plane) ℓ)).toReal with hv
  have hv0 : 0 ≤ v := ENNReal.toReal_nonneg
  obtain ⟨b₁, hb₁, h⟩ := SPair.upper_rep P hn hm hℓ (η := η / (v + 1)) (K₀ := 0) hc₀ (by positivity)
  refine ⟨b₁, by linarith, fun b hb => ?_⟩
  have hb0 : 0 < b := by linarith
  have hb1 : 1 ≤ b := by linarith
  have hlb : 0 ≤ Real.log b := Real.log_nonneg hb1
  refine ⟨2 * ℓ + 3 / 2 * b ^ 2, 62 * ⌈2 * b ^ 2 / ℓ⌉₊ ^ 2 * Real.log b * (⌈2 * ℓ / b ^ 2⌉₊ + 2) ^ 2, by positivity, by positivity,
    fun Γ hΓ S hS Λ hΛ => ?_⟩
  have hE := torus_ens hn hm hℓ hΓ hS hΛ (Γ.index * Gen.latEnergy m n ℓ)
  have hDc : TorusCell ℓ Γ (fundD ℓ S) := ⟨measurableSet_fundD ℓ S, fundD_unique hℓ S hS⟩
  have h1 := h b hb 0 (by simp) (fundD ℓ S) (fundD_bounded hℓ S) (measurableSet_fundD ℓ S)
    (fun X => dG P Γ S (Subtype.val : X → Plane)) fun X hX => torus_hasRep hn hm hℓ hP hΓ hS X hX
  have h4 := LZ_le_of_cI hE hb0 (measurableSet_fundD ℓ S) (torus_int hΛ hDc _ _ _).le (fun x _ hx => by
      have hb : Function.Bijective (fun i : Fin Γ.index => (⟨x i, mem_im.mpr ⟨i, rfl⟩⟩ : im x)) := by
        refine ⟨fun i j h => hx (congrArg Subtype.val h), fun z => ?_⟩
        obtain ⟨i, hi⟩ := mem_im.mp z.2
        exact ⟨i, Subtype.ext hi⟩
      have h5 := torus_comp (m := m) (n := n) (ℓ := ℓ) Γ (Equiv.ofBijective _ hb) (Subtype.val : im x → Plane)
      unfold dG
      rw [← h5, Fintype.card_coe, card_im hx, Fintype.card_fin, card_reps hS, sub_self, mul_zero, sub_zero,
        torus_sites hn hm hℓ hS]
      rfl) h1
  have hN := card_reps hS
  have h5 : (volume (fundD ℓ S)).toReal ≤ Γ.index * v := by
    rw [← hN]; exact ENNReal.toReal_le_of_le_ofReal (by positivity) (volume_fundD hℓ S)
  have h6 : (bsq (fundD ℓ S) (b ^ 2) : ℝ) ≤ (bdr ℓ (2 * ℓ + 3 / 2 * b ^ 2) S).card * (⌈2 * ℓ / b ^ 2⌉₊ + 2) ^ 2 := by
    exact_mod_cast bsq_fundD hℓ S (pow_pos hb0 2)
  have h7 : (volume (fundD ℓ S)).toReal * (rhoL ℓ * max 0 0 + η / (v + 1)) ≤ η * Γ.index := by
    rw [max_self, mul_zero, zero_add]
    calc (volume (fundD ℓ S)).toReal * (η / (v + 1)) ≤ Γ.index * v * (η / (v + 1)) := by gcongr
      _ = η * Γ.index * (v / (v + 1)) := by ring
      _ ≤ η * Γ.index * 1 := by
          refine mul_le_mul_of_nonneg_left ((div_le_one (by positivity)).mpr (by linarith)) (by positivity)
      _ = _ := mul_one _
  have h8 := mul_le_mul_of_nonneg_left h6
    (show 0 ≤ 62 * (⌈2 * b ^ 2 / ℓ⌉₊ : ℝ) ^ 2 * Real.log b by positivity)
  linarith

/-- The integral over small displacements. -/
theorem torus_lower (P : SPair m n ℓ) {η : ℝ} (hη : 0 < η) : ∃ b₁ : ℝ, 1 ≤ b₁ ∧ ∀ b, b₁ ≤ b → ∃ r C : ℝ, 0 ≤ r ∧ 0 ≤ C ∧
    ∀ (Γ : AddSubgroup Site) (S : Finset Site), Reps Γ S →
    ENNReal.ofReal (Real.exp (-(S.card * (60 * Real.log b + (thL m n ℓ + η))) - C * (bdr ℓ r S).card)) ≤
      ∫⁻ u in {u : S → Plane | ∀ i, u i ∈ Dr ((b ^ 23)⁻¹)}, ENNReal.ofReal (Real.exp (-b ^ 60 *
        (torusEnergy m n ℓ Γ (sites ℓ S + u) - torusEnergy m n ℓ Γ (sites ℓ S)))) := by
  classical
  obtain ⟨C, r, b₁, hC, hr, hb₁, h⟩ := lower_of_second P hn hm hℓ (half_pos hη)
  obtain ⟨C₁, hC₁, h1⟩ := torus_second hn hm hℓ
  refine ⟨b₁ + 16 / ℓ + 4 * C₁ / η, by
    have : 0 ≤ 16 / ℓ + 4 * C₁ / η := by positivity
    linarith, fun b hb => ?_⟩
  have e1 : 0 < 16 / ℓ := by positivity
  have e2 : 0 ≤ 4 * C₁ / η := by positivity
  have hb1 : 1 ≤ b := by linarith
  have hb0 : 0 < b := by linarith
  set ω := (b ^ 23)⁻¹ with hωd
  have hω0 : 0 < ω := by positivity
  have hω : ω ≤ ℓ / 16 := by
    have h2 : 16 / ℓ ≤ b ^ 23 := by
      have : b ≤ b ^ 23 := le_self_pow₀ hb1 (by norm_num)
      linarith
    calc (b ^ 23)⁻¹ ≤ (16 / ℓ)⁻¹ := inv_anti₀ e1 h2
      _ = ℓ / 16 := inv_div _ _
  obtain ⟨W, hW⟩ : ∃ W, W = b ^ 60 * ω ^ 2 := ⟨_, rfl⟩
  have hW0 : 0 < W := by rw [hW]; exact mul_pos (pow_pos hb0 60) (pow_pos hω0 2)
  obtain ⟨C₂, r₂, hC₂, hr₂, h2⟩ := bdS_le hn hℓ (ε := η / (8 * W * (C₁ + 1))) (by positivity)
  refine ⟨max r r₂, C + W / 2 * C₁ * C₂, hr.trans (le_max_left _ _), by positivity, fun Γ A hA => ?_⟩
  have h4 := h b (by linarith) A (fun u => torusEnergy m n ℓ Γ (sites ℓ A + u) - torusEnergy m n ℓ Γ (sites ℓ A))
    (C₁ * A.card * ω ^ 3 + C₁ * ω ^ 2 * bdS n ℓ A)
    (((measurable_torus hn hm hℓ Γ).comp (measurable_const_add _)).sub_const _) fun u hu => by
      have h5 := h1 Γ A hA u _ hu hω
      rw [← sub_eq_add_neg (sites ℓ A) u]
      linarith
  refine le_trans (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_)) h4
  have hAc : (0 : ℝ) ≤ A.card := Nat.cast_nonneg _
  have c1 : (bdr ℓ r A).card ≤ ((bdr ℓ (max r r₂) A).card : ℝ) := by exact_mod_cast bdr_mono ℓ (le_max_left _ _) A
  have c2 : (bdr ℓ r₂ A).card ≤ ((bdr ℓ (max r r₂) A).card : ℝ) := by exact_mod_cast bdr_mono ℓ (le_max_right _ _) A
  have h5 : b ^ 60 / 2 * (C₁ * A.card * ω ^ 3) ≤ A.card * (η / 8) := by
    have h4 : 4 * C₁ * b⁻¹ ≤ η := by
      have : 4 * C₁ / η ≤ b := by linarith
      rw [div_le_iff₀ hη] at this
      rw [← div_eq_mul_inv, div_le_iff₀ hb0]; linarith
    calc _ = C₁ * A.card / 2 * (b ^ 60 * ((b ^ 23)⁻¹) ^ 3) := by rw [← hωd]; ring
      _ ≤ C₁ * A.card / 2 * b⁻¹ := mul_le_mul_of_nonneg_left (pow_omega hb1) (by positivity)
      _ = A.card / 8 * (4 * C₁ * b⁻¹) := by ring
      _ ≤ A.card / 8 * η := by gcongr
      _ = _ := by ring
  have h7 : b ^ 60 / 2 * (C₁ * ω ^ 2 * bdS n ℓ A) ≤ A.card * (η / 8) + W / 2 * C₁ * C₂ * (bdr ℓ (max r r₂) A).card := by
    calc _ = W / 2 * C₁ * bdS n ℓ A := by rw [hW]; ring
      _ ≤ W / 2 * C₁ * (η / (8 * W * (C₁ + 1)) * A.card + C₂ * (bdr ℓ (max r r₂) A).card) := by
          refine mul_le_mul_of_nonneg_left ((h2 A).trans ?_) (by positivity)
          gcongr
      _ = W / 2 * C₁ * (η / (8 * W * (C₁ + 1))) * A.card + W / 2 * C₁ * C₂ * (bdr ℓ (max r r₂) A).card := by ring
      _ ≤ _ := by
          refine add_le_add ?_ le_rfl
          rw [mul_comm]
          refine mul_le_mul_of_nonneg_left ?_ hAc
          have : W / 2 * C₁ * (η / (8 * W * (C₁ + 1))) = η / 16 * (C₁ / (C₁ + 1)) := by field_simp; ring
          rw [this]
          have h8 : C₁ / (C₁ + 1) ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
          nlinarith
  have h8 := mul_le_mul_of_nonneg_left c1 hC
  have h9 : 0 ≤ A.card * η := mul_nonneg hAc hη.le
  linarith

/-- The lower bound for the partition function. -/
theorem le_torus_LZ (P : SPair m n ℓ) {η : ℝ} (hη : 0 < η) : ∃ b₁ : ℝ, 1 ≤ b₁ ∧ ∀ b, b₁ ≤ b → ∃ r C : ℝ,
    0 ≤ r ∧ 0 ≤ C ∧ ∀ Γ : AddSubgroup Site, Γ.index ≠ 0 → ∀ S : Finset Site, Reps Γ S → ∀ Λ : Set Plane, TorusCell ℓ Γ Λ →
      -(η * Γ.index + C * (bdr ℓ r S).card) ≤
        LZ Λ (N := Γ.index) (torusEnergy m n ℓ Γ) (Γ.index * Gen.latEnergy m n ℓ) (b ^ 60) + Γ.index * (60 * Real.log b) +
          Γ.index * thL m n ℓ := by
  classical
  obtain ⟨b₁, hb₁, h⟩ := torus_lower hn hm hℓ P hη
  have e1 : 0 < 4 / ℓ := by positivity
  refine ⟨b₁ + 4 / ℓ, by linarith, fun b hb => ?_⟩
  obtain ⟨r, C, hr, hC, h1⟩ := h b (by linarith)
  refine ⟨r, C, hr, hC, fun Γ hΓ S hS Λ hΛ => ?_⟩
  have hb1 : 1 ≤ b := by linarith
  have hb0 : 0 < b := by linarith
  have hω : (b ^ 23)⁻¹ ≤ ℓ / 4 := by
    have h2 : 4 / ℓ ≤ b ^ 23 := by
      have : b ≤ b ^ 23 := le_self_pow₀ hb1 (by norm_num)
      linarith
    calc (b ^ 23)⁻¹ ≤ (4 / ℓ)⁻¹ := inv_anti₀ e1 h2
      _ = ℓ / 4 := inv_div _ _
  set c := Γ.index * Gen.latEnergy m n ℓ with hc
  have hE := torus_ens hn hm hℓ hΓ hS hΛ c
  have hDc : TorusCell ℓ Γ (fundD ℓ S) := ⟨measurableSet_fundD ℓ S, fundD_unique hℓ S hS⟩
  have h2 := cell_lower (D := Dr ((b ^ 23)⁻¹)) (Λ := fundD ℓ S) (measurableSet_Dr _) (y := sites ℓ S) (fun i u hu =>
      fundD_near hℓ S i.2 ((mem_Dr.mp hu).trans hω)) (fun i j hij u hu v hv he => by
      have h3 : triPoint ℓ (i.1 - j.1) = v - u := by
        rw [triPoint_sub']
        have : triPoint ℓ i.1 + u = triPoint ℓ j.1 + v := he
        rw [sub_eq_sub_iff_add_eq_add, this, add_comm]
      have h4 := norm_triPoint_pos hℓ (sub_ne_zero.mpr fun h => hij (Subtype.ext h))
      rw [h3] at h4
      have h5 := (norm_sub_le v u).trans (add_le_add (mem_Dr.mp hv) (mem_Dr.mp hu))
      linarith)
    (g := fun x : S → Plane => ENNReal.ofReal (Real.exp (-b ^ 60 * (torusEnergy m n ℓ Γ x - c))))
    fun σ x => by rw [torus_comp]
  have hcard : Fintype.card S = Fintype.card (Fin Γ.index) := by rw [Fintype.card_coe, Fintype.card_fin, card_reps hS]
  have h3 := lint_equiv (Fintype.equivOfCardEq hcard) (fundD ℓ S)
    (fun x : Fin Γ.index → Plane => ENNReal.ofReal (Real.exp (-b ^ 60 * (torusEnergy m n ℓ Γ x - c))))
  simp only [torus_comp] at h3
  rw [← h3, Fintype.card_coe, card_reps hS] at h2
  have h1' := h1 Γ S hS
  rw [torus_sites hn hm hℓ hS, card_reps hS] at h1'
  have h4 := hE.le_LZ (pow_pos hb0 60).le (B := -(Γ.index * (60 * Real.log b + (thL m n ℓ + η))) - C * (bdr ℓ r S).card) (by
    rw [torus_int hΛ hDc]
    refine h1'.trans ?_
    rw [← ENNReal.div_eq_inv_mul, ENNReal.le_div_iff_mul_le (Or.inl (by exact_mod_cast Γ.index.factorial_ne_zero))
      (Or.inl (ENNReal.natCast_ne_top _)), mul_comm]
    exact h2)
  linarith

/-- Both bounds, with an error which tends to zero for long period vectors. -/
theorem torus_abs (hℓa : ℓ ≤ Gen.spacing m n) {η : ℝ} (hη : 0 < η) : ∃ β₀ : ℝ, 0 < β₀ ∧ ∀ β, β₀ ≤ β → ∃ R : ℝ,
    ∀ Γ : AddSubgroup Site, Γ.index ≠ 0 → (∀ p ∈ Γ, p ≠ 0 → R ≤ ‖triPoint ℓ p‖) → ∀ Λ : Set Plane, TorusCell ℓ Γ Λ →
      |LZ Λ (N := Γ.index) (torusEnergy m n ℓ Γ) (Γ.index * Gen.latEnergy m n ℓ) β + Γ.index * Real.log β +
        Γ.index * harmConst m n ℓ| ≤ η * Γ.index := by
  obtain ⟨P, -⟩ := exists_good hn hm hℓ hℓa
  obtain ⟨b₁, hb₁, h1⟩ := torus_LZ_le hn hm hℓ hℓa (half_pos hη)
  obtain ⟨b₂, hb₂, h2⟩ := le_torus_LZ hn hm hℓ P (half_pos hη)
  have hmax : 1 ≤ max b₁ b₂ := hb₁.trans (le_max_left _ _)
  refine ⟨max b₁ b₂ ^ 60, by positivity, fun β hβ => ?_⟩
  obtain ⟨b, hb, rfl, hlog⟩ := exists_b60 hmax hβ
  obtain ⟨r₁, C₁, hr₁, hC₁, h3⟩ := h1 b ((le_max_left _ _).trans hb)
  obtain ⟨r₂, C₂, hr₂, hC₂, h4⟩ := h2 b ((le_max_right _ _).trans hb)
  obtain ⟨R, hR⟩ := exists_reps hℓ (r := max r₁ r₂) (ε := η / (2 * (max C₁ C₂ + 1))) (hr₁.trans (le_max_left _ _))
    (by have := hC₁.trans (le_max_left C₁ C₂); positivity)
  refine ⟨R, fun Γ hΓ hΓR Λ hΛ => ?_⟩
  obtain ⟨S, hS, hSb⟩ := hR Γ hΓ hΓR
  have h5 := h3 Γ hΓ S hS Λ hΛ
  have h6 := h4 Γ hΓ S hS Λ hΛ
  have e : harmConst m n ℓ = thL m n ℓ := by rw [harmConst_eq hn hm hℓ]; unfold thL; ring
  have hC : 0 ≤ max C₁ C₂ := hC₁.trans (le_max_left _ _)
  have hN : (0 : ℝ) ≤ Γ.index := Nat.cast_nonneg _
  have g0 : max C₁ C₂ * (bdr ℓ (max r₁ r₂) S).card ≤ η / 2 * Γ.index := by
    refine (mul_le_mul_of_nonneg_left hSb hC).trans ?_
    have h7 : max C₁ C₂ * (η / (2 * (max C₁ C₂ + 1))) ≤ η / 2 := by
      have e : max C₁ C₂ * (η / (2 * (max C₁ C₂ + 1))) = η / 2 * (max C₁ C₂ / (max C₁ C₂ + 1)) := by field_simp
      rw [e]
      have h6 : max C₁ C₂ / (max C₁ C₂ + 1) ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
      nlinarith
    calc _ = max C₁ C₂ * (η / (2 * (max C₁ C₂ + 1))) * Γ.index := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right h7 hN
  have g1 : C₁ * (bdr ℓ r₁ S).card ≤ max C₁ C₂ * (bdr ℓ (max r₁ r₂) S).card :=
    mul_le_mul (le_max_left _ _) (by exact_mod_cast bdr_mono ℓ (le_max_left _ _) S) (Nat.cast_nonneg _) hC
  have g2 : C₂ * (bdr ℓ r₂ S).card ≤ max C₁ C₂ * (bdr ℓ (max r₁ r₂) S).card :=
    mul_le_mul (le_max_right _ _) (by exact_mod_cast bdr_mono ℓ (le_max_right _ _) S) (Nat.cast_nonneg _) hC
  rw [hlog] at h5 h6
  rw [e, abs_le]
  constructor <;> linarith

end

/-- **Theorem 1.2.** -/
theorem periodicEquipartition : PeriodicEquipartition := fun m n ℓ hn hm hℓ hℓa Γ hΓ hΓR Λ hΛ => by
  have hN : ∀ k, 0 < (Γ k).index := fun k => Nat.pos_of_ne_zero (hΓ k)
  have hE : ∀ k, Ens (Λ k) (N := (Γ k).index) (torusEnergy m n ℓ (Γ k)) ((Γ k).index * Gen.latEnergy m n ℓ) := fun k => by
    obtain ⟨R, hR⟩ := exists_reps hℓ (r := 0) (ε := 1) le_rfl one_pos
    have h0 : ∃ S, Reps (Γ k) S := exists_reps_any (Γ k) (hΓ k)
    obtain ⟨S, hS⟩ := h0
    exact torus_ens hn hm hℓ (hΓ k) hS (hΛ k) _
  have h := asymp (N := fun k => (Γ k).index) (Λ := fun _ k => Λ k) (U := fun k => torusEnergy m n ℓ (Γ k))
    (c := fun k => (Γ k).index * Gen.latEnergy m n ℓ) (θ := harmConst m n ℓ) (L := fun k => {Λ k}) (fun _ _ => rfl)
    (Eventually.of_forall hN) (Eventually.of_forall fun k A hA => by rw [mem_singleton_iff.mp hA]; exact hE k) (fun η hη => by
      obtain ⟨β₀, hβ₀, h⟩ := torus_abs hn hm hℓ hℓa hη
      refine ⟨β₀, hβ₀, fun β hβ => ?_⟩
      obtain ⟨R, hR⟩ := h β hβ
      filter_upwards [hΓR R] with k hk A hA
      rw [mem_singleton_iff.mp hA]
      exact hR (Γ k) (hΓ k) hk (Λ k) (hΛ k))
  refine ⟨h.1, fun ε hε => ?_⟩
  obtain ⟨β₀, hβ₀⟩ := h.2 ε hε
  refine ⟨max β₀ 1, fun β hβ => ?_⟩
  have hb : 0 < β := lt_of_lt_of_le one_pos ((le_max_right _ _).trans hβ)
  filter_upwards [hβ₀ β ((le_max_left _ _).trans hβ)] with k hk
  rwa [(hE k).mean_sub hb] at hk

end LJ.Low