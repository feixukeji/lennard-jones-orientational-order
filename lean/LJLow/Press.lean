import LJLow.Super
import LJLow.ProofWalls
import LJLow.StatementPressure

/-!
# The grand canonical partition function

Superadditivity, and the existence of the pressure.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal Real

namespace LJ.Low

open LJ LowStatement Local

/-! ### The energy of finite sets -/

/-- `E(X)`. -/
noncomputable def EF (m n : ℝ) (X : Finset Plane) : ℝ := 1 / 2 * ∑ x ∈ X, ∑ y ∈ X, Gen.V m n ‖x - y‖

lemma EF_HF (m n : ℝ) (X : Finset Plane) : EF m n X = HF m n (Subtype.val : X → Plane) := by
  unfold EF HF
  rw [← Finset.sum_coe_sort X]
  congr 1
  exact Finset.sum_congr rfl fun x _ => (Finset.sum_coe_sort X fun y => Gen.V m n ‖x.1 - y‖).symm

lemma EF_im {m n : ℝ} (hn : 2 < n) (hm : n < m) {N : ℕ} {x : Fin N → Plane} (hx : Function.Injective x) :
    EF m n (im x) = Gen.energy m n x := by
  obtain ⟨e, he⟩ := im_equiv hx
  rw [EF_HF, ← HF_energy hn hm, ← HF_comp m n e, ← he]

lemma EF_im' (m n : ℝ) {κ : Type} [Fintype κ] {x : κ → Plane} (hx : Function.Injective x) : EF m n (im x) = HF m n x := by
  obtain ⟨e, he⟩ := im_equiv hx
  rw [EF_HF, ← HF_comp m n e, ← he]

lemma EF_ge {m n : ℝ} (hn : 2 < n) (hm : n < m) (X : Finset Plane) : X.card * Gen.e m n ≤ EF m n X := by
  rcases X.eq_empty_or_nonempty with rfl | hX
  · simp [EF]
  · have h1 := Gen.excess_pos hn hm (N := X.card) (Finset.card_pos.mpr hX)
      (x := fun i => (X.equivFin.symm i).1) (Subtype.val_injective.comp X.equivFin.symm.injective)
    unfold Gen.excess at h1
    rw [← HF_energy hn hm] at h1
    have h2 : HF m n (fun i => (X.equivFin.symm i).1) = EF m n X := by
      rw [EF_HF, ← HF_comp m n X.equivFin.symm (Subtype.val : X → Plane)]; rfl
    rw [h2] at h1
    linarith

/-- Sets at distance at least one attract each other. -/
lemma EF_union {m n : ℝ} (hn : 2 < n) (hm : n < m) {X X' : Finset Plane} (h : ∀ x ∈ X, ∀ y ∈ X', 1 ≤ ‖x - y‖) :
    EF m n (X ∪ X') ≤ EF m n X + EF m n X' := by
  classical
  have hd : Disjoint X X' := Finset.disjoint_left.mpr fun x hx hx' => by
    have := h x hx x hx'
    rw [sub_self, norm_zero] at this; linarith
  unfold EF
  rw [Finset.sum_union hd]
  simp_rw [Finset.sum_union hd]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
  have h1 : ∑ x ∈ X, ∑ y ∈ X', Gen.V m n ‖x - y‖ ≤ 0 :=
    Finset.sum_nonpos fun x hx => Finset.sum_nonpos fun y hy => V_nonpos hn hm (h x hx y hy)
  have h2 : ∑ x ∈ X', ∑ y ∈ X, Gen.V m n ‖x - y‖ ≤ 0 :=
    Finset.sum_nonpos fun x hx => Finset.sum_nonpos fun y hy => V_nonpos hn hm (by rw [norm_sub_rev]; exact h y hy x hx)
  linarith

/-! ### The weights -/

/-- `e^{β(μ #X - E(X))}`. -/
noncomputable def gW (m n β μ : ℝ) (X : Finset Plane) : ℝ≥0∞ := ENNReal.ofReal (Real.exp (β * (μ * X.card - EF m n X)))

lemma gW_empty (m n β μ : ℝ) : gW m n β μ ∅ = 1 := by simp [gW, EF]

section
variable {m n β : ℝ} (hn : 2 < n) (hm : n < m) (hβ : 0 < β) (μ : ℝ)

lemma gW_im (m n β μ : ℝ) {κ : Type} [Fintype κ] {x : κ → Plane} (hx : Function.Injective x) :
    gW m n β μ (im x) = ENNReal.ofReal (Real.exp (β * (μ * Fintype.card κ - HF m n x))) := by
  unfold gW; rw [card_im hx, EF_im' m n hx]

lemma gW_meas (m n β μ : ℝ) : MeasF (gW m n β μ) := fun κ _ => by
  have h1 : Measurable fun x : κ → Plane => ENNReal.ofReal (Real.exp (β * (μ * Fintype.card κ - HF m n x))) :=
    (Real.measurable_exp.comp (((measurable_HF m n).const_sub _).const_mul _)).ennreal_ofReal
  refine ⟨_, h1, ?_⟩
  filter_upwards [ae_injective] with x hx
  exact gW_im m n β μ hx

include hn hm hβ

lemma gW_union {X X' : Finset Plane} (h : ∀ x ∈ X, ∀ y ∈ X', 1 ≤ ‖x - y‖) :
    gW m n β μ X * gW m n β μ X' ≤ gW m n β μ (X ∪ X') := by
  classical
  have hd : Disjoint X X' := Finset.disjoint_left.mpr fun x hx hx' => by
    have := h x hx x hx'
    rw [sub_self, norm_zero] at this; linarith
  unfold gW
  rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
  refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_)
  rw [Finset.card_union_of_disjoint hd, ← mul_add]
  refine mul_le_mul_of_nonneg_left ?_ hβ.le
  push_cast
  linarith [EF_union hn hm h]

/-- Stability. -/
lemma cI_gW_le {D : Set Plane} (hD : MeasurableSet D) (hv : volume D ≠ ∞) : cI D (gW m n β μ) ≤
    ENNReal.ofReal (Real.exp (Real.exp (β * (μ - Gen.e m n)) * (volume D).toReal)) := by
  set z := Real.exp (β * (μ - Gen.e m n)) with hz
  have hz0 : 0 < z := Real.exp_pos _
  set v := (volume D).toReal with hvd
  have hv0 : 0 ≤ v := ENNReal.toReal_nonneg
  have h1 : ∀ k : ℕ, ((k.factorial : ℝ≥0∞))⁻¹ * cT (Fin k) D (gW m n β μ) ≤ ENNReal.ofReal ((z * v) ^ k / k.factorial) := fun k => by
    have h2 : cT (Fin k) D (gW m n β μ) ≤ ENNReal.ofReal (z ^ k) * volume D ^ k := by
      unfold cT
      have h3 : ∀ᵐ x ∂volume.restrict {x : Fin k → Plane | ∀ i, x i ∈ D}, gW m n β μ (im x) ≤ ENNReal.ofReal (z ^ k) := by
        filter_upwards [ae_restrict_of_ae ae_injective] with x hx
        unfold gW
        refine ENNReal.ofReal_le_ofReal ?_
        rw [hz, ← Real.exp_nat_mul]
        refine Real.exp_le_exp.mpr ?_
        have h4 := EF_ge hn hm (im x)
        rw [card_im hx, Fintype.card_fin] at h4 ⊢
        have := mul_le_mul_of_nonneg_left h4 hβ.le
        linarith
      refine (lintegral_mono_ae h3).trans (le_of_eq ?_)
      rw [setLIntegral_const, volume_pi_const, Fintype.card_fin]
    refine (mul_le_mul_right h2 _).trans (le_of_eq ?_)
    rw [← ENNReal.ofReal_toReal hv, ← hvd, ← ENNReal.ofReal_pow hv0, ← ENNReal.ofReal_mul (by positivity), ← mul_pow,
      ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_inv_of_pos (by positivity), ← ENNReal.ofReal_mul (by positivity)]
    congr 1; ring
  refine (ENNReal.tsum_le_tsum h1).trans (le_of_eq ?_)
  have h2 := NormedSpace.expSeries_div_hasSum_exp (𝔸 := ℝ) (z * v)
  rw [← Real.exp_eq_exp_ℝ] at h2
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun k => by positivity) h2.summable, h2.tsum_eq]

lemma cI_gW_ne_top {D : Set Plane} (hD : MeasurableSet D) (hv : volume D ≠ ∞) : cI D (gW m n β μ) ≠ ∞ :=
  ((cI_gW_le hn hm hβ μ hD hv).trans_lt ENNReal.ofReal_lt_top).ne

/-- The partition function as an integral over finite configurations. -/
lemma grand_eq {D : Set Plane} (hE : ∀ N : ℕ, Ens D (N := N) (Gen.energy m n) 0) :
    (Summable fun N : ℕ => Real.exp (β * μ * N) * partition β D (N := N) (Gen.energy m n)) ∧
      grandPartition m n β μ D = (cI D (gW m n β μ)).toReal := by
  have hD := (hE 0).meas
  have hv := (hE 0).fin
  have h1 : ∀ N : ℕ, ((N.factorial : ℝ≥0∞))⁻¹ * cT (Fin N) D (gW m n β μ) =
      ENNReal.ofReal (Real.exp (β * μ * N) * partition β D (N := N) (Gen.energy m n)) := fun N => by
    have h2 : cT (Fin N) D (gW m n β μ) = ENNReal.ofReal (Real.exp (β * μ * N)) *
        ∫⁻ x in confs D N, ENNReal.ofReal (Real.exp (-β * Gen.energy m n x)) := by
      unfold cT
      rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine lintegral_congr_ae ?_
      filter_upwards [ae_restrict_of_ae ae_injective] with x hx
      rw [gW_im m n β μ hx, Fintype.card_fin, HF_energy hn hm, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
      congr 2; ring
    have h3 := (hE N).integrable_exp hβ.le
    rw [h2, ← ofReal_integral_eq_lintegral_ofReal h3 (ae_of_all _ fun x => (Real.exp_pos _).le)]
    unfold partition
    have h4 : 0 ≤ ∫ x in confs D N, Real.exp (-β * Gen.energy m n x) := integral_nonneg fun x => (Real.exp_pos _).le
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_inv_of_pos (by positivity), ← ENNReal.ofReal_mul (Real.exp_pos _).le,
      ← ENNReal.ofReal_mul (by positivity)]
    congr 1; ring
  have h0 : ∀ N : ℕ, 0 ≤ Real.exp (β * μ * N) * partition β D (N := N) (Gen.energy m n) := fun N =>
    mul_nonneg (Real.exp_pos _).le ((hE N).partition_pos hβ.le).le
  have h2 : ∑' N : ℕ, ENNReal.ofReal (Real.exp (β * μ * N) * partition β D (N := N) (Gen.energy m n)) = cI D (gW m n β μ) :=
    tsum_congr fun N => (h1 N).symm
  have h3 := cI_gW_ne_top hn hm hβ μ hD hv
  have h4 : Summable fun N : ℕ => Real.exp (β * μ * N) * partition β D (N := N) (Gen.energy m n) := by
    have := ENNReal.summable_toReal (h2 ▸ h3)
    exact this.congr fun N => ENNReal.toReal_ofReal (h0 N)
  refine ⟨h4, ?_⟩
  unfold grandPartition
  rw [← h2, ← ENNReal.ofReal_tsum_of_nonneg h0 h4, ENNReal.toReal_ofReal (tsum_nonneg h0)]

end

/-! ### Squares -/

lemma isCompact_squareBox (L : ℝ) : IsCompact (squareBox L) := by
  have h1 : IsClosed (squareBox L) := by
    have : squareBox L = ⋂ i, {z : Plane | z i ∈ Icc (0 : ℝ) L} := by ext z; simp [squareBox]
    rw [this]
    exact isClosed_iInter fun i => isClosed_Icc.preimage (PiLp.continuous_apply 2 _ i)
  refine (isCompact_closedBall (0 : Plane) (2 * |L|)).of_isClosed_subset h1 fun z hz => ?_
  rw [mem_closedBall_zero_iff, EuclideanSpace.norm_eq, Fin.sum_univ_two, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs]
  have h2 := hz 0
  have h3 := hz 1
  have h4 := le_abs_self L
  refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
  have h5 : z 0 ^ 2 ≤ |L| ^ 2 := pow_le_pow_left₀ h2.1 (h2.2.trans h4) 2
  have h6 : z 1 ^ 2 ≤ |L| ^ 2 := pow_le_pow_left₀ h3.1 (h3.2.trans h4) 2
  nlinarith [sq_nonneg |L|]

lemma convex_squareBox (L : ℝ) : Convex ℝ (squareBox L) := fun x hx y hy a b ha hb hab i => by
  have h1 := (convex_Icc (0 : ℝ) L) (hx i) (hy i) ha hb hab
  simpa using h1

lemma volume_squareBox {L : ℝ} (hL : 0 ≤ L) : volume (squareBox L) = ENNReal.ofReal (L ^ 2) := by
  have h := (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 2)).symm
  have h1 : squareBox L = (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm ⁻¹' (univ.pi fun _ => Icc (0 : ℝ) L) := by
    ext z; exact ⟨fun h i _ => h i, fun h i => h i trivial⟩
  rw [h1, (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 2)).measure_preimage_equiv, volume_pi_pi]
  simp only [Real.volume_Icc, sub_zero, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [ENNReal.ofReal_pow hL]

lemma sq_ens {m n : ℝ} (hn : 2 < n) (hm : n < m) {L : ℝ} (hL : 0 < L) (N : ℕ) (c : ℝ) :
    Ens (squareBox L) (N := N) (Gen.energy m n) c := by
  obtain ⟨K, hK⟩ := energy_lb hn hm N
  refine ⟨(isCompact_squareBox L).isClosed.measurableSet, (isCompact_squareBox L).measure_lt_top.ne, ?_, ?_, c + K,
    ae_of_all _ fun x => by linarith [hK x]⟩
  · rw [volume_squareBox hL.le]; exact (ENNReal.ofReal_pos.mpr (by positivity)).ne'
  · have : (Gen.energy m n : (Fin N → Plane) → ℝ) = HF m n := funext fun x => (HF_energy hn hm x).symm
    rw [this]; exact measurable_HF m n

/-- `log Ξ` for the square with side `L`. -/
noncomputable def lX (m n β μ L : ℝ) : ℝ := Real.log (cI (squareBox L) (gW m n β μ)).toReal

section
variable {m n β : ℝ} (hn : 2 < n) (hm : n < m) (hβ : 0 < β) (μ : ℝ)
include hn hm hβ

lemma sqX_ne_top (L : ℝ) : cI (squareBox L) (gW m n β μ) ≠ ∞ :=
  cI_gW_ne_top hn hm hβ μ (isCompact_squareBox L).isClosed.measurableSet (isCompact_squareBox L).measure_lt_top.ne

lemma one_le_sqX (L : ℝ) : 1 ≤ (cI (squareBox L) (gW m n β μ)).toReal := by
  have h1 := le_cI (squareBox L) (gW m n β μ)
  rw [gW_empty] at h1
  exact (ENNReal.ofReal_le_iff_le_toReal (sqX_ne_top hn hm hβ μ L)).mp (by rwa [ENNReal.ofReal_one])

lemma lX_nonneg (L : ℝ) : 0 ≤ lX m n β μ L := Real.log_nonneg (one_le_sqX hn hm hβ μ L)

lemma lX_mono {L L' : ℝ} (h : L ≤ L') : lX m n β μ L ≤ lX m n β μ L' := by
  refine Real.log_le_log (by linarith [one_le_sqX hn hm hβ μ L]) ?_
  exact ENNReal.toReal_mono (sqX_ne_top hn hm hβ μ L') (cI_mono_set
    (show squareBox L ⊆ squareBox L' from fun z hz i => ⟨(hz i).1, (hz i).2.trans h⟩) _)

lemma lX_le {L : ℝ} (hL : 0 ≤ L) : lX m n β μ L ≤ Real.exp (β * (μ - Gen.e m n)) * L ^ 2 := by
  have h1 := cI_gW_le hn hm hβ μ (isCompact_squareBox L).isClosed.measurableSet (isCompact_squareBox L).measure_lt_top.ne
  rw [volume_squareBox hL, ENNReal.toReal_ofReal (by positivity)] at h1
  refine (Real.log_le_iff_le_exp (by linarith [one_le_sqX hn hm hβ μ L])).mpr ?_
  exact ENNReal.toReal_le_of_le_ofReal (Real.exp_pos _).le h1

/-- Squares with corridors of width one. -/
lemma lX_super {l : ℝ} (hl : 0 ≤ l) (k : ℕ) : (k : ℝ) ^ 2 * lX m n β μ l ≤ lX m n β μ (k * (l + 1)) := by
  classical
  set D : Site → Set Plane := fun q => (· + (-gpt (l + 1) q)) ⁻¹' squareBox l with hD
  have hDm : ∀ q z, z ∈ D q ↔ (0 ≤ z 0 - (l + 1) * q.1 ∧ z 0 - (l + 1) * q.1 ≤ l) ∧ 0 ≤ z 1 - (l + 1) * q.2 ∧ z 1 - (l + 1) * q.2 ≤ l := by
    intro q z
    simp only [hD, squareBox, gpt, Set.mem_preimage, Set.mem_ofPred_eq, Fin.forall_fin_two, mem_Icc, PiLp.add_apply, PiLp.neg_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, sub_eq_add_neg]
  have hsep : ∀ q q' : Site, q ≠ q' → ∀ z ∈ D q, ∀ z' ∈ D q', 1 ≤ ‖z - z'‖ := fun q q' hq z hz z' hz' => by
    rw [hDm] at hz hz'
    have key : ∀ (i : Fin 2) (a b : ℤ), a ≠ b → 0 ≤ z i - (l + 1) * a → z i - (l + 1) * a ≤ l → 0 ≤ z' i - (l + 1) * b →
        z' i - (l + 1) * b ≤ l → 1 ≤ ‖z - z'‖ := fun i a b hab h1 h2 h3 h4 => by
      refine le_trans ?_ (PiLp.norm_apply_le (z - z') i)
      rw [PiLp.sub_apply, Real.norm_eq_abs]
      rcases lt_or_gt_of_ne hab with h | h
      · have h5 : (a : ℝ) + 1 ≤ b := by exact_mod_cast h
        have h6 := mul_le_mul_of_nonneg_left h5 (show 0 ≤ l + 1 by linarith)
        rw [abs_sub_comm]
        exact le_trans (by linarith) (le_abs_self _)
      · have h5 : (b : ℝ) + 1 ≤ a := by exact_mod_cast h
        have h6 := mul_le_mul_of_nonneg_left h5 (show 0 ≤ l + 1 by linarith)
        exact le_trans (by linarith) (le_abs_self _)
    by_cases h : q.1 = q'.1
    · exact key 1 q.2 q'.2 (fun h2 => hq (Prod.ext h h2)) hz.2.1 hz.2.2 hz'.2.1 hz'.2.2
    · exact key 0 q.1 q'.1 h hz.1.1 hz.1.2 hz'.1.1 hz'.1.2
  have h1 := cI_prod_ge (box0 k) (D := D) (fun q _ => (measurable_id.add_const _) (isCompact_squareBox l).isClosed.measurableSet)
    (fun q _ q' _ hq => Set.disjoint_left.mpr fun z hz hz' => by
      have := hsep q q' hq z hz z hz'
      rw [sub_self, norm_zero] at this; linarith)
    (gW_empty m n β μ) (gW_meas m n β μ) fun a _ J' _ ha X X' hX hX' => gW_union hn hm hβ μ fun x hx y hy => by
      obtain ⟨q, hq, hy'⟩ := mem_iUnion₂.mp (hX' hy)
      exact hsep a q (fun h => ha (h ▸ hq)) x (hX hx) y hy'
  have hDc : ∀ q, cI (D q) (gW m n β μ) = cI (squareBox l) (gW m n β μ) := fun q => by
    refine cI_translate _ _ fun κ _ x => ?_
    unfold gW
    have h2 : (im fun i => x i + -gpt (l + 1) q) = (im x).image (· + -gpt (l + 1) q) := by
      unfold im; rw [Finset.image_image]; rfl
    have hinj : Function.Injective (· + -gpt (l + 1) q) := add_left_injective _
    rw [h2, Finset.card_image_of_injective _ hinj]
    unfold EF
    rw [Finset.sum_image fun a _ b _ h => hinj h]
    simp_rw [Finset.sum_image fun a _ b _ h => hinj h, add_sub_add_right_eq_sub]
  simp_rw [hDc] at h1
  rw [Finset.prod_const, card_box0] at h1
  have h2 : ⋃ q ∈ box0 k, D q ⊆ squareBox (k * (l + 1)) := by
    refine iUnion₂_subset fun q hq z hz => ?_
    rw [mem_boxK] at hq
    rw [hDm] at hz
    have key : ∀ (t : ℝ) (a : ℤ), 0 ≤ a → a < k → 0 ≤ t - (l + 1) * a → t - (l + 1) * a ≤ l → t ∈ Icc (0 : ℝ) (k * (l + 1)) :=
      fun t a h0 h1 h2 h3 => by
        have h4 : (0 : ℝ) ≤ a := by exact_mod_cast h0
        have h5 : (a : ℝ) + 1 ≤ k := by exact_mod_cast h1
        have h6 := mul_le_mul_of_nonneg_left h5 (show 0 ≤ l + 1 by linarith)
        have h7 : 0 ≤ (l + 1) * a := by positivity
        constructor <;> linarith
    intro i
    fin_cases i
    · exact key _ _ hq.1.1 hq.1.2 hz.1.1 hz.1.2
    · exact key _ _ hq.2.1 hq.2.2 hz.2.1 hz.2.2
  have h3 := ENNReal.toReal_mono (sqX_ne_top hn hm hβ μ _) (h1.trans (cI_mono_set h2 _))
  rw [ENNReal.toReal_pow] at h3
  have h4 := Real.log_le_log (by have := one_le_sqX hn hm hβ μ l; positivity) h3
  rw [Real.log_pow] at h4
  push_cast at h4
  exact h4

end

/-- Superadditive functions of the side of a square. -/
lemma tendsto_squares {f : ℝ → ℝ} {C : ℝ} (h0 : ∀ L, 0 ≤ f L) (hmono : Monotone f) (hC : ∀ L, 0 ≤ L → f L ≤ C * L ^ 2)
    (hs : ∀ l, 0 ≤ l → ∀ k : ℕ, (k : ℝ) ^ 2 * f l ≤ f (k * (l + 1))) : ∃ s : ℝ, Tendsto (fun L => f L / L ^ 2) atTop (𝓝 s) := by
  have hC0 : 0 ≤ C := by have h1 := hC 1 zero_le_one; have h2 := h0 1; linarith
  set A : Set ℝ := (fun l => f l / (l + 1) ^ 2) '' Ici 0 with hA
  have hAb : BddAbove A := by
    refine ⟨C, ?_⟩
    rintro _ ⟨l, hl, rfl⟩
    have hl' : (0 : ℝ) ≤ l := hl
    refine (div_le_iff₀ (by positivity)).mpr ((hC l hl).trans (mul_le_mul_of_nonneg_left ?_ hC0))
    exact pow_le_pow_left₀ hl' (by linarith) 2
  have hAn : A.Nonempty := ⟨_, 0, mem_Ici.mpr le_rfl, rfl⟩
  refine ⟨sSup A, ?_⟩
  have g1 : Tendsto (fun L : ℝ => 1 / L) atTop (𝓝 0) := by simpa using tendsto_inv_atTop_zero (𝕜 := ℝ)
  have hu : Tendsto (fun L : ℝ => sSup A * (1 + 1 / L) ^ 2) atTop (𝓝 (sSup A)) := by
    have := ((g1.const_add 1).pow 2).const_mul (sSup A)
    simpa using this
  refine tendsto_order.mpr ⟨fun a ha => ?_, fun a ha => ?_⟩
  · obtain ⟨_, ⟨l, hl, rfl⟩, h1⟩ := exists_lt_of_lt_csSup hAn ha
    have hl' : (0 : ℝ) ≤ l := hl
    have hlow : Tendsto (fun L : ℝ => f l / (l + 1) ^ 2 * (1 - (l + 1) * (1 / L)) ^ 2) atTop (𝓝 (f l / (l + 1) ^ 2)) := by
      have := (((g1.const_mul (l + 1)).const_sub 1).pow 2).const_mul (f l / (l + 1) ^ 2)
      simpa using this
    filter_upwards [hlow.eventually (lt_mem_nhds h1), eventually_ge_atTop (l + 1)] with L h2 h3
    refine h2.trans_le ?_
    have hL : 0 < L := by linarith
    have h4 : L / (l + 1) - 1 ≤ ⌊L / (l + 1)⌋₊ := by linarith [Nat.lt_floor_add_one (L / (l + 1))]
    have h5 : 0 ≤ L / (l + 1) - 1 := by rw [sub_nonneg, le_div_iff₀ (by linarith)]; linarith
    have h6 : (⌊L / (l + 1)⌋₊ : ℝ) * (l + 1) ≤ L := by
      rw [← le_div_iff₀ (by linarith)]; exact Nat.floor_le (by positivity)
    have h7 := (hs l hl ⌊L / (l + 1)⌋₊).trans (hmono h6)
    have h8 := (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ h5 h4 2) (h0 l)).trans h7
    rw [le_div_iff₀ (by positivity)]
    refine le_trans (le_of_eq ?_) h8
    field_simp
  · filter_upwards [hu.eventually (gt_mem_nhds ha), eventually_gt_atTop 0] with L h1 hL
    refine lt_of_le_of_lt ?_ h1
    have h2 : f L / (L + 1) ^ 2 ≤ sSup A := le_csSup hAb ⟨L, mem_Ici.mpr hL.le, rfl⟩
    have e : f L / L ^ 2 = f L / (L + 1) ^ 2 * (1 + 1 / L) ^ 2 := by field_simp
    rw [e]
    exact mul_le_mul_of_nonneg_right h2 (by positivity)

section
variable {m n β : ℝ} (hn : 2 < n) (hm : n < m) (hβ : 0 < β)
include hn hm hβ

lemma lX_eq (μ : ℝ) {L : ℝ} (hL : 0 < L) : Real.log (grandPartition m n β μ (squareBox L)) = lX m n β μ L := by
  rw [(grand_eq hn hm hβ μ fun N => sq_ens hn hm hL N 0).2]; rfl

lemma pressure_tendsto (μ : ℝ) :
    Tendsto (fun L : ℝ => Real.log (grandPartition m n β μ (squareBox L)) / (β * L ^ 2)) atTop (𝓝 (pressure m n β μ)) := by
  obtain ⟨s, hs⟩ := tendsto_squares (lX_nonneg hn hm hβ μ) (fun _ _ h => lX_mono hn hm hβ μ h) (fun _ h => lX_le hn hm hβ μ h)
    fun l hl k => lX_super hn hm hβ μ hl k
  have h1 : Tendsto (fun L : ℝ => Real.log (grandPartition m n β μ (squareBox L)) / (β * L ^ 2)) atTop (𝓝 (s / β)) := by
    refine (hs.div_const β).congr' ?_
    filter_upwards [eventually_gt_atTop 0] with L hL
    rw [lX_eq hn hm hβ μ hL, div_div, mul_comm]
  unfold pressure
  rw [h1.limUnder_eq]; exact h1

lemma log_grand_convex {D : Set Plane} (hE : ∀ N : ℕ, Ens D (N := N) (Gen.energy m n) 0) :
    ConvexOn ℝ univ fun μ => Real.log (grandPartition m n β μ D) := by
  refine ⟨convex_univ, fun μ _ ν _ a b ha hb hab => ?_⟩
  have pos : ∀ μ, 0 < grandPartition m n β μ D := fun μ => by
    have h1 := grand_eq hn hm hβ μ hE
    unfold grandPartition
    exact h1.1.tsum_pos (fun N => mul_nonneg (Real.exp_pos _).le ((hE N).partition_pos hβ.le).le) 0
      (mul_pos (Real.exp_pos _) ((hE 0).partition_pos hβ.le))
  set A := grandPartition m n β μ D with hA
  set B := grandPartition m n β ν D with hB
  have hA0 : 0 < A := pos μ
  have hB0 : 0 < B := pos ν
  simp only [smul_eq_mul]
  refine (Real.log_le_iff_le_exp (pos _)).mpr ?_
  have hs := fun μ => (grand_eq hn hm hβ μ hE).1
  have h1 : ∀ N : ℕ, Real.exp (β * (a * μ + b * ν) * N) * partition β D (N := N) (Gen.energy m n) ≤
      Real.exp (a * Real.log A + b * Real.log B) * (a / A * (Real.exp (β * μ * N) * partition β D (N := N) (Gen.energy m n)) +
        b / B * (Real.exp (β * ν * N) * partition β D (N := N) (Gen.energy m n))) := fun N => by
    have hZ := ((hE N).partition_pos hβ.le).le
    have h2 := convexOn_exp.2 (mem_univ (β * μ * N - Real.log A)) (mem_univ (β * ν * N - Real.log B)) ha hb hab
    simp only [smul_eq_mul] at h2
    rw [Real.exp_sub, Real.exp_sub, Real.exp_log hA0, Real.exp_log hB0] at h2
    have h3 : β * (a * μ + b * ν) * N = (a * Real.log A + b * Real.log B) +
        (a * (β * μ * N - Real.log A) + b * (β * ν * N - Real.log B)) := by ring
    rw [h3, Real.exp_add, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
    refine (mul_le_mul_of_nonneg_right h2 hZ).trans (le_of_eq ?_)
    ring
  have h2 : grandPartition m n β (a * μ + b * ν) D ≤ Real.exp (a * Real.log A + b * Real.log B) * (a / A * A + b / B * B) := by
    have h3 := Summable.tsum_le_tsum h1 (hs _) ((((hs μ).mul_left (a / A)).add ((hs ν).mul_left (b / B))).mul_left _)
    rw [tsum_mul_left, ((hs μ).mul_left (a / A)).tsum_add ((hs ν).mul_left (b / B)), tsum_mul_left, tsum_mul_left] at h3
    exact h3
  refine h2.trans (le_of_eq ?_)
  rw [div_mul_cancel₀ _ hA0.ne', div_mul_cancel₀ _ hB0.ne', hab, mul_one]

lemma pressure_convex : ConvexOn ℝ univ (pressure m n β) := by
  refine ⟨convex_univ, fun μ _ ν _ a b ha hb hab => ?_⟩
  have h1 := ((pressure_tendsto hn hm hβ μ).const_mul a).add ((pressure_tendsto hn hm hβ ν).const_mul b)
  refine le_of_tendsto_of_tendsto (pressure_tendsto hn hm hβ (a • μ + b • ν)) h1 ?_
  filter_upwards [eventually_gt_atTop 0] with L hL
  have h2 := (log_grand_convex hn hm hβ fun N => sq_ens hn hm hL N 0).2 (mem_univ μ) (mem_univ ν) ha hb hab
  simp only [smul_eq_mul] at h2 ⊢
  rw [← mul_div_assoc, ← mul_div_assoc, ← add_div]
  exact div_le_div_of_nonneg_right h2 (by positivity)

end

/-- The existence of the pressure. -/
theorem pressureExists : PressureExists := fun _m _n _β hn hm hβ =>
  ⟨fun μ _L hL => (grand_eq hn hm hβ μ fun N => sq_ens hn hm hL N 0).1, pressure_tendsto hn hm hβ, pressure_convex hn hm hβ⟩

end LJ.Low