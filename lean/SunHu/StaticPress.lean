import SunHu.StaticVolume

/-! Adapted from LJLow/Press.lean and LJLow/ProofGibbs.lean in the
companion project (Apache-2.0). The change is to take the ground
energy inequality explicitly at the only step where it is needed.
This keeps the pressure limit independent of the numerical checker. -/
open LJ LJ.Low LJ.Local LJ.LowStatement MeasureTheory Set Filter Topology
open scoped ENNReal Real
noncomputable section
namespace SunHu.Thermal.Ref
variable {m n β : ℝ} (hn : 2 < n) (hm : n < m) (hβ : 0 < β)
    (lb : ∀ X : Finset Plane, X.card * Gen.e m n ≤ EF m n X)
    (μ : ℝ)
include hβ lb

lemma cI_gW_le {D : Set Plane} (_hD : MeasurableSet D) (hv : volume D ≠ ∞) : cI D (gW m n β μ) ≤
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
        have h4 := lb (im x)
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
  ((cI_gW_le hβ lb μ hD hv).trans_lt ENNReal.ofReal_lt_top).ne


include hn hm in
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
  have h3 := cI_gW_ne_top hβ lb μ hD hv
  have h4 : Summable fun N : ℕ => Real.exp (β * μ * N) * partition β D (N := N) (Gen.energy m n) := by
    have := ENNReal.summable_toReal (h2 ▸ h3)
    exact this.congr fun N => ENNReal.toReal_ofReal (h0 N)
  refine ⟨h4, ?_⟩
  unfold grandPartition
  rw [← h2, ← ENNReal.ofReal_tsum_of_nonneg h0 h4, ENNReal.toReal_ofReal (tsum_nonneg h0)]


lemma sqX_ne_top (L : ℝ) : cI (squareBox L) (gW m n β μ) ≠ ∞ :=
  cI_gW_ne_top hβ lb μ (isCompact_squareBox L).isClosed.measurableSet (isCompact_squareBox L).measure_lt_top.ne

lemma one_le_sqX (L : ℝ) : 1 ≤ (cI (squareBox L) (gW m n β μ)).toReal := by
  have h1 := le_cI (squareBox L) (gW m n β μ)
  rw [gW_empty] at h1
  exact (ENNReal.ofReal_le_iff_le_toReal (sqX_ne_top hβ lb μ L)).mp (by rwa [ENNReal.ofReal_one])

lemma lX_nonneg (L : ℝ) : 0 ≤ lX m n β μ L := Real.log_nonneg (one_le_sqX hβ lb μ L)

lemma lX_mono {L L' : ℝ} (h : L ≤ L') : lX m n β μ L ≤ lX m n β μ L' := by
  refine Real.log_le_log (by linarith [one_le_sqX hβ lb μ L]) ?_
  exact ENNReal.toReal_mono (sqX_ne_top hβ lb μ L') (cI_mono_set
    (show squareBox L ⊆ squareBox L' from fun z hz i => ⟨(hz i).1, (hz i).2.trans h⟩) _)

lemma lX_le {L : ℝ} (hL : 0 ≤ L) : lX m n β μ L ≤ Real.exp (β * (μ - Gen.e m n)) * L ^ 2 := by
  have h1 := cI_gW_le hβ lb μ (isCompact_squareBox L).isClosed.measurableSet (isCompact_squareBox L).measure_lt_top.ne
  rw [volume_squareBox hL, ENNReal.toReal_ofReal (by positivity)] at h1
  refine (Real.log_le_iff_le_exp (by linarith [one_le_sqX hβ lb μ L])).mpr ?_
  exact ENNReal.toReal_le_of_le_ofReal (Real.exp_pos _).le h1


include hn hm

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
  have h3 := ENNReal.toReal_mono (sqX_ne_top hβ lb μ _) (h1.trans (cI_mono_set h2 _))
  rw [ENNReal.toReal_pow] at h3
  have h4 := Real.log_le_log (by have := one_le_sqX hβ lb μ l; positivity) h3
  rw [Real.log_pow] at h4
  push_cast at h4
  exact h4


lemma lX_eq (μ : ℝ) {L : ℝ} (hL : 0 < L) : Real.log (grandPartition m n β μ (squareBox L)) = lX m n β μ L := by
  rw [(grand_eq hn hm hβ lb μ fun N => sq_ens hn hm hL N 0).2]; rfl

lemma pressure_tendsto (μ : ℝ) :
    Tendsto (fun L : ℝ => Real.log (grandPartition m n β μ (squareBox L)) / (β * L ^ 2)) atTop (𝓝 (pressure m n β μ)) := by
  obtain ⟨s, hs⟩ := tendsto_squares (lX_nonneg hβ lb μ) (fun _ _ h => lX_mono hβ lb μ h) (fun _ h => lX_le hβ lb μ h)
    fun l hl k => lX_super hn hm hβ lb μ hl k
  have h1 : Tendsto (fun L : ℝ => Real.log (grandPartition m n β μ (squareBox L)) / (β * L ^ 2)) atTop (𝓝 (s / β)) := by
    refine (hs.div_const β).congr' ?_
    filter_upwards [eventually_gt_atTop 0] with L hL
    rw [lX_eq hn hm hβ lb μ hL, div_div, mul_comm]
  unfold pressure
  rw [h1.limUnder_eq]; exact h1

omit hn hm in
lemma cI_eq_lX (L : ℝ) : cI (squareBox L) (gW m n β μ) = ENNReal.ofReal (Real.exp (lX m n β μ L)) := by
  unfold lX
  rw [Real.exp_log (lt_of_lt_of_le one_pos (one_le_sqX hβ lb μ L)), ENNReal.ofReal_toReal (sqX_ne_top hβ lb μ L)]

lemma partOut_lower  {L : ℝ} (hL : 0 ≤ L) (S : Config) :
    ENNReal.ofReal (Real.exp (lX m n β μ (L - 3) - L ^ 2)) ≤ partOut m n β μ (Local.square 0 L) (S.out (Local.square 0 L)) := by
  have hI := measurableSet_innerSq 0 L 1
  have h1 : cI (squareBox (L - 3)) (gW m n β μ) ≤ cI (innerSq 0 L 1) (gW m n β μ) := by
    rw [← cI_translate (innerSq 0 L 1) (dg 1) fun κ _ x => GB.gW_shift m n β μ (dg 1) x]
    refine cI_mono_set (fun x hx => ?_) _
    rw [mem_preimage, mem_innerSq]
    intro i
    have h := hx i
    have e : (0 : Plane) i = 0 := rfl
    rw [PiLp.add_apply, dg_apply, e]
    constructor <;> linarith [h.1, h.2]
  rw [sub_eq_neg_add, Real.exp_add, ENNReal.ofReal_mul (Real.exp_pos _).le, ← cI_eq_lX hβ lb]
  unfold partOut
  have h2 : ENNReal.ofReal (Real.exp (-L ^ 2)) * cI (innerSq 0 L 1) (gW m n β μ) ≤
      poissonInt (Local.square 0 L) (fun _ x => LowStatement.boltz m n β μ (S.out (Local.square 0 L)) x) := by
    unfold poissonInt cI cT
    rw [volume_square 0 hL, ENNReal.toReal_ofReal (by positivity)]
    refine mul_le_mul_right (ENNReal.tsum_le_tsum fun k => mul_le_mul_right ?_ _) _
    have e : (univ.pi fun _ : Fin k => innerSq 0 L 1) = {x : Fin k → Plane | ∀ i, x i ∈ innerSq 0 L 1} := by ext x; simp
    rw [← e]
    refine le_trans ?_ (lintegral_mono_set (pi_mono fun _ _ => innerSq_subset zero_le_one))
    refine lintegral_mono_ae ?_
    rw [ae_restrict_iff' (MeasurableSet.univ_pi fun _ => hI)]
    filter_upwards [Local.ae_injective k] with x hxi hx
    have h3 := GB.outerV_nonpos hn hm (fun i => hx i (mem_univ i)) S
    unfold gW LowStatement.boltz
    rw [EF_im hn hm hxi, card_im hxi, Fintype.card_fin]
    refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_)
    have h4 : 0 ≤ β * -outerV m n x (S.out (Local.square 0 L)) := mul_nonneg hβ.le (by linarith)
    linarith
  exact (mul_le_mul_right h1 _).trans h2

lemma lX_rate  : Tendsto (fun L : ℝ => lX m n β μ L / (β * L ^ 2)) atTop (𝓝 (pressure m n β μ)) := by
  refine (pressure_tendsto hn hm hβ lb μ).congr' ?_
  filter_upwards [eventually_gt_atTop 0] with L hL
  rw [lX_eq hn hm hβ lb μ hL]

end SunHu.Thermal.Ref
namespace SunHu.Thermal
theorem Pairs.ground_bound {p : Powers} (A : Pairs p) (X : Finset Plane) :
    X.card * Gen.e p.m p.n ≤ EF p.m p.n X :=
  sub_nonneg.mp (A.cfg X).nonneg
end SunHu.Thermal
