import LJLocal.Packing
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-!
# Packing estimates with explicit constants

For a `ρ`-separated finite family: at most `(1 + 2r/ρ)²` points in a disc of radius `r`, and
`∑ |y - z|⁻⁶ ≤ 2 / (ρ² (R - ρ/2)⁴)` over the points at distance at least `R ≥ ρ` from `z`.
-/

open MeasureTheory Set Metric
open scoped Real

namespace LJ.Local

open LJ

/-! ### Rotation by a right angle -/

/-- Rotation by `π/2`. -/
noncomputable def rotJ : Plane ≃ₗᵢ[ℝ] Plane :=
  LinearIsometry.toLinearIsometryEquiv
    { toFun := fun v => !₂[-(v 1), v 0]
      map_add' := fun x y => by ext i; fin_cases i <;> simp; ring
      map_smul' := fun r x => by ext i; fin_cases i <;> simp
      norm_map' := fun v => by
        refine (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp ?_
        rw [norm_sq_coord, norm_sq_coord]
        simp; ring } rfl

lemma rotJ_apply0 (v : Plane) : rotJ v 0 = -(v 1) := by
  change (!₂[-(v 1), v 0] : Plane) 0 = _; simp

lemma rotJ_apply1 (v : Plane) : rotJ v 1 = v 0 := by
  change (!₂[-(v 1), v 0] : Plane) 1 = _; simp

lemma inner_coord (x v : Plane) : inner ℝ x v = x 0 * v 0 + x 1 * v 1 := by
  rw [PiLp.inner_apply]
  simp only [Fin.sum_univ_two, RCLike.inner_apply, conj_trivial]
  ring

lemma inner_sq_add_rot (x v : Plane) :
    inner ℝ x v ^ 2 + inner ℝ x (rotJ v) ^ 2 = ‖x‖ ^ 2 * ‖v‖ ^ 2 := by
  rw [inner_coord, inner_coord, rotJ_apply0, rotJ_apply1, norm_sq_coord, norm_sq_coord]
  ring

/-! ### The four point inequality -/

lemma inv_cube_pair {a t : ℝ} (ha : 0 < a) (ht : |t| < a) :
    2 * (a ^ 3)⁻¹ + 12 * t ^ 2 * (a ^ 5)⁻¹ ≤ ((a + t) ^ 3)⁻¹ + ((a - t) ^ 3)⁻¹ := by
  obtain ⟨h1, h2⟩ := abs_lt.mp ht
  have p1 : 0 < a + t := by linarith
  have p2 : 0 < a - t := by linarith
  have e1 : ((a + t) ^ 3)⁻¹ + ((a - t) ^ 3)⁻¹ =
      (2 * a ^ 3 + 6 * a * t ^ 2) / ((a + t) ^ 3 * (a - t) ^ 3) := by
    field_simp; ring
  have e2 : 2 * (a ^ 3)⁻¹ + 12 * t ^ 2 * (a ^ 5)⁻¹ = (2 * a ^ 2 + 12 * t ^ 2) / a ^ 5 := by
    field_simp
  rw [e1, e2, div_le_div_iff₀ (by positivity) (by positivity)]
  have hs : t ^ 2 ≤ a ^ 2 := by
    rw [← sq_abs t]; exact pow_le_pow_left₀ (abs_nonneg _) ht.le 2
  -- `(2a³+6at²)a⁵ - (2a²+12t²)(a²-t²)³` as a polynomial in `a²`, `t²`
  have key : 0 ≤ (2 * a ^ 3 + 6 * a * t ^ 2) * a ^ 5 -
      (2 * a ^ 2 + 12 * t ^ 2) * ((a + t) ^ 3 * (a - t) ^ 3) := by
    have e : (2 * a ^ 3 + 6 * a * t ^ 2) * a ^ 5 -
        (2 * a ^ 2 + 12 * t ^ 2) * ((a + t) ^ 3 * (a - t) ^ 3) =
        t ^ 4 * (30 * a ^ 4 - 34 * a ^ 2 * t ^ 2 + 12 * t ^ 4) := by ring
    rw [e]
    refine mul_nonneg (by positivity) ?_
    nlinarith [sq_nonneg (17 * a ^ 2 - 12 * t ^ 2), sq_nonneg (a ^ 2)]
  linarith

lemma four_point {x v : Plane} (hx : x ≠ 0) (hv : ‖v‖ ≤ ‖x‖ / 2) :
    4 * (‖x‖ ^ 6)⁻¹ ≤ (‖x + v‖ ^ 6)⁻¹ + (‖x - v‖ ^ 6)⁻¹ +
      ((‖x + rotJ v‖ ^ 6)⁻¹ + (‖x - rotJ v‖ ^ 6)⁻¹) := by
  have hx0 : 0 < ‖x‖ := norm_pos_iff.mpr hx
  set X := ‖x‖ ^ 2 with hX
  set w := ‖v‖ ^ 2 with hw
  set p : ℝ := inner ℝ x v with hp
  set q : ℝ := inner ℝ x (rotJ v) with hq
  have hX0 : 0 < X := by positivity
  have hw0 : 0 ≤ w := by positivity
  have hwX : w ≤ X / 4 := by
    have := pow_le_pow_left₀ (norm_nonneg _) hv 2
    rw [hw, hX]; linarith [show (‖x‖ / 2) ^ 2 = ‖x‖ ^ 2 / 4 by ring]
  have hpq : p ^ 2 + q ^ 2 = X * w := inner_sq_add_rot x v
  have hJ : ‖rotJ v‖ ^ 2 = w := by rw [rotJ.norm_map]
  have n6 : ∀ y : Plane, ‖y‖ ^ 6 = (‖y‖ ^ 2) ^ 3 := fun y => by rw [← pow_mul]
  have a1 : ‖x + v‖ ^ 2 = (X + w) + 2 * p := by rw [norm_add_sq_real]; ring
  have a2 : ‖x - v‖ ^ 2 = (X + w) - 2 * p := by rw [norm_sub_sq_real]; ring
  have a3 : ‖x + rotJ v‖ ^ 2 = (X + w) + 2 * q := by rw [norm_add_sq_real, hJ]; ring
  have a4 : ‖x - rotJ v‖ ^ 2 = (X + w) - 2 * q := by rw [norm_sub_sq_real, hJ]; ring
  rw [n6 x, n6 (x + v), n6 (x - v), n6 (x + rotJ v), n6 (x - rotJ v), a1, a2, a3, a4, ← hX]
  set a := X + w with ha
  have ha0 : 0 < a := by positivity
  have hlt : ∀ t : ℝ, t ^ 2 ≤ X * w → |2 * t| < a := by
    intro t ht
    refine abs_lt_of_sq_lt_sq ?_ ha0.le
    have h1 : (2 * t) ^ 2 ≤ 4 * (X * w) := by nlinarith
    have h2 : 4 * (X * w) < a ^ 2 := by
      have : a ^ 2 - 4 * (X * w) = (X - w) ^ 2 := by rw [ha]; ring
      have h3 : 0 < (X - w) ^ 2 := by
        have : 0 < X - w := by linarith
        positivity
      linarith
    linarith
  have b1 := inv_cube_pair ha0 (hlt p (by nlinarith [sq_nonneg q]))
  have b2 := inv_cube_pair ha0 (hlt q (by nlinarith [sq_nonneg p]))
  refine le_trans ?_ (add_le_add b1 b2)
  have e : 2 * (a ^ 3)⁻¹ + 12 * (2 * p) ^ 2 * (a ^ 5)⁻¹ +
      (2 * (a ^ 3)⁻¹ + 12 * (2 * q) ^ 2 * (a ^ 5)⁻¹) =
      (4 * a ^ 2 + 48 * (p ^ 2 + q ^ 2)) / a ^ 5 := by
    field_simp; ring
  rw [e, hpq, ← div_eq_mul_inv, div_le_div_iff₀ (by positivity) (by positivity)]
  -- `(X+w)⁵ ≤ X³((X+w)² + 12Xw)` for `0 ≤ w ≤ X/4`
  have key : 0 ≤ w * (9 * X ^ 4 - 9 * X ^ 3 * w - 10 * X ^ 2 * w ^ 2 - 5 * X * w ^ 3 - w ^ 4) := by
    refine mul_nonneg hw0 ?_
    have c1 : X ^ 3 * w ≤ X ^ 3 * (X / 4) := mul_le_mul_of_nonneg_left hwX (by positivity)
    have c2 : X ^ 2 * w ^ 2 ≤ X ^ 2 * (X / 4) ^ 2 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hw0 hwX 2) (by positivity)
    have c3 : X * w ^ 3 ≤ X * (X / 4) ^ 3 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hw0 hwX 3) hX0.le
    have c4 : w ^ 4 ≤ (X / 4) ^ 4 := pow_le_pow_left₀ hw0 hwX 4
    have c5 : 0 < X ^ 4 := by positivity
    nlinarith
  have e2 : (4 * a ^ 2 + 48 * (X * w)) * X ^ 3 - 4 * a ^ 5 =
      4 * (w * (9 * X ^ 4 - 9 * X ^ 3 * w - 10 * X ^ 2 * w ^ 2 - 5 * X * w ^ 3 - w ^ 4)) := by
    rw [ha]; ring
  linarith

/-! ### Areas -/

lemma volume_ball_plane (x : Plane) {r : ℝ} (hr : 0 ≤ r) :
    volume.real (ball x r) = π * r ^ 2 := by
  rw [measureReal_def, EuclideanSpace.volume_ball_fin_two, ENNReal.toReal_mul,
    ENNReal.toReal_pow, ENNReal.toReal_ofReal hr]
  simp [mul_comm, Real.pi_pos.le]

/-- At most `(1 + 2r/ρ)²` points with mutual distances at least `ρ` in a disc of radius `r`. -/
theorem card_le_disc {ι : Type*} {ρ r : ℝ} (hρ : 0 < ρ) (hr : 0 ≤ r) (S : Finset ι)
    (y : ι → Plane) (hS : Sep ρ y S) (z : Plane) (hz : ∀ i ∈ S, ‖y i - z‖ ≤ r) :
    (S.card : ℝ) ≤ (1 + 2 * r / ρ) ^ 2 := by
  classical
  have hdisj : (S : Set ι).PairwiseDisjoint fun i => ball (y i) (ρ / 2) := by
    intro i hi j hj hij
    refine ball_disjoint_ball ?_
    rw [dist_eq_norm, add_halves]
    exact hS i hi j hj hij
  have hsub : (⋃ i ∈ S, ball (y i) (ρ / 2)) ⊆ ball z (r + ρ) := by
    intro v hv
    obtain ⟨i, hi, hv⟩ := mem_iUnion₂.mp hv
    rw [mem_ball, dist_eq_norm] at hv ⊢
    have := norm_sub_le_norm_sub_add_norm_sub v (y i) z
    linarith [hz i hi]
  have hsub' : (⋃ i ∈ S, ball (y i) (ρ / 2)) ⊆ ball z (r + ρ / 2) := by
    intro v hv
    obtain ⟨i, hi, hv⟩ := mem_iUnion₂.mp hv
    rw [mem_ball, dist_eq_norm] at hv ⊢
    have := norm_sub_le_norm_sub_add_norm_sub v (y i) z
    linarith [hz i hi]
  have h1 : volume.real (⋃ i ∈ S, ball (y i) (ρ / 2)) = S.card * (π * (ρ / 2) ^ 2) := by
    rw [measureReal_biUnion_finset hdisj (fun i _ => measurableSet_ball)
      (fun i _ => measure_ball_lt_top.ne)]
    rw [Finset.sum_congr rfl fun i _ => volume_ball_plane (y i) (by positivity : 0 ≤ ρ / 2),
      Finset.sum_const, nsmul_eq_mul]
  have h2 := measureReal_mono (μ := volume) hsub' measure_ball_lt_top.ne
  rw [h1, volume_ball_plane z (by positivity)] at h2
  have e : (1 + 2 * r / ρ) ^ 2 = (r + ρ / 2) ^ 2 / (ρ / 2) ^ 2 := by
    rw [← div_pow]; congr 1; field_simp; ring
  rw [e, le_div_iff₀ (by positivity)]
  have hpi := Real.pi_pos
  nlinarith

/-- The cut-off profile `r⁻⁶ 1_{r > c}`. -/
noncomputable def cut6 (c r : ℝ) : ℝ := (Ioi c).indicator (fun r => (r ^ 6)⁻¹) r

lemma cut6_nonneg {c : ℝ} (r : ℝ) : 0 ≤ cut6 c r :=
  indicator_nonneg (fun r _ => inv_nonneg.mpr (by positivity)) r

lemma cut6_radial_eq {c : ℝ} (hc : 0 < c) :
    EqOn (fun r : ℝ => r ^ (2 - 1) • cut6 c r)
      ((Ioi c).indicator fun r : ℝ => r ^ (-5 : ℝ)) (Ioi 0) := by
  intro r hr
  have hr0 : 0 < r := hr
  by_cases h : c < r
  · have h' : r ∈ Ioi c := h
    simp only [cut6, indicator_of_mem h', smul_eq_mul]
    have e : r ^ (-5 : ℝ) = (r ^ 5)⁻¹ := by
      rw [show (-5 : ℝ) = -((5 : ℕ) : ℝ) by norm_num, Real.rpow_neg hr0.le, Real.rpow_natCast]
    rw [e, show (2 : ℕ) - 1 = 1 from rfl, pow_one]; field_simp
  · have h' : r ∉ Ioi c := h
    simp only [cut6, indicator_of_notMem h', smul_zero]

lemma integrable_cut6 {c : ℝ} (hc : 0 < c) : Integrable (fun v : Plane => cut6 c ‖v‖) := by
  have h2 : IntegrableOn (fun r : ℝ => r ^ (2 - 1) • cut6 c r) (Ioi 0) := by
    refine IntegrableOn.congr_fun ?_ (cut6_radial_eq hc).symm measurableSet_Ioi
    exact ((integrableOn_Ioi_rpow_of_lt (by norm_num : (-5 : ℝ) < -1) hc).integrable_indicator
      measurableSet_Ioi).integrableOn
  have := (integrable_fun_norm_addHaar (μ := (volume : Measure Plane)) (f := cut6 c)).mpr
  rw [finrank_euclideanSpace_fin] at this
  exact this h2

lemma integral_cut6 {c : ℝ} (hc : 0 < c) : ∫ v : Plane, cut6 c ‖v‖ = π / (2 * c ^ 4) := by
  rw [integral_fun_norm_addHaar (volume : Measure Plane) (cut6 c), finrank_euclideanSpace_fin,
    setIntegral_congr_fun measurableSet_Ioi (cut6_radial_eq hc),
    setIntegral_indicator measurableSet_Ioi]
  have e : Ioi (0 : ℝ) ∩ Ioi c = Ioi c := inter_eq_right.mpr (Ioi_subset_Ioi hc.le)
  rw [e, integral_Ioi_rpow_of_lt (by norm_num : (-5 : ℝ) < -1) hc,
    volume_ball_plane (0 : Plane) zero_le_one]
  have e2 : c ^ ((-5 : ℝ) + 1) = (c ^ 4)⁻¹ := by
    rw [show (-5 : ℝ) + 1 = -((4 : ℕ) : ℝ) by norm_num, Real.rpow_neg hc.le, Real.rpow_natCast]
  rw [e2]
  simp only [smul_eq_mul, nsmul_eq_mul]
  field_simp
  norm_num

/-- Mean value inequality for `|v|⁻⁶` on a disc of radius `δ ≤ |x|/2`. -/
lemma mean_value {x : Plane} {δ c : ℝ} (hδ : 0 < δ) (hx : 2 * δ ≤ ‖x‖) (hc : 0 < c)
    (hcx : c + δ ≤ ‖x‖) :
    π * δ ^ 2 * (‖x‖ ^ 6)⁻¹ ≤ ∫ v in ball x δ, cut6 c ‖v‖ := by
  have hx0 : x ≠ 0 := norm_pos_iff.mp (by linarith)
  set F : Plane → ℝ := fun v => cut6 c ‖v‖ with hF
  have hFi : Integrable F := integrable_cut6 hc
  -- integral over the translated ball, and its images under rotations
  have shift : ∫ v in ball x δ, F v = ∫ v in ball (0 : Plane) δ, F (x + v) := by
    have h := (measurePreserving_add_left (volume : Measure Plane) x).setIntegral_preimage_emb
      (measurableEmbedding_addLeft x) F (ball x δ)
    rw [← h]
    congr 2
    ext v
    simp [mem_ball, dist_eq_norm]
  have rot : ∀ σ : Plane ≃ₗᵢ[ℝ] Plane,
      ∫ v in ball (0 : Plane) δ, F (x + σ v) = ∫ v in ball (0 : Plane) δ, F (x + v) := by
    intro σ
    have h := σ.measurePreserving.setIntegral_preimage_emb σ.toMeasurableEquiv.measurableEmbedding
      (fun v => F (x + v)) (ball 0 δ)
    rw [← h]
    congr 2
    ext v
    simp [mem_ball, dist_eq_norm]
  have hti : ∀ σ : Plane ≃ₗᵢ[ℝ] Plane, Integrable (fun v => F (x + σ v)) := by
    intro σ
    have h1 : Integrable (fun v => F (x + v)) := hFi.comp_add_left x
    exact (σ.measurePreserving.integrable_comp_emb σ.toMeasurableEquiv.measurableEmbedding).mpr h1
  set N : Plane ≃ₗᵢ[ℝ] Plane := LinearIsometryEquiv.neg ℝ with hN
  have i1 := rot (LinearIsometryEquiv.refl ℝ Plane)
  have i2 := rot N
  have i3 := rot rotJ
  have i4 := rot (rotJ.trans N)
  have t1 := (hti (LinearIsometryEquiv.refl ℝ Plane)).integrableOn (s := ball (0 : Plane) δ)
  have t2 := (hti N).integrableOn (s := ball (0 : Plane) δ)
  have t3 := (hti rotJ).integrableOn (s := ball (0 : Plane) δ)
  have t4 := (hti (rotJ.trans N)).integrableOn (s := ball (0 : Plane) δ)
  have hsum : 4 * ∫ v in ball (0 : Plane) δ, F (x + v) =
      ∫ v in ball (0 : Plane) δ, ((F (x + LinearIsometryEquiv.refl ℝ Plane v) + F (x + N v)) +
        (F (x + rotJ v) + F (x + (rotJ.trans N) v))) := by
    have a1 := integral_add (μ := volume.restrict (ball (0 : Plane) δ)) (t1.add t2) (t3.add t4)
    have a2 := integral_add (μ := volume.restrict (ball (0 : Plane) δ)) t1 t2
    have a3 := integral_add (μ := volume.restrict (ball (0 : Plane) δ)) t3 t4
    simp only [Pi.add_apply] at a1
    rw [a1, a2, a3, i1, i2, i3, i4]; ring
  have hlow : ∫ _v in ball (0 : Plane) δ, 4 * (‖x‖ ^ 6)⁻¹ ≤
      ∫ v in ball (0 : Plane) δ, ((F (x + LinearIsometryEquiv.refl ℝ Plane v) + F (x + N v)) +
        (F (x + rotJ v) + F (x + (rotJ.trans N) v))) := by
    refine setIntegral_mono_on (integrableOn_const measure_ball_lt_top.ne)
      ((t1.add t2).add (t3.add t4)) measurableSet_ball fun v hv => ?_
    have hv' : ‖v‖ < δ := by simpa [mem_ball, dist_eq_norm] using hv
    have hval : ∀ u : Plane, ‖u‖ < δ → F (x + u) = (‖x + u‖ ^ 6)⁻¹ := by
      intro u hu
      have h1 : c < ‖x + u‖ := by
        have := norm_sub_norm_le x (-u)
        rw [norm_neg, sub_neg_eq_add] at this
        linarith
      have h2 : ‖x + u‖ ∈ Ioi c := h1
      simp only [hF, cut6, indicator_of_mem h2]
    have e1 : N v = -v := rfl
    have e2 : (rotJ.trans N) v = -(rotJ v) := rfl
    have e3 : LinearIsometryEquiv.refl ℝ Plane v = v := rfl
    rw [e1, e2, e3, hval v hv', hval (-v) (by rwa [norm_neg]),
      hval (rotJ v) (by rwa [rotJ.norm_map]),
      hval (-(rotJ v)) (by rwa [norm_neg, rotJ.norm_map]), ← sub_eq_add_neg, ← sub_eq_add_neg]
    exact four_point hx0 (by linarith)
  rw [setIntegral_const, volume_ball_plane _ hδ.le, smul_eq_mul, ← hsum] at hlow
  change _ ≤ ∫ v in ball x δ, F v
  rw [shift]
  linarith

/-- `∑ |y - z|⁻⁶ ≤ 2 / (ρ² (R - ρ/2)⁴)` over a `ρ`-separated set at distance `≥ R ≥ ρ`. -/
theorem sum_inv_six_le {ι : Type*} {ρ R : ℝ} (hρ : 0 < ρ) (hR : ρ ≤ R) (S : Finset ι)
    (y : ι → Plane) (hS : Sep ρ y S) (z : Plane) (hz : ∀ i ∈ S, R ≤ ‖y i - z‖) :
    ∑ i ∈ S, (‖y i - z‖ ^ 6)⁻¹ ≤ 2 / (ρ ^ 2 * (R - ρ / 2) ^ 4) := by
  classical
  set δ := ρ / 2 with hδ
  set c := R - δ with hc
  have hδ0 : 0 < δ := by positivity
  have hc0 : 0 < c := by rw [hc, hδ]; linarith
  have hdisj : (S : Set ι).PairwiseDisjoint fun i => ball (y i - z) δ := by
    intro i hi j hj hij
    refine ball_disjoint_ball ?_
    rw [dist_eq_norm, sub_sub_sub_cancel_right, hδ, add_halves]
    exact hS i hi j hj hij
  have h1 : ∑ i ∈ S, π * δ ^ 2 * (‖y i - z‖ ^ 6)⁻¹ ≤
      ∑ i ∈ S, ∫ v in ball (y i - z) δ, cut6 c ‖v‖ :=
    Finset.sum_le_sum fun i hi => mean_value hδ0
      (by have := hz i hi; rw [hδ]; linarith) hc0 (by have := hz i hi; rw [hc]; linarith)
  have hi := integrable_cut6 hc0
  rw [← integral_biUnion_finset S (fun i _ => measurableSet_ball) hdisj
    (fun i _ => hi.integrableOn), ← Finset.mul_sum] at h1
  have h2 := h1.trans (setIntegral_le_integral hi
    (Filter.Eventually.of_forall fun v => cut6_nonneg _))
  rw [integral_cut6 hc0] at h2
  have hpi := Real.pi_pos
  have e : 2 / (ρ ^ 2 * c ^ 4) = π / (2 * c ^ 4) / (π * δ ^ 2) := by
    rw [hδ]; field_simp
  rw [e, le_div_iff₀ (by positivity)]
  linarith

end LJ.Local
