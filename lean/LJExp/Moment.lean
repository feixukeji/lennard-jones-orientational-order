import LJExp.Shift
import LJExp.Second
import LJExp.Cutoff

/-!
# Local energy moments

`E ∑_{x ∈ X ∩ Q} (1 + ∑_{y ∈ X, y ≠ x} (|x - y|^{-m} + |x - y|^{-n})) ≤ C` for every unit square
`Q` of the grid, uniformly in the Gibbs state at fixed `β` and `μ`.  This replaces the bound for the
second factorial density in the paper.
-/

open MeasureTheory Set Filter
open scoped ENNReal

namespace LJ.Exp

open LJ LJ.Local

variable {m n β μ : ℝ} {P : Measure Config}

/-- `κ t² ≤ θ t^p + C`. -/
lemma sq_le_rpow {θ κ p : ℝ} (hθ : 0 < θ) (hκ : 0 ≤ κ) (hp : 2 < p) : ∃ C : ℝ, 0 < C ∧
    ∀ t : ℝ, 0 ≤ t → κ * t ^ 2 ≤ θ * t ^ p + C := by
  obtain ⟨K, hK⟩ := eventually_atTop.mp
    ((tendsto_rpow_atTop (show 0 < p - 2 by linarith)).eventually_ge_atTop (κ / θ))
  refine ⟨κ * max K 1 ^ 2 + 1, by positivity, fun t ht => ?_⟩
  have hkp : 0 ≤ θ * t ^ p := by positivity
  rcases le_total (max K 1) t with h | h
  · have ht0 : 0 < t := lt_of_lt_of_le (by positivity) h
    have h1 := hK t ((le_max_left _ _).trans h)
    rw [div_le_iff₀ hθ] at h1
    have h2 : t ^ p = t ^ (p - 2) * t ^ 2 := by
      rw [← Real.rpow_natCast t 2, ← Real.rpow_add ht0]
      congr 1; push_cast; ring
    have h3 := mul_le_mul_of_nonneg_right h1 (sq_nonneg t)
    have h4 : 0 ≤ κ * max K 1 ^ 2 := by positivity
    rw [h2]; nlinarith
  · have h1 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ht h 2) hκ
    linarith

/-- Gaussian moments of the weighted counts. -/
theorem exp_sqL (hn : 2 < n) (hm : n < m) (hβ : 0 < β) (μ : ℝ) {κ : ℝ} (hκ : 0 ≤ κ) :
    ∃ C : ℝ, 0 < C ∧ ∀ P : Measure Config, IsLocal m n β μ P → ∀ i,
      ∫⁻ S, ENNReal.ofReal (Real.exp (κ * (Tf n S i).toReal ^ 2)) ∂P ≤ ENNReal.ofReal C := by
  obtain ⟨θ, C, hθ, hC, h⟩ := exp_countsL hn hm (abs_nonneg μ)
  obtain ⟨C₁, hC₁, h1⟩ := sq_le_rpow (θ := θ * β) (κ := κ) (p := 1 + m / 2) (by positivity) hκ
    (by linarith)
  refine ⟨Real.exp C₁ * (C * Real.exp (C * β)), by positivity, fun P hP i => ?_⟩
  have h2 : ∀ S, ENNReal.ofReal (Real.exp (κ * (Tf n S i).toReal ^ 2)) ≤
      ENNReal.ofReal (Real.exp C₁) *
        ENNReal.ofReal (Real.exp (θ * β * (Tf n S i).toReal ^ (1 + m / 2))) := by
    intro S
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
    refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_)
    linarith [h1 _ (ENNReal.toReal_nonneg (a := Tf n S i))]
  refine (lintegral_mono h2).trans ?_
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ENNReal.ofReal_mul (Real.exp_pos _).le]
  exact mul_le_mul_right (h β μ P hβ le_rfl hP i) _

theorem exp_sq (hn : 2 < n) (hm : n < m) (hβ : 0 < β) (μ : ℝ) {κ : ℝ} (hκ : 0 ≤ κ) :
    ∃ C : ℝ, 0 < C ∧ ∀ P : Measure Config, IsGibbs m n β μ P → ∀ i,
      ∫⁻ S, ENNReal.ofReal (Real.exp (κ * (Tf n S i).toReal ^ 2)) ∂P ≤ ENNReal.ofReal C := by
  obtain ⟨C, hC, h⟩ := exp_sqL hn hm hβ μ hκ
  exact ⟨C, hC, fun P hP i => h P (hP.isLocal hn hm) i⟩

/-- A bound for expectations with a bound which depends on the configuration. -/
theorem dlr_bound' {z : Plane} {s : ℝ} (hs : 0 < s) (hd : DLRat m n β μ P z s)
    {f H : Config → ℝ≥0∞} (hf : Measurable f)
    (h : ∀ᵐ S ∂P, H S ≠ ⊤ ∧ ∀ N, ∀ᵐ x : Fin N → Plane, (∀ i, x i ∈ Local.square z s) →
      gWeight m n β μ (S.out (Local.square z s)) x * f ((S.out (Local.square z s)).add x) ≤ H S) :
    ∫⁻ S, f S ∂P ≤ ENNReal.ofReal (Real.exp (s ^ 2)) * ∫⁻ S, H S ∂P := by
  have hv : volume (Local.square z s) ≠ ⊤ := by
    rw [volume_square z hs.le]; exact ENNReal.ofReal_ne_top
  rw [hd f hf, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono_ae ?_
  filter_upwards [h] with S hS
  set ξ := S.out (Local.square z s) with hξ
  have h1 : poissonInt (Local.square z s) (fun _ x => gWeight m n β μ ξ x * f (ξ.add x)) ≤ H S := by
    refine (poissonInt_mono_ae (measurableSet_square z s) hS.2).trans (le_of_eq ?_)
    have := poissonInt_const_mul (Λ := Local.square z s) hS.1 (fun _ _ => 1)
    simp only [mul_one] at this
    rw [this, poissonInt_one hv, mul_one]
  have h2 : (partG m n β μ (Local.square z s) ξ)⁻¹ ≤ ENNReal.ofReal (Real.exp (s ^ 2)) := by
    have := ENNReal.inv_le_inv.mpr (partG_ge m n β μ (Local.square z s) ξ)
    rwa [volume_square z hs.le, ENNReal.toReal_ofReal (by positivity),
      ← ENNReal.ofReal_inv_of_pos (Real.exp_pos _), Real.exp_neg, inv_inv] at this
  exact mul_le_mul' h2 h1

/-! ### Pairs in a square -/

/-- `2 r^{-m} + 1`. -/
noncomputable def hh (m r : ℝ) : ℝ := 2 * r ^ (-m) + 1

/-- The sum of `2 |x - y|^{-m} + 1` over the ordered pairs in the square. -/
noncomputable def Um (m : ℝ) (L : ℕ) (S : Config) : ℝ≥0∞ :=
  open Classical in
  ∫⁻ a in box L, ∫⁻ b in box L, (if b = a then 0 else ENNReal.ofReal (hh m (dist a b))) ∂S.meas ∂S.meas

lemma measurable_pairFun {h : ℝ → ℝ} (hh : Measurable h) :
    Measurable fun p : (Config × Plane) × Plane =>
      open Classical in if p.2 = p.1.2 then (0 : ℝ≥0∞) else ENNReal.ofReal (h (dist p.1.2 p.2)) := by
  classical
  refine Measurable.ite (measurableSet_eq_fun measurable_snd measurable_fst.snd) measurable_const ?_
  exact (hh.comp (measurable_fst.snd.dist measurable_snd)).ennreal_ofReal

lemma measurable_Um (m : ℝ) (L : ℕ) : Measurable (Um m L) := by
  have hmh : Measurable (hh m) := ((measurable_id.pow_const (-m)).const_mul 2).add_const 1
  have h1 := Config.measurable_setLIntegral (α := Config × Plane) (c := Prod.fst) measurable_fst
    (f := fun q b => open Classical in if b = q.2 then (0 : ℝ≥0∞) else ENNReal.ofReal (hh m (dist q.2 b)))
    (measurable_pairFun hmh) (measurableSet_box L)
  exact Config.measurable_setLIntegral (α := Config) (c := id) measurable_id
    (f := fun S a => ∫⁻ b in box L, (open Classical in if b = a then (0 : ℝ≥0∞) else
      ENNReal.ofReal (hh m (dist a b))) ∂S.meas) h1 (measurableSet_box L)

lemma Um_add (S : Config) (L : ℕ) {N : ℕ} {x : Fin N → Plane} (hxi : Function.Injective x)
    (hx : ∀ k, x k ∈ box L) : Um m L ((S.out (box L)).add x) =
      ENNReal.ofReal (∑ i, ∑ j, if i = j then 0 else hh m (dist (x i) (x j))) := by
  classical
  have h0 : ∀ i j : Fin N, 0 ≤ if i = j then 0 else hh m (dist (x i) (x j)) := by
    intro i j; split_ifs
    · exact le_rfl
    · unfold hh; positivity
  unfold Um
  rw [S.setLIntegral_add (measurableSet_box L) hxi hx,
    ENNReal.ofReal_sum_of_nonneg fun i _ => Finset.sum_nonneg fun j _ => h0 i j]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [S.setLIntegral_add (measurableSet_box L) hxi hx, ENNReal.ofReal_sum_of_nonneg fun j _ => h0 i j]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases hij : i = j
  · subst hij; simp
  · rw [if_neg hij, if_neg fun h => hij (hxi h).symm]

/-- The energy in a square controls the sum of `|x - y|^{-m}` and a Gaussian in the exterior count. -/
lemma energy_Um (hn : 2 < n) (hm : n < m) (μ : ℝ) (L : ℕ) : ∃ A κ : ℝ, 0 < A ∧ 0 < κ ∧
    ∀ (ξ : Config), Tf n ξ 0 ≠ ⊤ → ∀ (N : ℕ) (x : Fin N → Plane), Function.Injective x →
      (∀ k, x k ∈ box L) → ∀ β : ℝ, 0 ≤ β →
      gWeight m n β μ ξ x ≤ ENNReal.ofReal (Real.exp (-(β * (A *
        ∑ i, ∑ j, if i = j then 0 else hh m (dist (x i) (x j)))) +
          β * (κ * (1 + (Tf n ξ 0).toReal ^ 2)))) := by
  classical
  obtain ⟨c₀, C₀, hc₀, hC₀, hV⟩ := V_ge_pow hn hm
  obtain ⟨c, C, hc, hC, hE⟩ := super_global hn hm
  obtain ⟨D, hD, hD1, -⟩ := V_bounds hn hm
  have hn0 : (0 : ℝ) ≤ n := by linarith
  set q : ℝ := ((boxR L).card : ℝ) with hq
  have hq1 : 1 ≤ q := by
    have : 0 < (boxR L).card := Finset.card_pos.mpr ⟨0, by simp [boxR]⟩
    rw [hq]; exact_mod_cast this
  set B : ℝ := D * (5 ^ n * (1 + 2 * L) ^ n) with hB
  have hB0 : 0 < B := by positivity
  obtain ⟨C₂, hC₂, hsq⟩ := sq_le_pow (c := c / 2) (C₁ := (c₀ / 8 + C₀ / 4) * q + 1) (p := 1 + m / 2)
    (by positivity) (by positivity) (by linarith)
  set C₃ : ℝ := C₂ + C / 2 + |μ| with hC₃
  have hC₃0 : 0 < C₃ := by positivity
  refine ⟨c₀ / 8, q * (B ^ 2 + C₃ ^ 2), by positivity, by positivity,
    fun ξ hT N x hxi hx β hβ => ?_⟩
  set t := (Tf n ξ 0).toReal with ht
  have ht0 : 0 ≤ t := ENNReal.toReal_nonneg
  -- the exterior field
  have hnb : ∀ k, nb n ξ (x k) ≤ ENNReal.ofReal (5 ^ n * (1 + 2 * L) ^ n * t) := by
    intro k
    have hr := mem_box.mp (hx k)
    have hnorm : ‖intPt (idx (x k))‖ ≤ 2 * L := by
      refine norm_le_of_coord fun i => ?_
      rw [boxR, Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc] at hr
      have key : ∀ a : ℤ, -(L : ℤ) ≤ a ∧ a ≤ L → |(a : ℝ)| ≤ L := fun a ha =>
        abs_le.mpr ⟨by exact_mod_cast ha.1, by exact_mod_cast ha.2⟩
      fin_cases i
      · simpa [intPt] using key _ hr.1
      · simpa [intPt] using key _ hr.2
    calc nb n ξ (x k) ≤ ENNReal.ofReal (5 ^ n) * Tf n ξ (idx (x k)) :=
          nb_le_Tf hn0 ξ (mem_cell_idx (x k))
      _ ≤ ENNReal.ofReal (5 ^ n) * (ENNReal.ofReal ((1 + 2 * L) ^ n) * ENNReal.ofReal t) := by
          refine mul_le_mul_right ((Tf_le_Tf_zero hn0 ξ _).trans (mul_le_mul' ?_ ?_)) _
          · exact ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow (by positivity) (by linarith) hn0)
          · rw [ht, ENNReal.ofReal_toReal hT]
      _ = _ := by
          rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity), mul_assoc]
  have hnt : ∀ k, nb n ξ (x k) ≠ ⊤ := fun k => ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hnb k)
  unfold gWeight
  rw [if_pos fun k => (summable_iff hn hm ξ (x k)).mpr (hnt k)]
  refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_)
  have h1 : ∀ k, -(B * t) ≤ ∑' y : ξ.1, Gen.V m n (dist (x k) y.1) := by
    intro k
    refine le_trans ?_ (inter_ge hn hm hD1 (hnt k))
    have := mul_le_mul_of_nonneg_left (ENNReal.toReal_le_of_le_ofReal (by positivity) (hnb k)) hD.le
    rw [hB]; linarith
  have h2 := Finset.sum_le_sum fun k (_ : k ∈ Finset.univ) => h1 k
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h2
  have hR : ∀ k, idx (x k) ∈ boxR L := fun k => mem_box.mp (hx k)
  have h3 := hE N x hxi (boxR L) hR
  have hN : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  set W := ∑ k, ∑' y : ξ.1, Gen.V m n (dist (x k) y.1) with hW
  -- the pairs
  set u := ∑ i, ∑ j, if i = j then 0 else hh m (dist (x i) (x j)) with hu
  have h4 : c₀ / 2 * u - (c₀ / 2 + C₀) * (N : ℝ) ^ 2 ≤ 2 * Gen.energy m n x := by
    have hterm : ∀ i j : Fin N, c₀ / 2 * (if i = j then 0 else hh m (dist (x i) (x j))) -
        (c₀ / 2 + C₀) ≤ if i = j then (0 : ℝ) else Gen.V m n (dist (x i) (x j)) := by
      intro i j
      by_cases hij : i = j
      · rw [if_pos hij, if_pos hij]; linarith
      · rw [if_neg hij, if_neg hij]
        have := hV _ (dist_pos.mpr fun e => hij (hxi e))
        unfold hh; linarith
    have hs := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) =>
      Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) => hterm i j
    rw [Gen.sum_offdiag_eq_two_energy] at hs
    simp only [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul] at hs
    rw [← hu] at hs
    nlinarith
  -- the squares
  have h5 : (N : ℝ) ^ 2 ≤ q * ∑ r ∈ boxR L, (num x r : ℝ) ^ 2 := by
    have := sq_sum_le_card_mul_sum_sq (s := boxR L) (f := fun r => (num x r : ℝ))
    rwa [sum_num hR] at this
  have h6 := Finset.sum_le_sum fun r (_ : r ∈ boxR L) => hsq (num x r)
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum, sum_num hR] at h6
  set Q := ∑ r ∈ boxR L, (num x r : ℝ) ^ 2 with hQ
  have hQ0 : 0 ≤ Q := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have h7 : μ * N ≤ |μ| * N := mul_le_mul_of_nonneg_right (le_abs_self μ) hN
  have h8 : (c₀ / 8 + C₀ / 4) * (N : ℝ) ^ 2 ≤ (c₀ / 8 + C₀ / 4) * (q * Q) :=
    mul_le_mul_of_nonneg_left h5 (by positivity)
  have h9 : (B * t + C₃) * N ≤ Q + q * (B ^ 2 + C₃ ^ 2) * (1 + t ^ 2) := by
    have hq0 : 0 < q := by linarith
    have a1 : (B * t + C₃) * N ≤ (N : ℝ) ^ 2 / q + q * (B * t + C₃) ^ 2 := by
      have a2 : 0 ≤ ((N : ℝ) - q * (B * t + C₃)) ^ 2 / q := by positivity
      have a3 : ((N : ℝ) - q * (B * t + C₃)) ^ 2 / q =
          (N : ℝ) ^ 2 / q - 2 * ((B * t + C₃) * N) + q * (B * t + C₃) ^ 2 := by
        field_simp
        ring
      have a4 : 0 ≤ (B * t + C₃) * N := by positivity
      linarith
    have a5 : (N : ℝ) ^ 2 / q ≤ Q := by rw [div_le_iff₀ hq0]; linarith
    have a6 : (B * t + C₃) ^ 2 ≤ (B ^ 2 + C₃ ^ 2) * (1 + t ^ 2) := by
      nlinarith [sq_nonneg (B - C₃ * t)]
    have a7 := mul_le_mul_of_nonneg_left a6 hq0.le
    linarith
  have h10 : c₀ / 8 * u - q * (B ^ 2 + C₃ ^ 2) * (1 + t ^ 2) ≤
      Gen.energy m n x + W - μ * N := by
    have e : C₃ * N = C₂ * N + C / 2 * N + |μ| * N := by rw [hC₃]; ring
    have e2 : ((c₀ / 8 + C₀ / 4) * q + 1) * Q = (c₀ / 8 + C₀ / 4) * (q * Q) + Q := by ring
    rw [e2] at h6
    have e3 : (B * t + C₃) * N = B * t * N + C₃ * N := by ring
    rw [e3, e] at h9
    have e4 : (N : ℝ) * -(B * t) = -(B * t * N) := by ring
    rw [e4] at h2
    linarith
  have h11 := mul_le_mul_of_nonneg_left h10 hβ
  have e5 : β * (c₀ / 8 * u - q * (B ^ 2 + C₃ ^ 2) * (1 + t ^ 2)) =
      β * (c₀ / 8 * u) - β * (q * (B ^ 2 + C₃ ^ 2) * (1 + t ^ 2)) := by ring
  rw [e5] at h11
  linarith

/-- The mean of the sum over pairs in a square. -/
theorem Um_moment (hn : 2 < n) (hm : n < m) (hβ : 0 < β) (μ : ℝ) (L : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ P : Measure Config, IsGibbs m n β μ P →
      ∫⁻ S, Um m L S ∂P ≤ ENNReal.ofReal C := by
  obtain ⟨A, κ, hA, hκ, hw⟩ := energy_Um hn hm μ L
  obtain ⟨C, hC, hexp⟩ := exp_sq hn hm hβ μ (κ := β * κ) (by positivity)
  set K : ℝ := (β * A)⁻¹ * Real.exp (β * κ) with hK
  have hK0 : 0 < K := by positivity
  refine ⟨Real.exp ((2 * L + 1) ^ 2) * (K * C), by positivity, fun P hP => ?_⟩
  have h := dlr_bound' (z := intPt (-(L : ℤ), -(L : ℤ))) (s := 2 * L + 1) (by positivity)
    (hP.dlr _ _ (by positivity)) (measurable_Um m L) (H := fun S => ENNReal.ofReal K *
      ENNReal.ofReal (Real.exp (β * κ * (Tf n S 0).toReal ^ 2))) (by
    filter_upwards [Tf_ne_top hn hm hP 0] with S hS
    refine ⟨ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top, fun N => ?_⟩
    filter_upwards [ae_injective N] with x hxi hx
    change ∀ k, x k ∈ box L at hx
    change gWeight m n β μ (S.out (box L)) x * Um m L ((S.out (box L)).add x) ≤ _
    set ξ := S.out (box L) with hξ
    have hTle : Tf n ξ 0 ≤ Tf n S 0 := by
      refine ENNReal.tsum_le_tsum fun j => mul_le_mul_right ?_ _
      unfold cnt
      rw [hξ, S.meas_out (measurableSet_box L)]
      exact Measure.restrict_apply_le _ _
    have hTξ : Tf n ξ 0 ≠ ⊤ := ne_top_of_le_ne_top hS hTle
    rw [Um_add S L hxi hx]
    set u := ∑ i, ∑ j, if i = j then 0 else hh m (dist (x i) (x j)) with hu
    refine (mul_le_mul_left (hw ξ hTξ N x hxi hx β hβ.le) _).trans ?_
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← ENNReal.ofReal_mul hK0.le]
    refine ENNReal.ofReal_le_ofReal ?_
    have ht : (Tf n ξ 0).toReal ^ 2 ≤ (Tf n S 0).toReal ^ 2 :=
      pow_le_pow_left₀ ENNReal.toReal_nonneg (ENNReal.toReal_mono hS hTle) 2
    have h1 : Real.exp (-(β * (A * u))) * u ≤ (β * A)⁻¹ := by
      have h2 := Real.add_one_le_exp (β * (A * u))
      have h3 : β * (A * u) * Real.exp (-(β * (A * u))) ≤ 1 := by
        rw [Real.exp_neg, ← div_eq_mul_inv, div_le_one (Real.exp_pos _)]; linarith
      rw [← one_div, le_div_iff₀ (by positivity)]
      linarith
    have h4 : Real.exp (β * (κ * (1 + (Tf n ξ 0).toReal ^ 2))) ≤
        Real.exp (β * κ) * Real.exp (β * κ * (Tf n S 0).toReal ^ 2) := by
      rw [← Real.exp_add]
      refine Real.exp_le_exp.mpr ?_
      have := mul_le_mul_of_nonneg_left ht (show 0 ≤ β * κ by positivity)
      linarith
    rw [Real.exp_add]
    calc _ = Real.exp (-(β * (A * u))) * u * Real.exp (β * (κ * (1 + (Tf n ξ 0).toReal ^ 2))) := by
          ring
      _ ≤ (β * A)⁻¹ * (Real.exp (β * κ) * Real.exp (β * κ * (Tf n S 0).toReal ^ 2)) :=
          mul_le_mul h1 h4 (Real.exp_pos _).le (by positivity)
      _ = _ := by rw [hK]; ring)
  refine h.trans ?_
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ENNReal.ofReal_mul (Real.exp_pos _).le,
    ENNReal.ofReal_mul hK0.le]
  exact mul_le_mul_right (mul_le_mul_right (hexp P hP 0) _) _

/-! ### The sum over all neighbours -/

open Classical in
/-- `∑_{y ∈ S, y ≠ x} (|x - y|^{-m} + |x - y|^{-n})`. -/
noncomputable def Ph (m n : ℝ) (S : Config) (x : Plane) : ℝ≥0∞ :=
  ∫⁻ y, (if y = x then 0 else ENNReal.ofReal (psi m n (dist x y))) ∂S.meas

lemma measurable_psi (m n : ℝ) : Measurable (psi m n) :=
  (measurable_id.pow_const (-m)).add (measurable_id.pow_const (-n))

lemma measurable_Ph (m n : ℝ) : Measurable fun q : Config × Plane => Ph m n q.1 q.2 :=
  Config.measurable_lintegral (α := Config × Plane) (c := Prod.fst) measurable_fst
    (f := fun q b => open Classical in if b = q.2 then (0 : ℝ≥0∞) else
      ENNReal.ofReal (psi m n (dist q.2 b))) (measurable_pairFun (measurable_psi m n))

lemma Ph_shift (S : Config) (z x : Plane) : Ph m n (S.shift z) (x + z) = Ph m n S x := by
  unfold Ph
  rw [S.meas_shift]
  simp only [dist_add_right, add_left_inj]

lemma Ph_le (hn : 2 < n) (hm : n < m) (S : Config) {x : Plane} (hx : x ∈ cell 0) :
    Ph m n S x ≤ ∫⁻ b in box 1, (open Classical in
      if b = x then 0 else ENNReal.ofReal (hh m (dist x b))) ∂S.meas +
        ENNReal.ofReal (2 * 2 ^ n) * nb n S x := by
  classical
  have hB := measurableSet_box 1
  have hmk : Measurable fun a : Plane => ENNReal.ofReal (2 * 2 ^ n) * ENNReal.ofReal (kd n (x - a)) :=
    (((measurable_kd n).comp (measurable_const.sub measurable_id)).ennreal_ofReal).const_mul _
  unfold Ph nb
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← lintegral_indicator hB,
    ← lintegral_add_right _ hmk]
  refine lintegral_mono fun y => ?_
  by_cases hyx : y = x
  · rw [if_pos hyx]; exact zero_le
  have hd : 0 < dist x y := dist_pos.mpr fun h => hyx h.symm
  rw [if_neg hyx]
  by_cases hy : y ∈ box 1
  · refine le_trans ?_ le_self_add
    rw [indicator_of_mem hy, if_neg hyx]
    refine ENNReal.ofReal_le_ofReal ?_
    have h0 : 0 < dist x y ^ (-m) := Real.rpow_pos_of_pos hd _
    have h1 : dist x y ^ (-n) ≤ dist x y ^ (-m) + 1 := by
      rcases le_total (dist x y) 1 with h | h
      · have := Real.rpow_le_rpow_of_exponent_ge hd h (show -m ≤ -n by linarith)
        linarith
      · have := Real.rpow_le_one_of_one_le_of_nonpos h (show -n ≤ 0 by linarith)
        linarith
    unfold psi hh; linarith
  · refine le_trans ?_ le_add_self
    rw [← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have h1 : 1 ≤ dist x y := by
      by_contra hlt
      rw [not_le] at hlt
      refine hy (mem_box'.mpr fun k => ?_)
      have h3 := abs_coord_le (x - y) k
      rw [← dist_eq_norm] at h3
      have e : (x - y) k = x k - y k := rfl
      rw [e] at h3
      have h5 := hx k
      rw [intPt_zero] at h5
      have e0 : (0 : Plane) k = 0 := rfl
      rw [e0, zero_add] at h5
      have h7 := abs_lt.mp (lt_of_le_of_lt h3 hlt)
      push_cast
      constructor <;> linarith [h7.1, h7.2, h5.1, h5.2]
    have h2 : dist x y ^ (-m) ≤ dist x y ^ (-n) :=
      Real.rpow_le_rpow_of_exponent_le h1 (by linarith)
    have h3 : dist x y ^ (-n) ≤ 2 ^ n * (1 + dist x y) ^ (-n) := by
      have h4 : (2 * dist x y) ^ (-n) ≤ (1 + dist x y) ^ (-n) :=
        Real.rpow_le_rpow_of_nonpos (by linarith) (by linarith) (by linarith)
      rw [Real.mul_rpow (by norm_num) hd.le, Real.rpow_neg (by norm_num)] at h4
      have h2n : (0 : ℝ) < 2 ^ n := by positivity
      calc dist x y ^ (-n) = 2 ^ n * ((2 ^ n)⁻¹ * dist x y ^ (-n)) := by
            rw [← mul_assoc, mul_inv_cancel₀ h2n.ne', one_mul]
        _ ≤ _ := mul_le_mul_of_nonneg_left h4 h2n.le
    unfold psi kd
    rw [← dist_eq_norm]
    linarith

/-- The local energy moment, uniformly in the cell and in the Gibbs state. -/
theorem local_moment (hn : 2 < n) (hm : n < m) (hβ : 0 < β) (μ : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ P : Measure Config, IsGibbs m n β μ P → ∀ r,
      ∫⁻ S, ∫⁻ x in cell r, (1 + Ph m n S x) ∂S.meas ∂P ≤ ENNReal.ofReal C := by
  classical
  have hn0 : (0 : ℝ) ≤ n := by linarith
  obtain ⟨C₁, hC₁, h1⟩ := Um_moment hn hm hβ μ 1
  obtain ⟨C₂, hC₂, h2⟩ := exp_sq hn hm hβ μ (κ := 1) zero_le_one
  set G : ℝ := 2 * 2 ^ n * 5 ^ n with hG
  have hG0 : 0 < G := by positivity
  refine ⟨C₁ + (G + 1) * C₂, by positivity, ?_⟩
  -- the cell at the origin
  have hzero : ∀ P : Measure Config, IsGibbs m n β μ P →
      ∫⁻ S, ∫⁻ x in cell 0, (1 + Ph m n S x) ∂S.meas ∂P ≤ ENNReal.ofReal (C₁ + (G + 1) * C₂) := by
    intro P hP
    have hpt : ∀ᵐ S ∂P, ∫⁻ x in cell 0, (1 + Ph m n S x) ∂S.meas ≤
        Um m 1 S + ENNReal.ofReal (G + 1) *
          ENNReal.ofReal (Real.exp (1 * (Tf n S 0).toReal ^ 2)) := by
      filter_upwards [Tf_ne_top hn hm hP 0] with S hS
      set t := (Tf n S 0).toReal with ht
      have ht0 : 0 ≤ t := ENNReal.toReal_nonneg
      have hTt : Tf n S 0 = ENNReal.ofReal t := (ENNReal.ofReal_toReal hS).symm
      set I : Plane → ℝ≥0∞ := fun x => ∫⁻ b in box 1,
        (if b = x then 0 else ENNReal.ofReal (hh m (dist x b))) ∂S.meas with hI
      have hle : ∀ x ∈ cell 0, 1 + Ph m n S x ≤ I x + ENNReal.ofReal (1 + G * t) := by
        intro x hx
        have h3 := Ph_le hn hm S hx
        have h4 : ENNReal.ofReal (2 * 2 ^ n) * nb n S x ≤ ENNReal.ofReal (G * t) := by
          refine (mul_le_mul_right (nb_le_Tf hn0 S hx) _).trans (le_of_eq ?_)
          rw [hTt, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity), hG]
          congr 1; ring
        calc 1 + Ph m n S x ≤ 1 + (I x + ENNReal.ofReal (G * t)) :=
              add_le_add_right (h3.trans (add_le_add_right h4 _)) _
          _ = _ := by
              rw [ENNReal.ofReal_add zero_le_one (by positivity), ENNReal.ofReal_one]; ring
      calc ∫⁻ x in cell 0, (1 + Ph m n S x) ∂S.meas
          ≤ ∫⁻ x in cell 0, (I x + ENNReal.ofReal (1 + G * t)) ∂S.meas :=
            setLIntegral_mono' (measurableSet_cell 0) hle
        _ = ∫⁻ x in cell 0, I x ∂S.meas + ENNReal.ofReal (1 + G * t) * cnt S 0 := by
            rw [lintegral_add_right _ measurable_const, setLIntegral_const]; rfl
        _ ≤ Um m 1 S + ENNReal.ofReal (1 + G * t) * ENNReal.ofReal t := by
            refine add_le_add (lintegral_mono_set (cell_zero_subset 1)) ?_
            exact mul_le_mul_right ((cnt_le_Tf n S 0).trans (le_of_eq hTt)) _
        _ ≤ _ := by
            refine add_le_add_right ?_ _
            rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
            refine ENNReal.ofReal_le_ofReal ?_
            have h5 := Real.add_one_le_exp (1 * t ^ 2)
            have h6 : t ≤ t ^ 2 + 1 := by nlinarith [sq_nonneg (t - 1)]
            have h7 : (1 + G * t) * t ≤ (G + 1) * (1 * t ^ 2 + 1) := by nlinarith
            exact h7.trans (mul_le_mul_of_nonneg_left h5 (by positivity))
    refine (lintegral_mono_ae hpt).trans ?_
    rw [lintegral_add_left (measurable_Um m 1), lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      ENNReal.ofReal_add hC₁.le (by positivity), ENNReal.ofReal_mul (by positivity)]
    exact add_le_add (h1 P hP) (mul_le_mul_right (h2 P hP 0) _)
  -- translation
  intro P hP r
  have h := hzero _ (hP.shift (-intPt r))
  rw [show ∫⁻ S, ∫⁻ x in cell 0, (1 + Ph m n S x) ∂S.meas ∂P.map (Config.shift (-intPt r)) =
    ∫⁻ S, ∫⁻ x in cell 0, (1 + Ph m n (S.shift (-intPt r)) x) ∂(S.shift (-intPt r)).meas ∂P from
      lintegral_map_equiv _ (shiftEquiv (-intPt r))] at h
  refine le_trans (le_of_eq (lintegral_congr fun S => ?_)) h
  rw [← lintegral_indicator (measurableSet_cell r), ← lintegral_indicator (measurableSet_cell 0),
    S.meas_shift]
  refine lintegral_congr fun x => ?_
  have hmem : x + -intPt r ∈ cell 0 ↔ x ∈ cell r := by
    unfold cell
    rw [add_mem_square, intPt_zero, zero_sub, neg_neg]
  by_cases hx : x ∈ cell r
  · rw [indicator_of_mem hx, indicator_of_mem (hmem.mpr hx), Ph_shift]
  · rw [indicator_of_notMem hx, indicator_of_notMem fun h => hx (hmem.mp h)]

end LJ.Exp
