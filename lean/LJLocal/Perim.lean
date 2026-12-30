import LJLocal.VolInt
import Mathlib.MeasureTheory.Measure.Hausdorff
import Mathlib.Analysis.Convex.Measure

/-!
# The perimeter of a planar convex set bounds its widths

For a compact convex set `Λ ⊂ ℝ²` with interior, `μH¹(∂Λ)` is at least twice the length of the
projection of `Λ` to any line.
-/

open MeasureTheory Set
open scoped Real ENNReal

namespace LJ.Local

open LJ

variable {Λ : Set Plane}

/-- Every line orthogonal to `θ` strictly between two points of `Λ` meets the interior. -/
lemma exists_interior_level (hconv : Convex ℝ Λ) {z0 : Plane} (hz0 : z0 ∈ interior Λ) (θ : Plane)
    {p q : Plane} (hp : p ∈ Λ) (hq : q ∈ Λ) {t : ℝ} (h1 : inner ℝ θ p < t) (h2 : t < inner ℝ θ q) :
    ∃ w ∈ interior Λ, inner ℝ θ w = t := by
  -- it suffices to join `z0` to the endpoint on the other side of the line
  have key : ∀ y ∈ Λ, ∀ l : ℝ, 0 < l → l ≤ 1 →
      (1 - l) * inner ℝ θ y + l * inner ℝ θ z0 = t → ∃ w ∈ interior Λ, inner ℝ θ w = t := by
    intro y hy l hl0 hl1 h
    refine ⟨l • z0 + (1 - l) • y, ?_, ?_⟩
    · exact hconv.combo_interior_self_mem_interior hz0 hy hl0 (by linarith) (by ring)
    · rw [inner_add_right, real_inner_smul_right, real_inner_smul_right]; linarith
  rcases le_or_gt t (inner ℝ θ z0) with h | h
  · have hd : 0 < inner ℝ θ z0 - inner ℝ θ p := by linarith
    refine key p hp ((t - inner ℝ θ p) / (inner ℝ θ z0 - inner ℝ θ p))
      (div_pos (by linarith) hd) ((div_le_one hd).mpr (by linarith)) ?_
    field_simp; ring
  · have hd : 0 < inner ℝ θ q - inner ℝ θ z0 := by linarith
    refine key q hq ((inner ℝ θ q - t) / (inner ℝ θ q - inner ℝ θ z0))
      (div_pos (by linarith) hd) ((div_le_one hd).mpr (by linarith)) ?_
    field_simp; ring

/-- The boundary points with a point of `Λ` below them, on lines at levels in `(m, M)`. -/
def topB (Λ : Set Plane) (θ η : Plane) (m M : ℝ) : Set Plane :=
  (⋃ n : ℕ, frontier Λ ∩ {z | z - (1 / ((n : ℝ) + 1)) • η ∈ Λ}) ∩ {z | inner ℝ θ z ∈ Ioo m M}

lemma measurableSet_topB (hc : IsClosed Λ) (θ η : Plane) (m M : ℝ) :
    MeasurableSet (topB Λ θ η m M) := by
  have hf : Continuous fun z : Plane => inner ℝ θ z := continuous_const.inner continuous_id
  refine MeasurableSet.inter (MeasurableSet.iUnion fun n => ?_)
    ((isOpen_Ioo.preimage hf).measurableSet)
  exact (isClosed_frontier.inter (hc.preimage (continuous_id.sub continuous_const))).measurableSet

/-- The top boundary projects onto the whole interval. -/
lemma topB_surj (hc : IsCompact Λ) (hconv : Convex ℝ Λ) {z0 : Plane} (hz0 : z0 ∈ interior Λ)
    {θ η : Plane} (hη : ‖η‖ = 1) (h0 : inner ℝ θ η = 0) {p q : Plane} (hp : p ∈ Λ) (hq : q ∈ Λ) :
    Ioo (inner ℝ θ p) (inner ℝ θ q) ⊆
      (fun z => inner ℝ θ z) '' topB Λ θ η (inner ℝ θ p) (inner ℝ θ q) := by
  intro t ht
  obtain ⟨w, hw, hwt⟩ := exists_interior_level hconv hz0 θ hp hq ht.1 ht.2
  set S : Set ℝ := {s | w + s • η ∈ Λ} with hS
  have hcont : Continuous fun s : ℝ => w + s • η := by fun_prop
  have hSc : IsClosed S := hc.isClosed.preimage hcont
  have hS0 : (0 : ℝ) ∈ S := by simpa [hS] using interior_subset hw
  obtain ⟨K, hK⟩ := hc.isBounded.exists_norm_le
  have hSb : BddAbove S := by
    refine ⟨K + ‖w‖, fun s hs => ?_⟩
    have h1 := hK _ hs
    have h2 : ‖s • η‖ = |s| := by rw [norm_smul, hη, mul_one, Real.norm_eq_abs]
    have h3 : s • η = (w + s • η) - w := by abel
    have h4 := norm_sub_le (w + s • η) w
    rw [← h3, h2] at h4
    linarith [le_abs_self s]
  set s := sSup S with hs
  have hsS : s ∈ S := hSc.csSup_mem ⟨0, hS0⟩ hSb
  -- there is room above `w`
  have hspos : 0 < s := by
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hw)
    have h1 : ε / 2 ∈ S := by
      refine hball ?_
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, hη, mul_one,
        Real.norm_eq_abs, abs_of_pos (by positivity)]
      linarith
    exact lt_of_lt_of_le (by positivity) (le_csSup hSb h1)
  set z := w + s • η with hz
  have hzt : inner ℝ θ z = t := by
    rw [hz, inner_add_right, real_inner_smul_right, h0, mul_zero, add_zero, hwt]
  refine ⟨z, ⟨?_, by rw [mem_setOf_eq, hzt]; exact ht⟩, hzt⟩
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hspos
  refine mem_iUnion.mpr ⟨n, ?_, ?_⟩
  · rw [hc.isClosed.frontier_eq]
    refine ⟨hsS, fun hint => ?_⟩
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hint)
    have h1 : s + ε / 2 ∈ S := by
      refine hball ?_
      have e : w + (s + ε / 2) • η - z = (ε / 2) • η := by rw [hz, add_smul]; abel
      rw [Metric.mem_ball, dist_eq_norm, e, norm_smul, hη, mul_one, Real.norm_eq_abs,
        abs_of_pos (by positivity)]
      linarith
    have := le_csSup hSb h1
    linarith
  · -- the point `z - η/(n+1)` lies between `w` and `z`
    set d := 1 / ((n : ℝ) + 1) with hd
    have hd0 : 0 < d := by positivity
    have h1 := hconv (interior_subset hw) hsS (show 0 ≤ d / s by positivity)
      (show 0 ≤ 1 - d / s by rw [sub_nonneg, div_le_one hspos]; exact hn.le) (by ring)
    have e : (d / s) • w + (1 - d / s) • z = z - d • η := by
      rw [hz, sub_smul, one_smul, smul_add, smul_smul, div_mul_cancel₀ _ hspos.ne']
      abel
    rw [mem_setOf_eq, ← e]; exact h1

/-- The top and the bottom boundary are disjoint. -/
lemma topB_disjoint (hconv : Convex ℝ Λ) {z0 : Plane} (hz0 : z0 ∈ interior Λ)
    {θ η : Plane} (hθη : ∀ v : Plane, inner ℝ θ v = 0 → ∃ s : ℝ, v = s • η)
    {p q : Plane} (hp : p ∈ Λ) (hq : q ∈ Λ) :
    Disjoint (topB Λ θ η (inner ℝ θ p) (inner ℝ θ q))
      (topB Λ θ (-η) (inner ℝ θ p) (inner ℝ θ q)) := by
  rw [Set.disjoint_left]
  rintro z ⟨h1, hzt⟩ ⟨h2, -⟩
  obtain ⟨n, hzf, hn⟩ := mem_iUnion.mp h1
  obtain ⟨m, -, hm⟩ := mem_iUnion.mp h2
  rw [mem_setOf_eq, smul_neg, sub_neg_eq_add] at hm
  rw [mem_setOf_eq] at hn
  obtain ⟨w, hw, hwt⟩ := exists_interior_level hconv hz0 θ hp hq hzt.1 hzt.2
  obtain ⟨s, hs⟩ := hθη (w - z) (by rw [inner_sub_right, hwt, sub_self])
  have hzi : z ∉ interior Λ := hzf.2
  -- `z` lies strictly between the interior point `w` and a point of `Λ`
  have key : ∀ (y : Plane) (l : ℝ), y ∈ Λ → 0 < l → l ≤ 1 → z = l • w + (1 - l) • y → False := by
    intro y l hy h0 h1 e
    refine hzi ?_
    rw [e]
    exact hconv.combo_interior_self_mem_interior hw hy h0 (by linarith) (by ring)
  have hw' : w = z + s • η := by rw [← hs]; abel
  rcases lt_trichotomy s 0 with h | h | h
  · set d := 1 / ((m : ℝ) + 1) with hd
    have hd0 : 0 < d := by positivity
    have hsum : 0 < d - s := by linarith
    refine key _ (d / (d - s)) hm (by positivity) ((div_le_one hsum).mpr (by linarith)) ?_
    have e : 1 - d / (d - s) = -s / (d - s) := by field_simp; ring
    rw [e, hw', smul_add, smul_add, smul_smul, smul_smul]
    have e1 : (d / (d - s)) • z + (d / (d - s) * s) • η +
        ((-s / (d - s)) • z + (-s / (d - s) * d) • η) =
        (d / (d - s) + -s / (d - s)) • z + (d / (d - s) * s + -s / (d - s) * d) • η := by
      rw [add_smul, add_smul]; abel
    have e2 : d / (d - s) + -s / (d - s) = 1 := by
      rw [← add_div, ← sub_eq_add_neg, div_self hsum.ne']
    have e3 : d / (d - s) * s + -s / (d - s) * d = 0 := by ring
    rw [e1, e2, e3, one_smul, zero_smul, add_zero]
  · rw [h, zero_smul, add_zero] at hw'
    exact hzi (hw' ▸ hw)
  · set d := 1 / ((n : ℝ) + 1) with hd
    have hd0 : 0 < d := by positivity
    have hsum : 0 < d + s := by linarith
    refine key _ (d / (d + s)) hn (by positivity) ((div_le_one hsum).mpr (by linarith)) ?_
    have e : 1 - d / (d + s) = s / (d + s) := by field_simp; ring
    rw [e, hw', smul_add, smul_sub, smul_smul, smul_smul]
    have e1 : (d / (d + s)) • z + (d / (d + s) * s) • η +
        ((s / (d + s)) • z - (s / (d + s) * d) • η) =
        (d / (d + s) + s / (d + s)) • z + (d / (d + s) * s - s / (d + s) * d) • η := by
      rw [add_smul, sub_smul]; abel
    have e2 : d / (d + s) + s / (d + s) = 1 := by rw [← add_div, div_self hsum.ne']
    have e3 : d / (d + s) * s - s / (d + s) * d = 0 := by ring
    rw [e1, e2, e3, one_smul, zero_smul, add_zero]

/-- Twice the width is at most the perimeter. -/
theorem two_width_le (hc : IsCompact Λ) (hconv : Convex ℝ Λ) (hint : (interior Λ).Nonempty)
    {θ η : Plane} (hθ : ‖θ‖ = 1) (hη : ‖η‖ = 1) (h0 : inner ℝ θ η = 0)
    (hθη : ∀ v : Plane, inner ℝ θ v = 0 → ∃ s : ℝ, v = s • η) {p q : Plane} (hp : p ∈ Λ)
    (hq : q ∈ Λ) :
    2 * ENNReal.ofReal (inner ℝ θ q - inner ℝ θ p) ≤ μH[1] (frontier Λ) := by
  obtain ⟨z0, hz0⟩ := hint
  have hlip : LipschitzWith 1 fun z : Plane => inner ℝ θ z := by
    refine LipschitzWith.of_dist_le_mul fun x y => ?_
    rw [Real.dist_eq, ← inner_sub_right, dist_eq_norm, NNReal.coe_one, one_mul]
    refine (abs_real_inner_le_norm θ (x - y)).trans ?_
    rw [hθ, one_mul]
  set m := inner ℝ θ p with hm
  set M := inner ℝ θ q with hM
  have half : ∀ η' : Plane, ‖η'‖ = 1 → inner ℝ θ η' = 0 →
      ENNReal.ofReal (M - m) ≤ μH[1] (topB Λ θ η' m M) := by
    intro η' h1 h2
    have h3 := hlip.hausdorffMeasure_image_le (d := 1) zero_le_one (topB Λ θ η' m M)
    rw [ENNReal.coe_one, ENNReal.one_rpow, one_mul] at h3
    refine le_trans ?_ h3
    rw [← Real.volume_Ioo, ← hausdorffMeasure_real]
    exact measure_mono (topB_surj hc hconv hz0 h1 h2 hp hq)
  have hsub : ∀ η', topB Λ θ η' m M ⊆ frontier Λ := by
    rintro η' z ⟨h1, -⟩
    obtain ⟨n, h2, -⟩ := mem_iUnion.mp h1
    exact h2
  calc 2 * ENNReal.ofReal (M - m) = ENNReal.ofReal (M - m) + ENNReal.ofReal (M - m) := two_mul _
    _ ≤ μH[1] (topB Λ θ η m M) + μH[1] (topB Λ θ (-η) m M) :=
        add_le_add (half η hη h0) (half (-η) (by rw [norm_neg, hη]) (by rw [inner_neg_right, h0,
          neg_zero]))
    _ = μH[1] (topB Λ θ η m M ∪ topB Λ θ (-η) m M) :=
        (measure_union (topB_disjoint hconv hz0 hθη hp hq)
          (measurableSet_topB hc.isClosed θ (-η) m M)).symm
    _ ≤ _ := measure_mono (union_subset (hsub _) (hsub _))

/-- The same for a unit vector with coordinates `(α, β)`, with real numbers. -/
theorem width_le (hc : IsCompact Λ) (hconv : Convex ℝ Λ) (hint : (interior Λ).Nonempty) {P : ℝ}
    (hP0 : 0 ≤ P) (hP : μH[1] (frontier Λ) ≤ ENNReal.ofReal P) {α β : ℝ} (hαβ : α ^ 2 + β ^ 2 = 1)
    {p q : Plane} (hp : p ∈ Λ) (hq : q ∈ Λ) :
    α * (q 0 - p 0) + β * (q 1 - p 1) ≤ P / 2 := by
  have hin : ∀ (x y : ℝ) (z : Plane), inner ℝ (!₂[x, y] : Plane) z = x * z 0 + y * z 1 := by
    intro x y z
    rw [PiLp.inner_apply, Fin.sum_univ_two]
    simp [mul_comm]
  have hnorm : ∀ x y : ℝ, x ^ 2 + y ^ 2 = 1 → ‖(!₂[x, y] : Plane)‖ = 1 := by
    intro x y h
    rw [← pow_left_inj₀ (norm_nonneg _) zero_le_one two_ne_zero, norm_sq_coord, one_pow]
    simpa using h
  have h := two_width_le (θ := !₂[α, β]) (η := !₂[-β, α]) hc hconv hint (hnorm _ _ hαβ)
    (hnorm _ _ (by linarith [neg_sq β])) (by rw [hin]; simp; ring) (fun v hv => by
      rw [hin] at hv
      refine ⟨-β * v 0 + α * v 1, ?_⟩
      ext i
      fin_cases i
      · simp only [Fin.zero_eta, PiLp.smul_apply, smul_eq_mul]
        change v 0 = (-β * v 0 + α * v 1) * -β
        linear_combination (-v 0) * hαβ + α * hv
      · simp only [Fin.mk_one, PiLp.smul_apply, smul_eq_mul]
        change v 1 = (-β * v 0 + α * v 1) * α
        linear_combination (-v 1) * hαβ + β * hv) hp hq
  have h1 := h.trans hP
  have h2 : ∀ y : ℝ, 2 * ENNReal.ofReal y = ENNReal.ofReal (2 * y) := fun y => by
    rw [ENNReal.ofReal_mul two_pos.le, ENNReal.ofReal_ofNat]
  rw [h2, ENNReal.ofReal_le_ofReal_iff hP0, hin, hin] at h1
  linarith

/-- A convex set of positive area has interior points. -/
lemma interior_nonempty_of_volume (hc : IsCompact Λ) (hconv : Convex ℝ Λ) (hv : volume Λ ≠ 0) :
    (interior Λ).Nonempty := by
  by_contra h
  rw [Set.not_nonempty_iff_eq_empty] at h
  refine hv ?_
  have h1 := hconv.addHaar_frontier volume
  rwa [hc.isClosed.frontier_eq, h, diff_empty] at h1

end LJ.Local
