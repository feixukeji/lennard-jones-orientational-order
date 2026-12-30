import LJLow.CellLower
import LJLow.Dom

/-!
# Second order expansion of the energies around a crystal

`qS` is the quadratic form of the dynamical matrix for displacements of a finite set `S` of sites.  For the
frozen and for the free energies the symmetric second difference is at most `qS`, up to small errors.
-/

open MeasureTheory Set Filter Topology Matrix
open scoped ENNReal

namespace LJ.Low

open LJ

section
variable {m n : ℝ} (hn : 2 < n) (hm : n < m)

include hn hm

lemma HV_zero : HV m n 0 = 0 := by
  have h1 : (-(m / 2)) ≠ 0 := by intro h; linarith
  have h2 : (-(n / 2)) ≠ 0 := by intro h; linarith
  ext i j
  unfold HV pH
  rw [norm_zero, zero_pow two_ne_zero, Real.zero_rpow h1, Real.zero_rpow h2]
  simp

/-- The symmetric second difference of the potential. -/
theorem V_second {δ : ℝ} (hδ : 0 < δ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ v ζ : Plane, δ ≤ ‖v‖ → ‖ζ‖ ≤ δ / 4 →
    Gen.V m n ‖v + ζ‖ + Gen.V m n ‖v - ζ‖ - 2 * Gen.V m n ‖v‖ ≤ bf (HV m n v) ζ ζ + C * dcy n v * ‖ζ‖ ^ 3 := by
  obtain ⟨C, hC, h⟩ := V_taylor hn hm hδ
  refine ⟨2 * C, by positivity, fun v ζ hv hζ => ?_⟩
  have h1 := (abs_le.mp (h v ζ hv hζ)).2
  have h2 := (abs_le.mp (h v (-ζ) hv (by rwa [norm_neg]))).2
  have h3 : LV m n v (-ζ) = -LV m n v ζ := by
    have := LV_smul m n v ζ (-1)
    rwa [neg_one_smul, neg_one_mul] at this
  rw [bf_neg, norm_neg, h3, ← sub_eq_add_neg] at h2
  linarith

lemma summable_HVl {ℓ : ℝ} (hℓ : 0 < ℓ) (i j : Fin 2) : Summable fun z : Site => |HV m n (triPoint ℓ z) i j| := by
  obtain ⟨C, hC, h⟩ := HV_bound hn hm hℓ
  refine Summable.of_nonneg_of_le (fun _ => abs_nonneg _) (fun z => ?_) ((summable_dcy_zero hℓ hn).mul_left C)
  by_cases hz : z = 0
  · subst hz
    rw [triPoint_zero', HV_zero hn hm]
    simp only [Matrix.zero_apply, abs_zero]
    exact mul_nonneg hC (dcy_pos _ _).le
  · exact h _ (norm_triPoint_pos hℓ hz) i j

lemma summable_bf {ℓ : ℝ} (hℓ : 0 < ℓ) (x y : Plane) : Summable fun z : Site => bf (HV m n (triPoint ℓ z)) x y := by
  unfold bf
  exact summable_sum fun i _ => summable_sum fun j _ => ((summable_HVl hn hm hℓ i j).of_abs).mul_left _

end

lemma bf_zero_left (M : Matrix (Fin 2) (Fin 2) ℝ) (y : Plane) : bf M 0 y = 0 := by simp [bf]

lemma tsum_site_sub (f : Site → ℝ) (s : Site) : ∑' p : Site, f (s - p) = ∑' z, f z :=
  (Equiv.subLeft s).tsum_eq f

/-- The quadratic form of the dynamical matrix, written with the differences of the displacements. -/
noncomputable def qS (m n ℓ : ℝ) (S : Finset Site) (u : S → Plane) : ℝ :=
  1 / 2 * ∑ i : S, ∑ j : S, bf (HV m n (triPoint ℓ (i.1 - j.1))) (u i - u j) (u i - u j) +
    ∑ i : S, ∑' p : {p : Site // p ∉ S}, bf (HV m n (triPoint ℓ (i.1 - p.1))) (u i) (u i)

/-- Expansion of the pair terms. -/
lemma pair_expand {H : Site → Matrix (Fin 2) (Fin 2) ℝ} (hHe : ∀ z, H (-z) = H z) {S : Finset Site} (u : S → Plane) :
    ∑ i : S, ∑ j : S, bf (H (i.1 - j.1)) (u i - u j) (u i - u j) =
      2 * ∑ i : S, ∑ j : S, bf (H (i.1 - j.1)) (u i) (u i) - 2 * ∑ i : S, ∑ j : S, bf (H (i.1 - j.1)) (u i) (u j) := by
  have e1 : ∀ i j : S, bf (H (i.1 - j.1)) (u i - u j) (u i - u j) =
      (bf (H (i.1 - j.1)) (u i) (u i) + bf (H (i.1 - j.1)) (u j) (u j)) -
        (bf (H (i.1 - j.1)) (u i) (u j) + bf (H (i.1 - j.1)) (u j) (u i)) := fun i j => by
    generalize H (i.1 - j.1) = A
    simp only [bf_eq, PiLp.sub_apply]; ring
  have e3 : ∀ i j : S, H (i.1 - j.1) = H (j.1 - i.1) := fun i j => by rw [← hHe, neg_sub]
  have e4 : ∑ i : S, ∑ j : S, bf (H (i.1 - j.1)) (u j) (u j) = ∑ i : S, ∑ j : S, bf (H (i.1 - j.1)) (u i) (u i) := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by rw [e3 j i]
  have e5 : ∑ i : S, ∑ j : S, bf (H (i.1 - j.1)) (u j) (u i) = ∑ i : S, ∑ j : S, bf (H (i.1 - j.1)) (u i) (u j) := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by rw [e3 j i]
  simp only [e1, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  rw [e4, e5]
  ring

/-- The diagonal term of a row. -/
lemma row_sum {H : Site → Matrix (Fin 2) (Fin 2) ℝ} {S : Finset Site} (u : S → Plane) (i : S)
    (hs : Summable fun z => bf (H z) (u i) (u i)) :
    ∑ j : S, (if i.1 - j.1 = 0 then ∑' p, bf (H p) (u i) (u j) else 0) =
      ∑ j : S, bf (H (i.1 - j.1)) (u i) (u i) + ∑' p : {p : Site // p ∉ S}, bf (H (i.1 - p.1)) (u i) (u i) := by
  have h1 : ∑ j : S, (if i.1 - j.1 = 0 then ∑' p, bf (H p) (u i) (u j) else 0) = ∑' p, bf (H p) (u i) (u i) := by
    generalize hT : (fun j : S => ∑' p, bf (H p) (u i) (u j)) = T
    have e : ∀ j, ∑' p, bf (H p) (u i) (u j) = T j := fun j => congrFun hT j
    simp only [e]
    have e2 : ∀ j : S, (i.1 - j.1 = 0) ↔ (j = i) := fun j =>
      ⟨fun h => Subtype.ext (sub_eq_zero.mp h).symm, fun h => by rw [h]; exact sub_self i.1⟩
    simp only [e2, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  have h3 : Summable fun p : Site => bf (H (i.1 - p)) (u i) (u i) := 
    ((Equiv.subLeft i.1).summable_iff (f := fun z => bf (H z) (u i) (u i))).mpr hs
  have h4 : ∑' p, bf (H p) (u i) (u i) = ∑' p, bf (H (i.1 - p)) (u i) (u i) :=
    (tsum_site_sub (fun z => bf (H z) (u i) (u i)) i.1).symm
  have h5 := tsum_notMem h3 S
  rw [h1, h4, h5]; ring

theorem qS_eq {m n ℓ : ℝ} (hn : 2 < n) (hm : n < m) (hℓ : 0 < ℓ) (S : Finset Site) (u : S → Plane) :
    co u ⬝ᵥ tmz (dynK m n ℓ) (Subtype.val : S → Site) *ᵥ co u = qS m n ℓ S u := by
  classical
  set H : Site → Matrix (Fin 2) (Fin 2) ℝ := fun z => HV m n (triPoint ℓ z) with hH
  have hH0 : H 0 = 0 := by rw [hH]; dsimp only; rw [triPoint_zero', HV_zero hn hm]
  have hHe : ∀ z, H (-z) = H z := fun z => by simp only [hH]; rw [Local.triPoint_neg, HV_neg]
  have hs := fun x y => summable_bf hn hm hℓ x y
  -- the kernel
  have h1 : ∀ (z : Site) (x y : Plane), bf (dynK m n ℓ z) x y =
      (if z = 0 then ∑' p, bf (H p) x y else 0) - bf (H z) x y := fun z x y => by
    by_cases hz : z = 0
    · subst hz
      rw [ite_eq_left rfl, hH0]
      have e0 : bf (0 : Matrix (Fin 2) (Fin 2) ℝ) x y = 0 := by simp [bf]
      rw [e0, sub_zero]
      have e1 : ∀ i j, dynK m n ℓ 0 i j = ∑' p, H p i j := fun i j => by
        unfold dynK
        rw [lap_zero]
        have h2 := (summable_HVl hn hm hℓ i j).of_abs
        rw [Local.tsum_split_zero h2, triPoint_zero', HV_zero hn hm]
        simp
      unfold bf
      rw [Summable.tsum_finsetSum fun i _ => summable_sum fun j _ => ((summable_HVl hn hm hℓ i j).of_abs).mul_left _]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Summable.tsum_finsetSum fun j _ => ((summable_HVl hn hm hℓ i j).of_abs).mul_left _]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [e1, tsum_mul_left]
    · rw [ite_eq_right hz, zero_sub]
      unfold dynK
      rw [lap_ne _ hz]
      simp only [bf, Matrix.neg_apply, mul_neg, Finset.sum_neg_distrib]
      rfl
  rw [tmz_sum]
  simp only [h1, Finset.sum_sub_distrib]
  -- the diagonal term
  have h2 : ∀ i : S, ∑ j : S, (if i.1 - j.1 = 0 then ∑' p, bf (H p) (u i) (u j) else 0) =
      ∑ j : S, bf (H (i.1 - j.1)) (u i) (u i) + ∑' p : {p : Site // p ∉ S}, bf (H (i.1 - p.1)) (u i) (u i) := fun i => by
    exact row_sum (H := H) u i (hs (u i) (u i))
  simp only [h2, Finset.sum_add_distrib]
  -- the pair terms
  have h4 : ∑ i : S, ∑ j : S, bf (H (i.1 - j.1)) (u i - u j) (u i - u j) =
      2 * ∑ i : S, ∑ j : S, bf (H (i.1 - j.1)) (u i) (u i) - 2 * ∑ i : S, ∑ j : S, bf (H (i.1 - j.1)) (u i) (u j) := by
    exact pair_expand hHe u
  unfold qS
  change _ = 1 / 2 * ∑ i : S, ∑ j : S, bf (H (i.1 - j.1)) (u i - u j) (u i - u j) + _
  rw [h4]
  ring

/-- The interaction of `S` with the other sites. -/
noncomputable def bdS (n ℓ : ℝ) (S : Finset Site) : ℝ :=
  ∑ i : S, ∑' p : {p : Site // p ∉ S}, dcy n (triPoint ℓ i.1 - triPoint ℓ p.1)

lemma bdS_nonneg (n ℓ : ℝ) (S : Finset Site) : 0 ≤ bdS n ℓ S :=
  Finset.sum_nonneg fun _ _ => tsum_nonneg fun _ => (dcy_pos _ _).le

/-- The interaction with the other sites is a boundary term. -/
lemma bdS_le {n ℓ : ℝ} (hn : 2 < n) (hℓ : 0 < ℓ) {ε : ℝ} (hε : 0 < ε) : ∃ C r : ℝ, 0 ≤ C ∧ 0 ≤ r ∧ ∀ S : Finset Site,
    bdS n ℓ S ≤ ε * S.card + C * (bdr ℓ r S).card := by
  classical
  obtain ⟨K, hK, h1⟩ := exists_dcy_bound hℓ hn
  obtain ⟨K', s, hK', hs, h2⟩ := exists_dcy_tail hℓ hn
  obtain ⟨r, hr0, hr⟩ : ∃ r : ℝ, 0 ≤ r ∧ K' * (1 + r) ^ (-s) ≤ ε := by
    have h3 : Tendsto (fun r : ℝ => K' * (1 + r) ^ (-s)) atTop (𝓝 (K' * 0)) :=
      ((tendsto_rpow_neg_atTop hs).comp (tendsto_atTop_add_const_left _ 1 tendsto_id)).const_mul _
    rw [mul_zero] at h3
    obtain ⟨r, h4, h5⟩ := ((h3.eventually (gt_mem_nhds hε)).and (eventually_ge_atTop 0)).exists
    exact ⟨r, h5, h4.le⟩
  refine ⟨K, r, hK.le, hr0, fun S => ?_⟩
  have h3 : ∀ i : S, ∑' p : {p : Site // p ∉ S}, dcy n (triPoint ℓ i.1 - triPoint ℓ p.1) ≤
      ε + if i.1 ∈ bdr ℓ r S then K else 0 := fun i => by
    split_ifs with h
    · have h4 := summable_dcy hℓ hn (triPoint ℓ i.1)
      have h5 : ∑' p : {p : Site // p ∉ S}, dcy n (triPoint ℓ i.1 - triPoint ℓ p.1) ≤
          ∑' p : Site, dcy n (triPoint ℓ i.1 - triPoint ℓ p) := by
        rw [tsum_notMem h4 S]
        linarith [Finset.sum_nonneg fun (s : S) (_ : s ∈ Finset.univ) =>
          (dcy_pos n (triPoint ℓ i.1 - triPoint ℓ s.1)).le]
      linarith [h1 (triPoint ℓ i.1)]
    · rw [add_zero]
      refine le_trans (h2 (triPoint ℓ i.1) r hr0 {p : Site | p ∉ S} fun p hp => ?_) hr
      by_contra hc
      push Not at hc
      exact h (Finset.mem_filter.mpr ⟨i.2, p, hp, hc.le⟩)
  refine (Finset.sum_le_sum fun i _ => h3 i).trans ?_
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul, mul_comm ε]
  refine add_le_add le_rfl ?_
  rw [Finset.sum_coe_sort S fun i => if i ∈ bdr ℓ r S then K else 0, ← Finset.sum_filter, Finset.sum_const,
    nsmul_eq_mul, mul_comm]
  refine mul_le_mul_of_nonneg_left ?_ hK.le
  exact_mod_cast Finset.card_le_card fun x hx => (Finset.mem_filter.mp hx).2

end LJ.Low