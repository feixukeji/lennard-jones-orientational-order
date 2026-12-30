import LJExp.Counts

/-!
# Superstability in the plane

`E(X) ≥ c ∑_r n_r^{p₀} - C N`, where `n_r` is the number of points in the unit square at `r ∈ ℤ²`
and `p₀ = 1 + m/2` (`eq:super` of the paper), and the bound `Z_Λ(ξ) ≤ e^{Cβ}` for the normalising
integral in a fixed square, uniformly for exterior configurations with bounded weighted count.
-/

open MeasureTheory Set Filter
open scoped ENNReal

namespace LJ.Exp

open LJ LJ.Local

variable {m n β μ : ℝ}

/-! ### Cells -/

/-- The cell which contains a point. -/
noncomputable def idx (x : Plane) : ℤ × ℤ := (⌊x 0⌋, ⌊x 1⌋)

lemma mem_cell {x : Plane} {r : ℤ × ℤ} :
    x ∈ cell r ↔ ((r.1 : ℝ) ≤ x 0 ∧ x 0 < r.1 + 1) ∧ ((r.2 : ℝ) ≤ x 1 ∧ x 1 < r.2 + 1) := by
  constructor
  · intro h
    have h0 := h 0
    have h1 := h 1
    simp only [intPt, PiLp.toLp_apply, Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1
    exact ⟨h0, h1⟩
  · rintro ⟨h0, h1⟩ i
    fin_cases i
    · simpa [intPt] using h0
    · simpa [intPt] using h1

lemma mem_cell_idx (x : Plane) : x ∈ cell (idx x) :=
  mem_cell.mpr ⟨⟨Int.floor_le _, Int.lt_floor_add_one _⟩, ⟨Int.floor_le _, Int.lt_floor_add_one _⟩⟩

lemma mem_cell_iff {x : Plane} {r : ℤ × ℤ} : x ∈ cell r ↔ idx x = r := by
  constructor
  · intro h
    by_contra hne
    exact Set.disjoint_left.mp (disjoint_cell hne) (mem_cell_idx x) h
  · rintro rfl; exact mem_cell_idx x

lemma kd_cell (hn : 0 ≤ n) {x y : Plane} {i r : ℤ × ℤ} (hx : x ∈ cell i) (hy : y ∈ cell r) :
    kd n (x - y) ≤ 5 ^ n * kd n (intPt (i - r)) := by
  refine kd_le_of hn (by norm_num) ?_
  have e : intPt (i - r) = (x - y) - (x - intPt i) + (y - intPt r) := by
    rw [intPt_sub]; abel
  have h1 := norm_add_le ((x - y) - (x - intPt i)) (y - intPt r)
  have h2 := norm_sub_le (x - y) (x - intPt i)
  rw [← e] at h1
  have h3 := norm_cell hx
  have h4 := norm_cell hy
  have h5 := norm_nonneg (x - y)
  linarith

/-- `∑_r K_r` as a real number. -/
noncomputable def kapR (n : ℝ) : ℝ := ∑' r : ℤ × ℤ, kd n (intPt r)

lemma sum_kd_le (hn : 2 < n) (r : ℤ × ℤ) (R : Finset (ℤ × ℤ)) :
    ∑ s ∈ R, kd n (intPt (r - s)) ≤ kapR n := by
  have hs : Summable fun s : ℤ × ℤ => kd n (intPt (r - s)) :=
    (summable_kd hn).comp_injective (Equiv.subLeft r).injective
  have e : ∑' s : ℤ × ℤ, kd n (intPt (r - s)) = kapR n :=
    (Equiv.subLeft r).tsum_eq fun s => kd n (intPt s)
  rw [← e]
  exact hs.sum_le_tsum R fun s _ => (kd_pos n _).le

lemma kapR_pos (hn : 2 < n) : 0 < kapR n := by
  have h := sum_kd_le hn 0 {0}
  rw [Finset.sum_singleton] at h
  exact lt_of_lt_of_le (kd_pos n _) h

/-! ### Numbers of points in the cells -/

/-- The number of points in the cell `r`. -/
noncomputable def num {N : ℕ} (x : Fin N → Plane) (r : ℤ × ℤ) : ℕ :=
  (Finset.univ.filter fun k => idx (x k) = r).card

lemma sum_idx {N : ℕ} {x : Fin N → Plane} {R : Finset (ℤ × ℤ)} (hR : ∀ k, idx (x k) ∈ R)
    (φ : ℤ × ℤ → ℝ) : ∑ k, φ (idx (x k)) = ∑ r ∈ R, num x r * φ r := by
  rw [← Finset.sum_fiberwise_of_maps_to (t := R) (g := fun k => idx (x k)) (fun k _ => hR k)]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [Finset.sum_congr rfl (g := fun _ => φ r)
    (fun k hk => by rw [(Finset.mem_filter.mp hk).2]), Finset.sum_const, nsmul_eq_mul]
  rfl

lemma sum_num {N : ℕ} {x : Fin N → Plane} {R : Finset (ℤ × ℤ)} (hR : ∀ k, idx (x k) ∈ R) :
    ∑ r ∈ R, (num x r : ℝ) = N := by
  have := sum_idx hR fun _ => 1
  simpa using this.symm

/-- `C₁ k² ≤ (c/2) k^p + C₂ k`. -/
lemma sq_le_pow {c C₁ p : ℝ} (hc : 0 < c) (hC : 0 ≤ C₁) (hp : 2 < p) : ∃ C₂ : ℝ, 0 < C₂ ∧
    ∀ k : ℕ, C₁ * (k : ℝ) ^ 2 ≤ c * (k : ℝ) ^ p + C₂ * k := by
  obtain ⟨K, hK⟩ := eventually_atTop.mp
    ((tendsto_rpow_atTop (show 0 < p - 2 by linarith)).eventually_ge_atTop (C₁ / c))
  refine ⟨C₁ * max K 1 + 1, by positivity, fun k => ?_⟩
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp only [Nat.cast_zero, mul_zero, add_zero]
    rw [Real.zero_rpow (by linarith)]; simp
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have hkp : 0 ≤ c * (k : ℝ) ^ p := by positivity
  rcases le_total (max K 1) (k : ℝ) with h | h
  · have h1 := hK k ((le_max_left _ _).trans h)
    rw [div_le_iff₀ hc] at h1
    have h2 : (k : ℝ) ^ p = (k : ℝ) ^ (p - 2) * (k : ℝ) ^ 2 := by
      rw [← Real.rpow_natCast (k : ℝ) 2, ← Real.rpow_add hk0]
      congr 1; push_cast; ring
    have h3 := mul_le_mul_of_nonneg_right h1 (sq_nonneg (k : ℝ))
    have h4 : 0 ≤ (C₁ * max K 1 + 1) * k := by positivity
    rw [h2]; nlinarith
  · have h1 : C₁ * (k : ℝ) ^ 2 ≤ C₁ * (max K 1 * k) := by
      refine mul_le_mul_of_nonneg_left ?_ hC
      rw [pow_two]; exact mul_le_mul_of_nonneg_right h hk0.le
    nlinarith

/-! ### Superstability -/

/-- The energy of the points in one cell. -/
lemma pair_cell {c C : ℝ} (hE : ∀ (z : Plane) (N : ℕ) (x : Fin N → Plane), Function.Injective x →
      (∀ i, x i ∈ Local.square z 1) →
      c * (N : ℝ) ^ (1 + m / 2) - C * (N : ℝ) ^ 2 ≤ Gen.energy m n x)
    {N : ℕ} {x : Fin N → Plane} (hxi : Function.Injective x) (r : ℤ × ℤ) :
    2 * (c * (num x r : ℝ) ^ (1 + m / 2) - C * (num x r : ℝ) ^ 2) ≤
      ∑ i ∈ Finset.univ.filter (fun k => idx (x k) = r),
        ∑ j ∈ Finset.univ.filter (fun k => idx (x k) = r),
          if i = j then (0 : ℝ) else Gen.V m n (dist (x i) (x j)) := by
  classical
  set s := Finset.univ.filter fun k => idx (x k) = r with hs
  set e := s.equivFin.symm with he
  have h := hE (intPt r) s.card (fun a => x (e a).1)
    (hxi.comp (Subtype.val_injective.comp e.injective))
    (fun a => mem_cell_iff.mpr (Finset.mem_filter.mp (e a).2).2)
  have h2 := Gen.sum_offdiag_eq_two_energy (m := m) (n := n) (fun a => x (e a).1)
  have h3 : ∑ i ∈ s, ∑ j ∈ s, (if i = j then (0 : ℝ) else Gen.V m n (dist (x i) (x j))) =
      ∑ a, ∑ b, if a = b then (0 : ℝ) else Gen.V m n (dist (x (e a).1) (x (e b).1)) := by
    rw [← Finset.sum_coe_sort s, ← e.sum_comp]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← Finset.sum_coe_sort s, ← e.sum_comp]
    refine Finset.sum_congr rfl fun b _ => ?_
    by_cases hab : a = b
    · subst hab; simp
    · rw [if_neg hab, if_neg fun h => hab (e.injective (Subtype.ext h))]
  rw [h3, h2]
  change 2 * (c * (s.card : ℝ) ^ (1 + m / 2) - C * (s.card : ℝ) ^ 2) ≤ _
  linarith

/-- Superstability: `E ≥ c ∑_r n_r^{p₀} - C N`. -/
theorem super_global (hn : 2 < n) (hm : n < m) : ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
    ∀ (N : ℕ) (x : Fin N → Plane), Function.Injective x → ∀ R : Finset (ℤ × ℤ),
      (∀ k, idx (x k) ∈ R) →
      c * ∑ r ∈ R, (num x r : ℝ) ^ (1 + m / 2) - C * N ≤ Gen.energy m n x := by
  classical
  obtain ⟨c, C, hc, hC, hE⟩ := super_cell hn hm
  obtain ⟨D, hD, hD1, -⟩ := V_bounds hn hm
  have hn0 : (0 : ℝ) ≤ n := by linarith
  have hκ := kapR_pos hn
  set D' : ℝ := D * 5 ^ n with hD'
  have hD'0 : 0 < D' := by positivity
  obtain ⟨C₂, hC₂, hsq⟩ := sq_le_pow (c := c / 2) (C₁ := C + D' * kapR n) (p := 1 + m / 2)
    (by positivity) (by positivity) (by linarith)
  refine ⟨c / 2, C₂, by positivity, hC₂, fun N x hxi R hR => ?_⟩
  set F : Fin N → Fin N → ℝ := fun i j =>
    if i = j then (0 : ℝ) else Gen.V m n (dist (x i) (x j)) with hF
  -- pairs in different cells
  have hA : ∀ i j, (if idx (x i) = idx (x j) then F i j else 0) -
      D' * kd n (intPt (idx (x i) - idx (x j))) ≤ F i j := by
    intro i j
    have hk := kd_pos n (intPt (idx (x i) - idx (x j)))
    have hk' : 0 ≤ D' * kd n (intPt (idx (x i) - idx (x j))) := by positivity
    by_cases h : idx (x i) = idx (x j)
    · rw [if_pos h]; linarith
    · have hij : i ≠ j := fun e => h (by rw [e])
      rw [if_neg h, hF]
      dsimp only
      rw [if_neg hij]
      have h1 := hD1 (dist (x i) (x j)) dist_nonneg
      have h2 := kd_cell hn0 (mem_cell_idx (x i)) (mem_cell_idx (x j))
      rw [kd, ← dist_eq_norm] at h2
      have h3 := mul_le_mul_of_nonneg_left h2 hD.le
      rw [hD']
      linarith
  have hsum := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) =>
    Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) => hA i j
  rw [show ∑ i, ∑ j, F i j = 2 * Gen.energy m n x from Gen.sum_offdiag_eq_two_energy x] at hsum
  simp only [Finset.sum_sub_distrib, ← Finset.mul_sum] at hsum
  -- pairs in the same cell
  have hB : ∑ r ∈ R, 2 * (c * (num x r : ℝ) ^ (1 + m / 2) - C * (num x r : ℝ) ^ 2) ≤
      ∑ i, ∑ j, if idx (x i) = idx (x j) then F i j else 0 := by
    rw [← Finset.sum_fiberwise_of_maps_to (t := R) (g := fun k => idx (x k)) (fun k _ => hR k)]
    refine Finset.sum_le_sum fun r _ => (pair_cell hE hxi r).trans (le_of_eq ?_)
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun j _ => ?_
    have h1 := (Finset.mem_filter.mp hi).2
    by_cases h2 : idx (x j) = r
    · rw [if_pos h2, if_pos (h1.trans h2.symm)]
    · rw [if_neg h2, if_neg fun h => h2 (h.symm.trans h1)]
  -- the interaction of the cells
  have hC1 : ∑ i, ∑ j, kd n (intPt (idx (x i) - idx (x j))) ≤
      kapR n * ∑ r ∈ R, (num x r : ℝ) ^ 2 := by
    have e1 : ∑ i, ∑ j, kd n (intPt (idx (x i) - idx (x j))) =
        ∑ r ∈ R, ∑ s ∈ R, (num x r : ℝ) * (num x s * kd n (intPt (r - s))) := by
      rw [show ∑ i, ∑ j, kd n (intPt (idx (x i) - idx (x j))) =
        ∑ i, (fun r => ∑ s ∈ R, (num x s : ℝ) * kd n (intPt (r - s))) (idx (x i)) from
          Finset.sum_congr rfl fun i _ => sum_idx hR fun s => kd n (intPt (idx (x i) - s)),
        sum_idx hR fun r => ∑ s ∈ R, (num x s : ℝ) * kd n (intPt (r - s))]
      simp only [Finset.mul_sum]
    have e2 : ∀ r s : ℤ × ℤ, (num x r : ℝ) * (num x s * kd n (intPt (r - s))) ≤
        (num x r : ℝ) ^ 2 * kd n (intPt (r - s)) / 2 + (num x s : ℝ) ^ 2 * kd n (intPt (s - r)) / 2 := by
      intro r s
      have hk := kd_pos n (intPt (r - s))
      have hk' : kd n (intPt (s - r)) = kd n (intPt (r - s)) := by
        rw [intPt_sub, intPt_sub, kd_sub_comm]
      rw [hk']
      nlinarith [mul_nonneg hk.le (sq_nonneg ((num x r : ℝ) - num x s))]
    have e3 : ∑ r ∈ R, ∑ s ∈ R, (num x r : ℝ) ^ 2 * kd n (intPt (r - s)) ≤
        kapR n * ∑ r ∈ R, (num x r : ℝ) ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun r _ => ?_
      rw [← Finset.mul_sum, mul_comm]
      exact mul_le_mul_of_nonneg_right (sum_kd_le hn r R) (sq_nonneg _)
    rw [e1]
    refine (Finset.sum_le_sum fun r _ => Finset.sum_le_sum fun s _ => e2 r s).trans ?_
    simp only [Finset.sum_add_distrib, ← Finset.sum_div]
    have e4 : ∑ r ∈ R, ∑ s ∈ R, (num x s : ℝ) ^ 2 * kd n (intPt (s - r)) =
        ∑ r ∈ R, ∑ s ∈ R, (num x r : ℝ) ^ 2 * kd n (intPt (r - s)) := Finset.sum_comm
    rw [e4]; linarith
  have hD2 : ∑ r ∈ R, (C + D' * kapR n) * (num x r : ℝ) ^ 2 ≤
      ∑ r ∈ R, (c / 2 * (num x r : ℝ) ^ (1 + m / 2) + C₂ * num x r) :=
    Finset.sum_le_sum fun r _ => hsq (num x r)
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum,
    sum_num hR] at hD2
  rw [← Finset.mul_sum, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at hB
  have hC2 := mul_le_mul_of_nonneg_left hC1 hD'0.le
  have hq : 0 ≤ ∑ r ∈ R, (num x r : ℝ) ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hq2 : 0 ≤ D' * kapR n * ∑ r ∈ R, (num x r : ℝ) ^ 2 := by positivity
  nlinarith

/-! ### The normalising integral in a square -/

/-- The square with corners `(-L, -L)` and `(L + 1, L + 1)`. -/
def box (L : ℕ) : Set Plane := Local.square (intPt (-(L : ℤ), -(L : ℤ))) (2 * L + 1)

/-- The cells of the square. -/
def boxR (L : ℕ) : Finset (ℤ × ℤ) := Finset.Icc (-(L : ℤ)) L ×ˢ Finset.Icc (-(L : ℤ)) L

lemma mem_box' {L : ℕ} {x : Plane} : x ∈ box L ↔ ∀ i, -(L : ℝ) ≤ x i ∧ x i < L + 1 := by
  refine forall_congr' fun i => ?_
  have e : intPt (-(L : ℤ), -(L : ℤ)) i = -(L : ℝ) := by fin_cases i <;> simp [intPt]
  rw [e, show -(L : ℝ) + (2 * L + 1) = L + 1 by ring]

lemma mem_box {L : ℕ} {x : Plane} : x ∈ box L ↔ idx x ∈ boxR L := by
  have key : ∀ u : ℝ, (-(L : ℝ) ≤ u ∧ u < L + 1) ↔ ⌊u⌋ ∈ Finset.Icc (-(L : ℤ)) L := by
    intro u
    rw [Finset.mem_Icc, Int.le_floor, ← Int.lt_add_one_iff, Int.floor_lt]
    push_cast; rfl
  rw [mem_box', Fin.forall_fin_two, key, key, boxR, Finset.mem_product]
  rfl

lemma measurableSet_box (L : ℕ) : MeasurableSet (box L) := measurableSet_square _ _

lemma volume_box (L : ℕ) : volume (box L) = ENNReal.ofReal ((2 * L + 1) ^ 2) :=
  volume_square _ (by positivity)

lemma cell_zero_subset (L : ℕ) : cell 0 ⊆ box L := fun x hx => by
  rw [mem_box, mem_cell_iff.mp hx, boxR, Finset.mem_product, Finset.mem_Icc]
  simp

lemma Tf_le_Tf_zero (hn : 0 ≤ n) (ξ : Config) (r : ℤ × ℤ) :
    Tf n ξ r ≤ ENNReal.ofReal ((1 + ‖intPt r‖) ^ n) * Tf n ξ 0 := by
  unfold Tf
  rw [← ENNReal.tsum_mul_left]
  refine ENNReal.tsum_le_tsum fun j => ?_
  rw [← mul_assoc]
  refine mul_le_mul_left ?_ _
  rw [kw, kw, ← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal (kd_le_of hn (by positivity) ?_)
  have h : ‖intPt (0 - j)‖ ≤ ‖intPt (r - j)‖ + ‖intPt r‖ := by
    have e : intPt (0 - j) = intPt (r - j) - intPt r := by
      rw [← intPt_sub]; congr 1; abel
    rw [e]; exact norm_sub_le _ _
  nlinarith [norm_nonneg (intPt r), norm_nonneg (intPt (r - j)),
    mul_nonneg (norm_nonneg (intPt r)) (norm_nonneg (intPt (r - j)))]

/-- The normalising integral in a square is at most `e^{Cβ}`. -/
theorem partG_box_le (hn : 2 < n) (hm : n < m) (L : ℕ) (A M : ℝ) (hA : 0 ≤ A) (hM : 0 ≤ M) :
    ∃ C : ℝ, 0 < C ∧ ∀ β μ : ℝ, 0 ≤ β → |μ| ≤ M → ∀ ξ : Config, Tf n ξ 0 ≤ ENNReal.ofReal A →
      partG m n β μ (box L) ξ ≤ ENNReal.ofReal (Real.exp (C * β)) := by
  obtain ⟨c, C, hc, hC, hE⟩ := super_global hn hm
  obtain ⟨D, hD, hD1, -⟩ := V_bounds hn hm
  have hn0 : (0 : ℝ) ≤ n := by linarith
  -- the exterior field
  set G : ℝ := 5 ^ n * ((1 + 2 * L) ^ n * A) with hG
  have hG0 : 0 ≤ G := by positivity
  have hfield : ∀ ξ : Config, Tf n ξ 0 ≤ ENNReal.ofReal A → ∀ x ∈ box L,
      nb n ξ x ≤ ENNReal.ofReal G := by
    intro ξ hξ x hx
    have hr := mem_box.mp hx
    have hnorm : ‖intPt (idx x)‖ ≤ 2 * L := by
      refine norm_le_of_coord fun i => ?_
      rw [boxR, Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc] at hr
      have key : ∀ a : ℤ, -(L : ℤ) ≤ a ∧ a ≤ L → |(a : ℝ)| ≤ L := fun a ha =>
        abs_le.mpr ⟨by exact_mod_cast ha.1, by exact_mod_cast ha.2⟩
      fin_cases i
      · simpa [intPt] using key _ hr.1
      · simpa [intPt] using key _ hr.2
    calc nb n ξ x ≤ ENNReal.ofReal (5 ^ n) * Tf n ξ (idx x) := nb_le_Tf hn0 ξ (mem_cell_idx x)
      _ ≤ ENNReal.ofReal (5 ^ n) * (ENNReal.ofReal ((1 + 2 * L) ^ n) * ENNReal.ofReal A) := by
          refine mul_le_mul_right ((Tf_le_Tf_zero hn0 ξ _).trans (mul_le_mul' ?_ hξ)) _
          exact ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow (by positivity) (by linarith) hn0)
      _ = _ := by
          rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
  -- one cell
  set B : ℝ := C + D * G + M with hB
  have hB0 : 0 < B := by positivity
  obtain ⟨K, hK⟩ := eventually_atTop.mp
    ((tendsto_rpow_atTop (show 0 < m / 2 by linarith)).eventually_ge_atTop (B / c))
  set K' := max K 1 with hK'
  have hK'1 : 1 ≤ K' := le_max_right _ _
  have hone : ∀ k : ℕ, -(B * K') ≤ c * (k : ℝ) ^ (1 + m / 2) - B * k := by
    intro k
    have hkp : 0 ≤ c * (k : ℝ) ^ (1 + m / 2) := by positivity
    rcases le_total K' (k : ℝ) with h | h
    · have hk0 : (0 : ℝ) < k := by linarith
      have h1 := hK k ((le_max_left _ _).trans h)
      rw [div_le_iff₀ hc] at h1
      have h2 : (k : ℝ) ^ (1 + m / 2) = k * (k : ℝ) ^ (m / 2) := by
        rw [Real.rpow_add hk0, Real.rpow_one]
      have h3 := mul_le_mul_of_nonneg_left h1 hk0.le
      have h4 : 0 ≤ B * K' := by positivity
      rw [h2]; nlinarith
    · have := mul_le_mul_of_nonneg_left h hB0.le
      linarith
  refine ⟨(boxR L).card * (B * K') + 1, by positivity, fun β μ hβ hμ ξ hξ => ?_⟩
  set E := (boxR L).card * (B * K') with hEdef
  have hE0 : 0 ≤ E := by positivity
  have hvol : volume (box L) ≠ ⊤ := by rw [volume_box]; exact ENNReal.ofReal_ne_top
  have hpt : ∀ N, ∀ᵐ x : Fin N → Plane, (∀ i, x i ∈ box L) →
      gWeight m n β μ ξ x ≤ ENNReal.ofReal (Real.exp ((E + 1) * β)) * 1 := by
    intro N
    filter_upwards [ae_injective N] with x hxi hx
    rw [mul_one]
    have hnb := fun k => hfield ξ hξ (x k) (hx k)
    have hnt : ∀ k, nb n ξ (x k) ≠ ⊤ := fun k => ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hnb k)
    unfold gWeight
    rw [if_pos fun k => (summable_iff hn hm ξ (x k)).mpr (hnt k)]
    refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_)
    have h1 : ∀ k, -(D * G) ≤ ∑' y : ξ.1, Gen.V m n (dist (x k) y.1) := by
      intro k
      refine le_trans ?_ (inter_ge hn hm hD1 (hnt k))
      have := ENNReal.toReal_le_of_le_ofReal hG0 (hnb k)
      nlinarith
    have h2 := Finset.sum_le_sum fun k (_ : k ∈ Finset.univ) => h1 k
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h2
    have hR : ∀ k, idx (x k) ∈ boxR L := fun k => mem_box.mp (hx k)
    have h3 := hE N x hxi (boxR L) hR
    have hN : (0 : ℝ) ≤ N := Nat.cast_nonneg N
    have h4 : μ * N ≤ M * N := mul_le_mul_of_nonneg_right ((le_abs_self μ).trans hμ) hN
    have h5 := Finset.sum_le_sum fun r (_ : r ∈ boxR L) => hone (num x r)
    rw [Finset.sum_const, nsmul_eq_mul, Finset.sum_sub_distrib, ← Finset.mul_sum,
      ← Finset.mul_sum, sum_num hR] at h5
    have h6 : -E ≤ Gen.energy m n x + ∑ k, ∑' y : ξ.1, Gen.V m n (dist (x k) y.1) - μ * N := by
      rw [hB] at h5
      rw [hEdef, hB]
      nlinarith
    nlinarith [mul_le_mul_of_nonneg_left h6 hβ]
  refine (poissonInt_mono_ae (measurableSet_box L) hpt).trans (le_of_eq ?_)
  rw [poissonInt_const_mul ENNReal.ofReal_ne_top (fun _ _ => 1), poissonInt_one hvol, mul_one]

end LJ.Exp
