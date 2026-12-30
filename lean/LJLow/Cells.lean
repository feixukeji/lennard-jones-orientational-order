import LJLow.Shapes
import LJLow.GibbsA
import LJLow.Sol

/-!
# Cells: the decay of `v_{cc'}`, and the sums over the boundary of a set of squares
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace LJ.Low

open LJ LJ.LowStatement
open LJ.Local (intPt)

namespace Cl

variable {M : ℕ}

lemma mem_cell (hM : 0 < M) {z : Plane} {c : ℤ × ℤ} : z ∈ cell M c ↔ cellIx M z = c := by
  have h0 : (0 : ℝ) < M := by exact_mod_cast hM
  unfold cell cellIx
  rw [Prod.ext_iff, Int.floor_eq_iff, Int.floor_eq_iff, Set.mem_ofPred_eq, div_le_iff₀ h0, div_le_iff₀ h0, lt_div_iff₀ h0, lt_div_iff₀ h0,
    mul_comm (z 0), mul_comm (z 1)]

lemma cellSq_cellIx (hM : 0 < M) (z : Plane) : cellSq M (cellIx M z) = sqIx z := by
  unfold cellSq cellIx sqIx
  exact Prod.ext (Int.natCast_mul_floor_div_cancel hM.ne' _) (Int.natCast_mul_floor_div_cancel hM.ne' _)

/-- The vector which belongs to a difference of cells. -/
noncomputable def cv (M : ℕ) (w : ℤ × ℤ) : Plane := (1 / M : ℝ) • intPt w

lemma cv_zero (M : ℕ) (w : ℤ × ℤ) : cv M w 0 = w.1 / M := by simp [cv, intPt]; ring
lemma cv_one (M : ℕ) (w : ℤ × ℤ) : cv M w 1 = w.2 / M := by simp [cv, intPt]; ring

lemma norm_cv (M : ℕ) (w : ℤ × ℤ) : ‖cv M w‖ = cellNorm M w := by
  unfold cellNorm
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_two, cv_zero, cv_one]
  simp only [Real.norm_eq_abs, sq_abs]
  rw [div_pow, div_pow, ← add_div, Real.sqrt_div (by positivity), Real.sqrt_sq (Nat.cast_nonneg M)]

lemma cv_add (M : ℕ) (w w' : ℤ × ℤ) : cv M (w + w') = cv M w + cv M w' := by
  ext i; fin_cases i
  · change cv M (w + w') 0 = cv M w 0 + cv M w' 0; rw [cv_zero, cv_zero, cv_zero]; push_cast [Prod.fst_add]; ring
  · change cv M (w + w') 1 = cv M w 1 + cv M w' 1; rw [cv_one, cv_one, cv_one]; push_cast [Prod.snd_add]; ring

lemma cell_add (c u : ℤ × ℤ) {z : Plane} : z ∈ cell M (c + u) ↔ z - cv M u ∈ cell M c := by
  unfold cell
  simp only [Set.mem_ofPred_eq, PiLp.sub_apply, cv_zero, cv_one, Prod.fst_add, Prod.snd_add]
  push_cast
  have e : ∀ a b t : ℝ, ((a + b) / M ≤ t ↔ a / M ≤ t - b / M) ∧ (t < (a + b + 1) / M ↔ t - b / M < (a + 1) / M) := fun a b t => by
    constructor
    · rw [le_sub_iff_add_le, add_div]
    · rw [sub_lt_iff_lt_add]
      have : (a + b + 1) / (M : ℝ) = (a + 1) / M + b / M := by ring
      rw [this]
  rw [(e _ _ _).1, (e _ _ _).2, (e _ _ _).1, (e _ _ _).2]

lemma attr_add (n : ℝ) (c c' u : ℤ × ℤ) : attr n M (c + u) (c' + u) = attr n M c c' := by
  unfold attr
  congr 1
  ext t
  constructor
  · rintro ⟨x, hx, y, hy, rfl⟩
    refine ⟨x - cv M u, (cell_add c u).mp hx, y - cv M u, (cell_add c' u).mp hy, ?_⟩
    rw [dist_sub_right]
  · rintro ⟨x, hx, y, hy, rfl⟩
    refine ⟨x + cv M u, (cell_add c u).mpr (by rwa [add_sub_cancel_right]), y + cv M u, (cell_add c' u).mpr (by rwa [add_sub_cancel_right]), ?_⟩
    rw [dist_add_right]

lemma attr_eq (n : ℝ) (c c' : ℤ × ℤ) : attr n M c c' = attr n M 0 (c' - c) := by
  have h := attr_add (M := M) n 0 (c' - c) c
  rw [zero_add, sub_add_cancel] at h
  exact h

lemma attr_comm (n : ℝ) (c c' : ℤ × ℤ) : attr n M c c' = attr n M c' c := by
  unfold attr
  congr 1
  ext t
  constructor
  · rintro ⟨x, hx, y, hy, rfl⟩; exact ⟨y, hy, x, hx, by rw [dist_comm]⟩
  · rintro ⟨x, hx, y, hy, rfl⟩; exact ⟨y, hy, x, hx, by rw [dist_comm]⟩

lemma attr_neg (n : ℝ) (w : ℤ × ℤ) : attr n M 0 (-w) = attr n M 0 w := by
  rw [attr_comm, attr_eq, zero_sub, neg_neg]

lemma V_ge_neg_one {n : ℝ} (hn : 0 < n) (hn12 : n < 12) {r : ℝ} (hr : 0 ≤ r) : -1 ≤ Gen.V 12 n r := by
  rcases hr.eq_or_lt with h | h
  · rw [← h]; unfold Gen.V; rw [Real.zero_rpow (by norm_num), Real.zero_rpow (by linarith)]; norm_num
  · by_cases h1 : r = 1
    · rw [h1]; unfold Gen.V
      rw [Real.one_rpow, Real.one_rpow, mul_one, mul_one, le_div_iff₀ (by linarith)]; linarith
    · exact (Gen.V_gt hn hn12 h h1).le

lemma attr_bdd {n : ℝ} (hn : 0 < n) (hn12 : n < 12) (c c' : ℤ × ℤ) :
    BddAbove {t | ∃ x ∈ cell M c, ∃ y ∈ cell M c', t = max (-Gen.V 12 n (dist x y)) 0} := by
  refine ⟨1, ?_⟩
  rintro t ⟨x, _, y, _, rfl⟩
  exact max_le (by linarith [V_ge_neg_one hn hn12 (dist_nonneg (x := x) (y := y))]) zero_le_one

lemma attr_nonneg (n : ℝ) (c c' : ℤ × ℤ) : 0 ≤ attr n M c c' := by
  refine Real.sSup_nonneg ?_
  rintro t ⟨x, _, y, _, rfl⟩
  exact le_max_right _ _

lemma attr_le_one {n : ℝ} (hn : 0 < n) (hn12 : n < 12) (c c' : ℤ × ℤ) : attr n M c c' ≤ 1 := by
  refine Real.sSup_le ?_ zero_le_one
  rintro t ⟨x, _, y, _, rfl⟩
  exact max_le (by linarith [V_ge_neg_one hn hn12 (dist_nonneg (x := x) (y := y))]) zero_le_one

/-- `V ≥ -v_{cc'}` for points in the cells `c`, `c'`. -/
lemma neg_attr_le {n : ℝ} (hn : 0 < n) (hn12 : n < 12) {c c' : ℤ × ℤ} {x y : Plane} (hx : x ∈ cell M c) (hy : y ∈ cell M c') :
    -attr n M c c' ≤ Gen.V 12 n ‖x - y‖ := by
  have h := le_csSup (attr_bdd hn hn12 c c') ⟨x, hx, y, hy, rfl⟩
  have h1 := le_max_left (-Gen.V 12 n (dist x y)) 0
  rw [← dist_eq_norm]
  unfold attr
  linarith

lemma attr_bound {n : ℝ} (hn : 2 < n) (hn12 : n < 12) : ∃ D : ℝ, 0 < D ∧ ∀ M : ℕ, 2 ≤ M → ∀ w : ℤ × ℤ, attr n M 0 w ≤ D * dcy n (cv M w) := by
  obtain ⟨D, hD, h⟩ := GB.V_ge hn hn12
  refine ⟨D * 2 ^ n, by positivity, fun M hM w => ?_⟩
  have hM0 : (2 : ℝ) ≤ M := by exact_mod_cast hM
  have hMp : (0 : ℝ) < M := by linarith
  have hd := (dcy_pos n (cv M w)).le
  refine Real.sSup_le ?_ (by positivity)
  rintro t ⟨x, hx, y, hy, rfl⟩
  refine max_le ?_ (by positivity)
  have h1 := h (y - x)
  rw [norm_sub_rev, ← dist_eq_norm] at h1
  have h2 : ‖y - x - cv M w‖ ≤ 1 := by
    have hx0 := hx.1; have hx1 := hx.2; have hy0 := hy.1; have hy1 := hy.2
    simp only [Prod.fst_zero, Prod.snd_zero, Int.cast_zero, zero_div, zero_add] at hx0 hx1
    have h3 : (1 : ℝ) / M ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hM0
    have e0 : ((w.1 : ℝ) + 1) / M = w.1 / M + 1 / M := add_div _ _ _
    have e1 : ((w.2 : ℝ) + 1) / M = w.2 / M + 1 / M := add_div _ _ _
    rw [e0] at hy0; rw [e1] at hy1
    refine Jn.norm_le_coord (a := 1 / 2) (b := 1 / 2) zero_le_one ?_ ?_ (by norm_num)
    · rw [PiLp.sub_apply, PiLp.sub_apply, cv_zero, abs_le]
      constructor <;> linarith [hx0.1, hx0.2, hy0.1, hy0.2]
    · rw [PiLp.sub_apply, PiLp.sub_apply, cv_one, abs_le]
      constructor <;> linarith [hx1.1, hx1.2, hy1.1, hy1.2]
  have h3 := mul_le_mul_of_nonneg_left (GB.dcy_near (r := n) (by linarith) h2) hD.le
  linarith

/-- Weighted sums of the `v_w`. -/
lemma summable_attr {n q : ℝ} (hn : 2 < n) (hn12 : n < 12) (hq : 0 ≤ q) (hqn : q + 2 < n) (hM : 2 ≤ M) :
    Summable fun w : ℤ × ℤ => (1 + cellNorm M w) ^ q * attr n M 0 w := by
  obtain ⟨D, hD, h⟩ := attr_bound hn hn12
  have hM0 : (2 : ℝ) ≤ M := by exact_mod_cast hM
  have h1 := (GB.summable_grid (q := n - q) (by linarith) (s := 1 / M) (by positivity) (by rw [div_le_one (by linarith)]; linarith)).mul_left D
  refine Summable.of_nonneg_of_le (fun w => mul_nonneg (Real.rpow_nonneg (by rw [← norm_cv]; positivity) _) (attr_nonneg _ _ _)) (fun w => ?_) h1
  have h2 : (0 : ℝ) < 1 + ‖cv M w‖ := by positivity
  rw [← norm_cv]
  refine (mul_le_mul_of_nonneg_left (h M hM w) (Real.rpow_nonneg h2.le _)).trans (le_of_eq ?_)
  change _ = D * dcy (n - q) (cv M w)
  unfold dcy
  rw [show -(n - q) = q + -n by ring, Real.rpow_add h2]
  ring

/-! ### The cells of a set of squares -/

/-- The cells in the squares of `G`. -/
noncomputable def cells (M : ℕ) (G : Finset Site) : Finset Site :=
  G.biUnion fun q => Finset.Ico (M * q.1 : ℤ) (M * q.1 + M) ×ˢ Finset.Ico (M * q.2 : ℤ) (M * q.2 + M)

lemma div_eq_iff_mem (hM : 0 < M) (c q : ℤ) : c / M = q ↔ (M : ℤ) * q ≤ c ∧ c < M * q + M := by
  have h0 : (0 : ℤ) < M := by exact_mod_cast hM
  constructor
  · rintro rfl
    exact ⟨Int.mul_ediv_self_le h0.ne', by have := Int.lt_mul_ediv_self_add (x := c) h0; linarith⟩
  · rintro ⟨h1, h2⟩
    exact (Int.ediv_eq_iff_of_pos h0).mpr ⟨by linarith, by linarith⟩

lemma mem_cells (hM : 0 < M) {G : Finset Site} {c : Site} : c ∈ cells M G ↔ cellSq M c ∈ G := by
  simp only [cells, Finset.mem_biUnion, Finset.mem_product, Finset.mem_Ico]
  constructor
  · rintro ⟨q, hq, h1, h2⟩
    rw [← div_eq_iff_mem hM] at h1 h2
    have : cellSq M c = q := Prod.ext h1 h2
    rwa [this]
  · intro h
    exact ⟨_, h, (div_eq_iff_mem hM _ _).mp rfl, (div_eq_iff_mem hM _ _).mp rfl⟩

lemma card_cells (hM : 0 < M) (G : Finset Site) : (cells M G).card = M ^ 2 * G.card := by
  unfold cells
  rw [Finset.card_biUnion]
  · rw [Finset.sum_congr rfl fun q _ => show _ = M ^ 2 by
      rw [Finset.card_product, Int.card_Ico, Int.card_Ico, add_sub_cancel_left, add_sub_cancel_left, Int.toNat_natCast, pow_two],
      Finset.sum_const, smul_eq_mul, mul_comm]
  · intro q _ q' _ hne
    refine Finset.disjoint_left.mpr fun c hc hc' => hne ?_
    simp only [Finset.mem_product, Finset.mem_Ico] at hc hc'
    rw [← div_eq_iff_mem hM, ← div_eq_iff_mem hM] at hc hc'
    exact Prod.ext (hc.1.symm.trans hc'.1) (hc.2.symm.trans hc'.2)

/-- The number of cells which leave `G` under a shift. -/
noncomputable def ncr (M : ℕ) (G : Finset Site) (w : Site) : ℕ := ((cells M G).filter fun c => c + w ∉ cells M G).card

lemma ncr_add (M : ℕ) (G : Finset Site) (w w' : Site) : ncr M G (w + w') ≤ ncr M G w + ncr M G w' := by
  classical
  have h : ((cells M G).filter fun c => c + (w + w') ∉ cells M G) ⊆ ((cells M G).filter fun c => c + w ∉ cells M G) ∪
      ((cells M G).filter fun c => c + w' ∉ cells M G).image (· - w) := fun c hc => by
    obtain ⟨h1, h2⟩ := Finset.mem_filter.mp hc
    by_cases h3 : c + w ∈ cells M G
    · refine Finset.mem_union_right _ (Finset.mem_image.mpr ⟨c + w, Finset.mem_filter.mpr ⟨h3, by rwa [add_assoc]⟩, add_sub_cancel_right _ _⟩)
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨h1, h3⟩)
  exact (Finset.card_le_card h).trans ((Finset.card_union_le _ _).trans (Nat.add_le_add_left Finset.card_image_le _))

lemma ncr_zero (M : ℕ) (G : Finset Site) : ncr M G 0 = 0 := by
  unfold ncr
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro c hc h
  rw [add_zero] at h; exact h hc

lemma ncr_smul (M : ℕ) (G : Finset Site) (e : Site) (k : ℕ) : ncr M G (k • e) ≤ k * ncr M G e := by
  induction k with
  | zero => rw [zero_smul, ncr_zero, zero_mul]
  | succ k ih => rw [succ_nsmul, Nat.succ_mul]; exact (ncr_add _ _ _ _).trans (Nat.add_le_add_right ih _)

lemma ncr_dir (hM : 0 < M) (G : Finset Site) {e : Site} (he : IsDir e) : ncr M G e ≤ M * bd (G : Set Site) := by
  classical
  have hM' : (0 : ℤ) < M := by exact_mod_cast hM
  rw [bd_eq_card]
  unfold ncr
  refine Finset.card_le_mul_card_image_of_maps_to (f := fun c => (cellSq M c, e)) (fun c hc => ?_) M fun p _ => ?_
  · obtain ⟨h1, h2⟩ := Finset.mem_filter.mp hc
    rw [mem_cells hM] at h1 h2
    refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨h1, mem_dirs.mpr he⟩, fun h3 => h2 ?_⟩
    have h4 : cellSq M (c + e) = cellSq M c ∨ cellSq M (c + e) = cellSq M c + e := by
      obtain ⟨a1, a2⟩ := (div_eq_iff_mem hM c.1 _).mp rfl
      obtain ⟨b1, b2⟩ := (div_eq_iff_mem hM c.2 _).mp rfl
      have key : ∀ a q s : ℤ, (M : ℤ) * q ≤ a → a < M * q + M → (s = 0 ∨ s = 1 ∨ s = -1) → (a + s) / M = q ∨ (a + s) / M = q + s := by
        intro a q s h1 h2 hs
        by_cases h5 : (M : ℤ) * q ≤ a + s ∧ a + s < M * q + M
        · exact Or.inl ((div_eq_iff_mem hM _ _).mpr h5)
        · refine Or.inr ((div_eq_iff_mem hM _ _).mpr ?_)
          rcases hs with rfl | rfl | rfl
          · exact absurd ⟨by linarith, by linarith⟩ h5
          · constructor
            · by_contra h6; exact h5 ⟨by linarith, by push Not at h6; linarith⟩
            · linarith
          · constructor
            · linarith
            · by_contra h6; exact h5 ⟨by push Not at h6; linarith, by linarith⟩
      rcases he with rfl | rfl | rfl | rfl
      · rcases key c.1 _ 1 a1 a2 (by simp) with h | h
        · left; exact Prod.ext h (by simp [cellSq])
        · right; exact Prod.ext h (by simp [cellSq])
      · rcases key c.2 _ 1 b1 b2 (by simp) with h | h
        · left; exact Prod.ext (by simp [cellSq]) h
        · right; exact Prod.ext (by simp [cellSq]) h
      · rcases key c.1 _ (-1) a1 a2 (by simp) with h | h
        · left; exact Prod.ext h (by simp [cellSq])
        · right; exact Prod.ext h (by simp [cellSq])
      · rcases key c.2 _ (-1) b1 b2 (by simp) with h | h
        · left; exact Prod.ext (by simp [cellSq]) h
        · right; exact Prod.ext (by simp [cellSq]) h
    rcases h4 with h4 | h4
    · rw [h4]; exact h1
    · rw [h4]; exact h3
  · -- the cells of one square at one side
    have hsub : ∀ c ∈ ((cells M G).filter fun c => c + e ∉ cells M G).filter fun c => (cellSq M c, e) = p,
        cellSq M c = p.1 ∧ cellSq M (c + e) ≠ p.1 := fun c hc => by
      obtain ⟨h1, h2⟩ := Finset.mem_filter.mp hc
      obtain ⟨h3, h4⟩ := Finset.mem_filter.mp h1
      have h5 : cellSq M c = p.1 := congrArg Prod.fst h2
      refine ⟨h5, fun h6 => h4 ?_⟩
      rw [mem_cells hM, h6, ← h5, ← mem_cells hM]; exact h3
    have hcard : ∀ u : ℤ, (Finset.Ico (M * u : ℤ) (M * u + M)).card = M := fun u => by
      rw [Int.card_Ico, add_sub_cancel_left, Int.toNat_natCast]
    have hne : ∀ a q s : ℤ, (M : ℤ) * q ≤ a → a < M * q + M → (a + s) / M ≠ q → ¬((M : ℤ) * q ≤ a + s ∧ a + s < M * q + M) :=
      fun a q s _ _ h h' => h ((div_eq_iff_mem hM _ _).mpr h')
    rcases he with rfl | rfl | rfl | rfl
    · refine (Finset.card_le_card (t := (Finset.Ico (M * p.1.2 : ℤ) (M * p.1.2 + M)).image fun t => ((M * p.1.1 + M - 1 : ℤ), t)) fun c hc => ?_).trans
        (Finset.card_image_le.trans (hcard _).le)
      obtain ⟨h1, h2⟩ := hsub c hc
      obtain ⟨a1, a2⟩ := (div_eq_iff_mem hM c.1 p.1.1).mp (congrArg Prod.fst h1)
      have h3 : (c.1 + 1) / M ≠ p.1.1 := fun h => h2 (Prod.ext h (by simpa [cellSq] using congrArg Prod.snd h1))
      have h4 := hne _ _ _ a1 a2 h3
      exact Finset.mem_image.mpr ⟨c.2, Finset.mem_Ico.mpr ((div_eq_iff_mem hM _ _).mp (congrArg Prod.snd h1)), Prod.ext (by dsimp only; omega) rfl⟩
    · refine (Finset.card_le_card (t := (Finset.Ico (M * p.1.1 : ℤ) (M * p.1.1 + M)).image fun t => (t, (M * p.1.2 + M - 1 : ℤ))) fun c hc => ?_).trans
        (Finset.card_image_le.trans (hcard _).le)
      obtain ⟨h1, h2⟩ := hsub c hc
      obtain ⟨a1, a2⟩ := (div_eq_iff_mem hM c.2 p.1.2).mp (congrArg Prod.snd h1)
      have h3 : (c.2 + 1) / M ≠ p.1.2 := fun h => h2 (Prod.ext (by simpa [cellSq] using congrArg Prod.fst h1) h)
      have h4 := hne _ _ _ a1 a2 h3
      exact Finset.mem_image.mpr ⟨c.1, Finset.mem_Ico.mpr ((div_eq_iff_mem hM _ _).mp (congrArg Prod.fst h1)), Prod.ext rfl (by dsimp only; omega)⟩
    · refine (Finset.card_le_card (t := (Finset.Ico (M * p.1.2 : ℤ) (M * p.1.2 + M)).image fun t => ((M * p.1.1 : ℤ), t)) fun c hc => ?_).trans
        (Finset.card_image_le.trans (hcard _).le)
      obtain ⟨h1, h2⟩ := hsub c hc
      obtain ⟨a1, a2⟩ := (div_eq_iff_mem hM c.1 p.1.1).mp (congrArg Prod.fst h1)
      have h3 : (c.1 + -1) / M ≠ p.1.1 := fun h => h2 (Prod.ext h (by simpa [cellSq] using congrArg Prod.snd h1))
      have h4 := hne _ _ _ a1 a2 h3
      exact Finset.mem_image.mpr ⟨c.2, Finset.mem_Ico.mpr ((div_eq_iff_mem hM _ _).mp (congrArg Prod.snd h1)), Prod.ext (by dsimp only; omega) rfl⟩
    · refine (Finset.card_le_card (t := (Finset.Ico (M * p.1.1 : ℤ) (M * p.1.1 + M)).image fun t => (t, (M * p.1.2 : ℤ))) fun c hc => ?_).trans
        (Finset.card_image_le.trans (hcard _).le)
      obtain ⟨h1, h2⟩ := hsub c hc
      obtain ⟨a1, a2⟩ := (div_eq_iff_mem hM c.2 p.1.2).mp (congrArg Prod.snd h1)
      have h3 : (c.2 + -1) / M ≠ p.1.2 := fun h => h2 (Prod.ext (by simpa [cellSq] using congrArg Prod.fst h1) h)
      have h4 := hne _ _ _ a1 a2 h3
      exact Finset.mem_image.mpr ⟨c.1, Finset.mem_Ico.mpr ((div_eq_iff_mem hM _ _).mp (congrArg Prod.fst h1)), Prod.ext rfl (by dsimp only; omega)⟩

/-- `|w|₁`. -/
def l1 (w : Site) : ℕ := w.1.natAbs + w.2.natAbs

lemma ncr_le (hM : 0 < M) (G : Finset Site) (w : Site) : ncr M G w ≤ l1 w * (M * bd (G : Set Site)) := by
  have h : ∀ a : ℤ, ∃ s : ℤ, (s = 1 ∨ s = -1) ∧ a = a.natAbs * s := fun a => by
    rcases Int.natAbs_eq a with h | h
    · exact ⟨1, Or.inl rfl, by rw [mul_one]; exact h⟩
    · exact ⟨-1, Or.inr rfl, by rw [mul_neg_one]; exact h⟩
  obtain ⟨s, hs, h1⟩ := h w.1
  obtain ⟨t, ht, h2⟩ := h w.2
  have e : w = w.1.natAbs • ((s, 0) : Site) + w.2.natAbs • ((0, t) : Site) := by
    refine Prod.ext ?_ ?_
    · rw [Prod.fst_add, Prod.smul_fst, Prod.smul_fst, smul_zero, add_zero, nsmul_eq_mul]; exact h1
    · rw [Prod.snd_add, Prod.smul_snd, Prod.smul_snd, smul_zero, zero_add, nsmul_eq_mul]; exact h2
  have d1 : IsDir ((s, 0) : Site) := by rcases hs with rfl | rfl <;> simp [IsDir]
  have d2 : IsDir ((0, t) : Site) := by rcases ht with rfl | rfl <;> simp [IsDir]
  calc ncr M G w = ncr M G (w.1.natAbs • ((s, 0) : Site) + w.2.natAbs • ((0, t) : Site)) := by rw [← e]
    _ ≤ w.1.natAbs * ncr M G (s, 0) + w.2.natAbs * ncr M G (0, t) := (ncr_add _ _ _ _).trans (Nat.add_le_add (ncr_smul _ _ _ _) (ncr_smul _ _ _ _))
    _ ≤ w.1.natAbs * (M * bd (G : Set Site)) + w.2.natAbs * (M * bd (G : Set Site)) :=
        Nat.add_le_add (Nat.mul_le_mul_left _ (ncr_dir hM G d1)) (Nat.mul_le_mul_left _ (ncr_dir hM G d2))
    _ = _ := by unfold l1; ring

lemma l1_le (hM : 0 < M) (w : Site) : (l1 w : ℝ) ≤ 2 * M * cellNorm M w := by
  have hM0 : (0 : ℝ) < M := by exact_mod_cast hM
  have h1 : 2 * M * cellNorm M w = 2 * √((w.1 : ℝ) ^ 2 + (w.2 : ℝ) ^ 2) := by unfold cellNorm; field_simp
  rw [h1]
  have h2 : |(w.1 : ℝ)| ≤ √((w.1 : ℝ) ^ 2 + (w.2 : ℝ) ^ 2) := Real.abs_le_sqrt (by nlinarith [sq_nonneg (w.2 : ℝ)])
  have h3 : |(w.2 : ℝ)| ≤ √((w.1 : ℝ) ^ 2 + (w.2 : ℝ) ^ 2) := Real.abs_le_sqrt (by nlinarith [sq_nonneg (w.1 : ℝ)])
  unfold l1
  push_cast [Nat.cast_natAbs]
  linarith

open Classical in
/-- Sums over the pairs of cells `c ⊆ G`, `c' ⊄ G`. -/
theorem boundary_sum (hM : 0 < M) (G : Finset Site) {f : Site → ℝ} (hf : ∀ w, 0 ≤ f w) (hs : Summable fun w => (l1 w : ℝ) * f w) (hs0 : Summable f) :
    ∑ c ∈ cells M G, ∑' c' : Site, (if c' ∈ cells M G then 0 else f (c' - c)) ≤ M * (∑' w, (l1 w : ℝ) * f w) * bd (G : Set Site) := by
  have h1 : ∀ c : Site, ∑' c' : Site, (if c' ∈ cells M G then 0 else f (c' - c)) = ∑' w : Site, (if c + w ∈ cells M G then 0 else f w) := fun c => by
    rw [← (Equiv.addLeft c).tsum_eq]
    refine tsum_congr fun w => ?_
    change (if c + w ∈ cells M G then 0 else f (c + w - c)) = _
    rw [add_sub_cancel_left]
  have hsc : ∀ c : Site, Summable fun w : Site => if c + w ∈ cells M G then 0 else f w := fun c =>
    Summable.of_nonneg_of_le (fun w => by split_ifs; exacts [le_refl _, hf w]) (fun w => by split_ifs; exacts [hf w, le_refl _]) hs0
  simp_rw [h1]
  rw [← Summable.tsum_finsetSum fun c _ => hsc c]
  have h2 : ∀ w : Site, ∑ c ∈ cells M G, (if c + w ∈ cells M G then 0 else f w) = ncr M G w * f w := fun w => by
    rw [Finset.sum_ite, Finset.sum_const_zero, zero_add, Finset.sum_const, nsmul_eq_mul]; rfl
  simp_rw [h2]
  have h3 : ∀ w : Site, (ncr M G w : ℝ) * f w ≤ M * bd (G : Set Site) * ((l1 w : ℝ) * f w) := fun w => by
    have h4 : (ncr M G w : ℝ) ≤ l1 w * (M * bd (G : Set Site)) := by exact_mod_cast ncr_le hM G w
    exact (mul_le_mul_of_nonneg_right h4 (hf w)).trans (le_of_eq (by ring))
  have hs1 := hs.mul_left (M * bd (G : Set Site) : ℝ)
  have h4 := (Summable.of_nonneg_of_le (fun w => mul_nonneg (Nat.cast_nonneg _) (hf w)) h3 hs1).tsum_le_tsum h3 hs1
  rw [tsum_mul_left] at h4
  linarith

/-! ### The attraction from outside -/

lemma cellNorm_nonneg (M : ℕ) (w : ℤ × ℤ) : 0 ≤ cellNorm M w := by rw [← norm_cv]; exact norm_nonneg _

/-- `v_w` for `|w| ≥ K`, and `0` otherwise. -/
noncomputable def far (n : ℝ) (M K : ℕ) (w : Site) : ℝ := if (K : ℝ) ≤ cellNorm M w then attr n M 0 w else 0

lemma far_nonneg (n : ℝ) (M K : ℕ) (w : Site) : 0 ≤ far n M K w := by
  unfold far; split_ifs; exacts [attr_nonneg _ _ _, le_refl _]

lemma far_le (n : ℝ) (M K : ℕ) (w : Site) : far n M K w ≤ attr n M 0 w := by
  unfold far; split_ifs; exacts [le_refl _, attr_nonneg _ _ _]

lemma summable_far {n : ℝ} (hn : 3 < n) (hn12 : n < 12) (hM : 2 ≤ M) (K : ℕ) :
    Summable (far n M K) ∧ Summable fun w => (l1 w : ℝ) * far n M K w := by
  have hM0 : 0 < M := by omega
  have h0 := summable_attr (M := M) (q := 0) (by linarith) hn12 le_rfl (by linarith) hM
  have h1 := summable_attr (M := M) (q := 1) (by linarith) hn12 zero_le_one (by linarith) hM
  simp only [Real.rpow_zero, one_mul] at h0
  simp only [Real.rpow_one] at h1
  refine ⟨Summable.of_nonneg_of_le (far_nonneg n M K) (far_le n M K) h0, ?_⟩
  refine Summable.of_nonneg_of_le (fun w => mul_nonneg (Nat.cast_nonneg _) (far_nonneg n M K w)) (fun w => ?_) (h1.mul_left (2 * M : ℝ))
  have h2 := l1_le hM0 w
  have h3 := cellNorm_nonneg M w
  have h4 : (l1 w : ℝ) ≤ 2 * M * (1 + cellNorm M w) := h2.trans (mul_le_mul_of_nonneg_left (by linarith) (by positivity))
  exact (mul_le_mul h4 (far_le n M K w) (far_nonneg n M K w) (by positivity)).trans (le_of_eq (by ring))

/-- `∑_w |w|₁ v_w` over `|w| ≥ K`. -/
noncomputable def farSum (n : ℝ) (M K : ℕ) : ℝ := M * ∑' w, (l1 w : ℝ) * far n M K w

lemma cell_far (hM : 0 < M) {K : ℕ} {G : Finset Site} {X : Finset Plane} (h : occNbhd K (X : Set Plane) ⊆ G) {x : Plane} (hx : x ∈ X)
    {c' : Site} (hc : c' ∉ cells M G) : (K : ℝ) ≤ cellNorm M (c' - cellIx M x) := by
  have hM' : (0 : ℤ) < M := by exact_mod_cast hM
  have hMr : (0 : ℝ) < M := by exact_mod_cast hM
  by_contra hlt
  push Not at hlt
  set c := cellIx M x with hcdef
  have key : ∀ (a b : ℤ), |a - b| < K * M → |a / M - b / M| ≤ K := fun a b hab => by
    rw [abs_lt] at hab
    have h1 : a / M ≤ b / M + K := by
      rw [← Int.add_mul_ediv_right b K hM'.ne']; exact Int.ediv_le_ediv hM' (by linarith)
    have h2 : b / M ≤ a / M + K := by
      rw [← Int.add_mul_ediv_right a K hM'.ne']; exact Int.ediv_le_ediv hM' (by linarith)
    rw [abs_le]; constructor <;> linarith
  have h1 : √(((c' - c).1 : ℝ) ^ 2 + ((c' - c).2 : ℝ) ^ 2) < K * M := by
    unfold cellNorm at hlt; rwa [div_lt_iff₀ hMr] at hlt
  have h2 : |((c' - c).1 : ℝ)| < K * M := (Real.abs_le_sqrt (by nlinarith [sq_nonneg ((c' - c).2 : ℝ)])).trans_lt h1
  have h3 : |((c' - c).2 : ℝ)| < K * M := (Real.abs_le_sqrt (by nlinarith [sq_nonneg ((c' - c).1 : ℝ)])).trans_lt h1
  have h2' : |c'.1 - c.1| < K * M := by exact_mod_cast h2
  have h3' : |c'.2 - c.2| < K * M := by exact_mod_cast h3
  refine hc ((mem_cells hM).mpr (Finset.mem_coe.mp (h (mem_occNbhd.mpr ⟨x, hx, ?_, ?_⟩))))
  · rw [← cellSq_cellIx hM x]; exact key _ _ h2'
  · rw [← cellSq_cellIx hM x]; exact key _ _ h3'

theorem outerAttr_le {n : ℝ} (hn : 3 < n) (hn12 : n < 12) (hM : 2 ≤ M) {K : ℕ} {G : Finset Site} {X : Finset Plane}
    (h : occNbhd K (X : Set Plane) ⊆ G) : outerAttr n M G X ≤ farSum n M K * bd (G : Set Site) := by
  classical
  have hM0 : 0 < M := by omega
  obtain ⟨s1, s2⟩ := summable_far hn hn12 hM K
  have h1 := boundary_sum hM0 G (far_nonneg n M K) s2 s1
  refine le_trans ?_ h1
  unfold outerAttr
  have h2 : ∀ c ∈ X.image (cellIx M), (∑' c' : Site, if cellSq M c' ∈ (G : Set Site) then 0 else attr n M c c') =
      ∑' c' : Site, if c' ∈ cells M G then 0 else far n M K (c' - c) := fun c hc => by
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hc
    refine tsum_congr fun c' => ?_
    by_cases h3 : c' ∈ cells M G
    · rw [ite_eq_left h3, ite_eq_left (Finset.mem_coe.mpr ((mem_cells hM0).mp h3))]
    · rw [ite_eq_right h3, ite_eq_right fun h4 => h3 ((mem_cells hM0).mpr (Finset.mem_coe.mp h4)), attr_eq]
      unfold far
      rw [ite_eq_left (cell_far hM0 h hx h3)]
  have h3 : (∑ c ∈ X.image (cellIx M), ∑' c' : Site, if cellSq M c' ∈ (G : Set Site) then 0 else attr n M c c') =
      ∑ c ∈ X.image (cellIx M), ∑' c' : Site, if c' ∈ cells M G then 0 else far n M K (c' - c) := Finset.sum_congr rfl h2
  refine le_trans (le_of_eq ?_) (le_trans (le_of_eq h3) ?_)
  · congr!
  refine Finset.sum_le_sum_of_subset_of_nonneg (fun c hc => ?_) fun c _ _ => tsum_nonneg fun c' => ?_
  · obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hc
    rw [mem_cells hM0, cellSq_cellIx hM0]
    exact Finset.mem_coe.mp (h (sqIx_mem_occNbhd hx))
  · split_ifs; exacts [le_refl _, far_nonneg _ _ _ _]

lemma outerAttr_nonneg (n : ℝ) (M : ℕ) (G : Set Site) (X : Finset Plane) : 0 ≤ outerAttr n M G X :=
  Finset.sum_nonneg fun _ _ => tsum_nonneg fun _ => by split_ifs; exacts [le_refl _, attr_nonneg _ _ _]

/-- For `n > 4` the attraction from distances `≥ K` is `o(1/K)` per boundary bond. -/
theorem farSum_small {n : ℝ} (hn : 4 < n) (hn12 : n < 12) (hM : 2 ≤ M) {ε : ℝ} (hε : 0 < ε) : ∃ K₁ : ℕ, ∀ K : ℕ, K₁ ≤ K → K * farSum n M K ≤ ε := by
  have hM0 : 0 < M := by omega
  have hs := summable_attr (M := M) (q := 2) (by linarith) hn12 zero_le_two (by linarith) hM
  set h : Site → ℝ := fun w => (1 + cellNorm M w) ^ (2 : ℝ) * attr n M 0 w with hh
  have hh0 : ∀ w, 0 ≤ h w := fun w => mul_nonneg (Real.rpow_nonneg (by linarith [cellNorm_nonneg M w]) _) (attr_nonneg _ _ _)
  have h1 : Tendsto (fun K : ℕ => ∑' w : Site, if (K : ℝ) ≤ cellNorm M w then h w else 0) atTop (𝓝 (∑' _w : Site, (0 : ℝ))) := by
    refine tendsto_tsum_of_dominated_convergence hs (fun w => ?_) (Eventually.of_forall fun K w => ?_)
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_gt_atTop ⌈cellNorm M w⌉₊] with K hK
      rw [ite_eq_right (not_le.mpr ((Nat.le_ceil _).trans_lt (by exact_mod_cast hK)))]
    · rw [Real.norm_of_nonneg (by split_ifs; exacts [hh0 w, le_refl _])]
      split_ifs; exacts [le_refl _, hh0 w]
  rw [tsum_zero] at h1
  have h2 := h1.const_mul (2 * (M : ℝ) ^ 2)
  rw [mul_zero] at h2
  obtain ⟨K₁, hK₁⟩ := eventually_atTop.mp (h2.eventually_le_const hε)
  refine ⟨K₁, fun K hK => le_trans ?_ (hK₁ K hK)⟩
  unfold farSum
  have hs' : Summable fun w : Site => if (K : ℝ) ≤ cellNorm M w then h w else 0 :=
    Summable.of_nonneg_of_le (fun w => by split_ifs; exacts [hh0 w, le_refl _]) (fun w => by split_ifs; exacts [le_refl _, hh0 w]) hs
  have h3 : ∑' w : Site, (K : ℝ) * ((l1 w : ℝ) * far n M K w) ≤ ∑' w : Site, 2 * M * (if (K : ℝ) ≤ cellNorm M w then h w else 0) := by
    refine ((summable_far (by linarith) hn12 hM K).2.mul_left _).tsum_le_tsum (fun w => ?_) (hs'.mul_left _)
    unfold far
    split_ifs with h4
    · have h5 := l1_le hM0 w
      have h6 := cellNorm_nonneg M w
      have h7 := attr_nonneg (M := M) n 0 w
      have h8 : (K : ℝ) * l1 w ≤ (1 + cellNorm M w) * (2 * M * (1 + cellNorm M w)) :=
        mul_le_mul (by linarith) (h5.trans (mul_le_mul_of_nonneg_left (by linarith) (by positivity))) (Nat.cast_nonneg _) (by linarith)
      have h9 := mul_le_mul_of_nonneg_right h8 h7
      rw [hh]
      dsimp only
      rw [Real.rpow_two]
      linarith
    · simp
  rw [tsum_mul_left, tsum_mul_left] at h3
  have h4 := mul_le_mul_of_nonneg_left h3 (Nat.cast_nonneg (α := ℝ) M)
  linarith

end Cl

end LJ.Low