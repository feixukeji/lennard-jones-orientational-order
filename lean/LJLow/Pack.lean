import LJLow.Cint
import LJLow.Struct
import Mathlib.Algebra.Order.Chebyshev

/-!
# Counting in squares

Separated points in a square and in the strip along its boundary, lattice points in a square, finite
nets, the lower bound for the pair terms by the number of points, and the elementary sums which are used
for the partition function of a square.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace LJ.Low

open LJ LJ.Gen
open LJ.Local (lat rot6 rot6_apply0 rot6_apply1)

/-! ### Packing -/

lemma dist_lt_of_Sq {x y z : Plane} {s : ℝ} (hs : 0 < s) (hx : z ∈ Sq x s) (hy : z ∈ Sq y s) :
    ‖x - y‖ ≤ 3 / 2 * s := by
  have h : ∀ i, |x i - y i| ≤ s := fun i => by
    have h1 := hx i; have h2 := hy i
    rw [abs_le]; constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
  have h0 := h 0; have h1 := h 1
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [norm_two, PiLp.sub_apply, PiLp.sub_apply, ← sq_abs, ← sq_abs (x 1 - y 1)]
  nlinarith [abs_nonneg (x 0 - y 0), abs_nonneg (x 1 - y 1)]

/-- Disjoint translates of a small square. -/
lemma card_mul_le {T : Finset Plane} {s : ℝ} (hs : 0 < s) (hsep : ∀ p ∈ T, ∀ p' ∈ T, p ≠ p' → 3 / 2 * s < ‖p - p'‖)
    {U : Set Plane} (hU : ∀ p ∈ T, Sq p s ⊆ U) : (T.card : ℝ≥0∞) * ENNReal.ofReal (s ^ 2) ≤ volume U := by
  have h1 : volume (⋃ p ∈ T, Sq p s) = ∑ p ∈ T, volume (Sq p s) := by
    refine measure_biUnion_finset (fun p hp p' hp' hne => ?_) fun p _ => measurableSet_Sq p s
    refine Set.disjoint_left.mpr fun z h1 h2 => ?_
    exact absurd (dist_lt_of_Sq hs h1 h2) (not_le.mpr (hsep p hp p' hp' hne))
  have h2 : ∑ p ∈ T, volume (Sq p s) = (T.card : ℝ≥0∞) * ENNReal.ofReal (s ^ 2) := by
    rw [Finset.sum_congr rfl fun p _ => volume_Sq p hs.le, Finset.sum_const, nsmul_eq_mul]
  rw [← h2, ← h1]
  exact measure_mono (Set.iUnion₂_subset hU)

/-- Separated points in the strip along the boundary. -/
lemma card_strip_le {ℓ M r : ℝ} (hℓ : 0 < ℓ) (hr : 0 ≤ r) (hM : 2 * (r + ℓ / 2) ≤ M) {q : Plane} {T : Finset Plane}
    (hT : ∀ p ∈ T, p ∈ Sq q M ∧ p ∉ Sqi q M r) (hsep : ∀ p ∈ T, ∀ p' ∈ T, p ≠ p' → 9 / 10 * ℓ < ‖p - p'‖) :
    (T.card : ℝ) * (ℓ ^ 2 / 4) ≤ 2 * M * (2 * r + 3 / 2 * ℓ) := by
  set s := ℓ / 2 with hs
  have hs0 : 0 < s := by positivity
  set c : Plane := !₂[r + s, r + s] with hc
  have hci : ∀ i, c i = r + s := fun i => by fin_cases i <;> simp [hc]
  set U : Set Plane := Sq q (M + s) \ Sq (q + c) (M - 2 * (r + s)) with hU
  have hsub : Sq (q + c) (M - 2 * (r + s)) ⊆ Sq q (M + s) := fun x hx i => by
    have := hx i
    rw [PiLp.add_apply, hci] at this
    constructor <;> linarith [this.1, this.2]
  have hvol : volume U = ENNReal.ofReal ((M + s) ^ 2 - (M - 2 * (r + s)) ^ 2) := by
    rw [hU, measure_sdiff hsub (measurableSet_Sq _ _).nullMeasurableSet (by
      rw [volume_Sq _ (by linarith)]; exact ENNReal.ofReal_ne_top), volume_Sq _ (by linarith),
      volume_Sq _ (by linarith), ENNReal.ofReal_sub _ (sq_nonneg _)]
  have h := card_mul_le (T := T) (s := s) (U := U) hs0 (fun p hp p' hp' hne => lt_of_le_of_lt (by
    rw [hs]; linarith) (hsep p hp p' hp' hne)) fun p hp x hx => by
      obtain ⟨h1, h2⟩ := hT p hp
      refine ⟨fun i => ?_, fun h3 => h2 fun i => ?_⟩
      · have := h1 i; have := hx i; constructor <;> linarith [(h1 i).1, (h1 i).2, (hx i).1, (hx i).2]
      · have h4 := h3 i; have h5 := hx i
        rw [PiLp.add_apply, hci] at h4
        constructor <;> linarith [h4.1, h4.2, h5.1, h5.2]
  rw [hvol, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)] at h
  have h0 : 0 ≤ (M + s) ^ 2 - (M - 2 * (r + s)) ^ 2 := by nlinarith
  have h1 := (ENNReal.ofReal_le_ofReal_iff h0).mp h
  have e : s ^ 2 = ℓ ^ 2 / 4 := by rw [hs]; ring
  rw [e] at h1
  refine h1.trans ?_
  have e2 : (M + s) ^ 2 - (M - 2 * (r + s)) ^ 2 = (2 * r + 3 * s) * (2 * M - 2 * r - s) := by ring
  rw [e2, show 2 * r + 3 / 2 * ℓ = 2 * r + 3 * s by rw [hs]; ring]
  nlinarith

/-- The parallelogram map of a frame. -/
noncomputable def parM (g : Plane) : Matrix (Fin 2) (Fin 2) ℝ := !![g 0, rot6 g 0; g 1, rot6 g 1]

lemma det_parM (g : Plane) : (parM g).det = Real.sqrt 3 / 2 * ‖g‖ ^ 2 := by
  unfold parM
  rw [Matrix.det_fin_two_of, rot6_apply0, rot6_apply1, norm_two]; ring

/-- Lattice points in a square: `#A · (√3/2)ℓ² ≤ M²`. -/
lemma card_sites_le {ℓ M r : ℝ} (hℓ : 0 < ℓ) (hr : 2 * ℓ ≤ r) (hM : 0 ≤ M) {q p g : Plane} (hg : ‖g‖ = ℓ)
    {A : Finset (ℤ × ℤ)} (hA : ∀ v ∈ A, p + lat g v ∈ Sqi q M r) :
    (A.card : ℝ) * (Real.sqrt 3 / 2 * ℓ ^ 2) ≤ M ^ 2 := by
  set E : (Fin 2 → ℝ) → Plane := fun t => t 0 • g + t 1 • rot6 g with hE
  have hdet : 0 < (parM g).det := by rw [det_parM, hg]; positivity
  have hmul : ∀ t : Fin 2 → ℝ, E t = WithLp.toLp 2 (Matrix.toLin' (parM g) t) := fun t => by
    ext i
    fin_cases i <;> simp [hE, parM, Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;> ring
  set c0 : Set (Fin 2 → ℝ) := univ.pi fun _ => Ico (0 : ℝ) 1 with hc0
  have hc0m : MeasurableSet c0 := MeasurableSet.univ_pi fun _ => measurableSet_Ico
  -- volume of the fundamental cell
  have hinj : Function.Injective (Matrix.toLin' (parM g)) := by
    have : IsUnit (parM g) := (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hdet.ne')
    exact Matrix.mulVec_injective_iff_isUnit.mpr this
  have hvolE : volume (E '' c0) = ENNReal.ofReal (Real.sqrt 3 / 2 * ℓ ^ 2) := by
    have h1 : E '' c0 = (WithLp.toLp 2 : (Fin 2 → ℝ) → Plane) '' (Matrix.toLin' (parM g) '' c0) := by
      rw [Set.image_image]; exact Set.image_congr fun t _ => hmul t
    have h2 := (PiLp.volume_preserving_ofLp (Fin 2)).measure_preimage_equiv
      (f := (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm) (Matrix.toLin' (parM g) '' c0)
    have h3 : (WithLp.toLp 2 : (Fin 2 → ℝ) → Plane) '' (Matrix.toLin' (parM g) '' c0) =
        (WithLp.ofLp : Plane → (Fin 2 → ℝ)) ⁻¹' (Matrix.toLin' (parM g) '' c0) := by
      ext x
      constructor
      · rintro ⟨y, hy, rfl⟩; exact hy
      · intro hx; exact ⟨WithLp.ofLp x, hx, rfl⟩
    rw [h1, h3]
    refine h2.trans ?_
    rw [Measure.addHaar_image_linearMap, LinearMap.det_toLin', det_parM, hg, abs_of_pos (by positivity), hc0,
      Real.volume_pi_Ico]
    simp
  have hEm : MeasurableSet (E '' c0) := by
    have hcont : Continuous E := by rw [hE]; fun_prop
    have hEi : Function.Injective E := fun s t h => by
      rw [hmul, hmul] at h
      exact hinj (WithLp.toLp_injective 2 h)
    exact hc0m.image_of_continuousOn_injOn hcont.continuousOn hEi.injOn
  set P : ℤ × ℤ → Set Plane := fun v => (fun z => p + lat g v + z) '' (E '' c0) with hP
  have hPv : ∀ v, volume (P v) = ENNReal.ofReal (Real.sqrt 3 / 2 * ℓ ^ 2) := fun v => by
    rw [hP]; dsimp only
    rw [Set.image_add_left, measure_preimage_add, hvolE]
  have hPm : ∀ v, MeasurableSet (P v) := fun v => by
    rw [hP]; dsimp only
    rw [Set.image_add_left]; exact measurable_const_add _ hEm
  have hdis : (A : Set (ℤ × ℤ)).PairwiseDisjoint P := fun v _ w _ hne => by
    refine Set.disjoint_left.mpr ?_
    rintro _ ⟨_, ⟨s, hs, rfl⟩, rfl⟩ ⟨_, ⟨t, ht, rfl⟩, h⟩
    dsimp only at h
    have h1 : E ![(v.1 : ℝ) + s 0, v.2 + s 1] = E ![(w.1 : ℝ) + t 0, w.2 + t 1] := by
      rw [add_assoc, add_assoc] at h
      have h2 := add_left_cancel h
      rw [hE] at h2 ⊢
      unfold LJ.Local.lat at h2
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, add_smul]
      rw [add_add_add_comm, add_add_add_comm (((w.1 : ℝ)) • g), h2]
    rw [hmul, hmul] at h1
    have h3 := hinj (WithLp.toLp_injective 2 h1)
    have h4 := congrFun h3 0
    have h5 := congrFun h3 1
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at h4 h5
    have s0 := hs 0 (mem_univ _); have s1 := hs 1 (mem_univ _)
    have t0 := ht 0 (mem_univ _); have t1 := ht 1 (mem_univ _)
    have key : ∀ (a c : ℤ) (x y : ℝ), x ∈ Ico (0 : ℝ) 1 → y ∈ Ico (0 : ℝ) 1 → (a : ℝ) + x = c + y → a = c := by
      intro a c x y hx hy hxy
      have h6 : |((a - c : ℤ) : ℝ)| < 1 := by
        push_cast; rw [abs_lt]; constructor <;> linarith [hx.1, hx.2, hy.1, hy.2]
      have h7 : |a - c| < 1 := by exact_mod_cast h6
      have := Int.abs_lt_one_iff.mp h7
      omega
    exact hne (Prod.ext (key _ _ _ _ s0 t0 h4) (key _ _ _ _ s1 t1 h5))
  have hsub : (⋃ v ∈ A, P v) ⊆ Sq q M := by
    refine Set.iUnion₂_subset fun v hv => ?_
    rintro _ ⟨_, ⟨s, hs, rfl⟩, rfl⟩
    have s0 := hs 0 (mem_univ _); have s1 := hs 1 (mem_univ _)
    have h1 : ‖E s‖ ≤ 2 * ℓ := by
      rw [hE]
      refine (norm_add_le _ _).trans ?_
      rw [norm_smul, norm_smul, rot6.norm_map, hg, Real.norm_of_nonneg s0.1, Real.norm_of_nonneg s1.1]
      nlinarith [s0.2, s1.2]
    have h2 := Sqi_near (y := p + lat g v + E s) (t := 2 * ℓ) (hA v hv) (by rw [add_sub_cancel_left]; exact h1)
    intro i
    have h3 := h2 i
    have h4 := hA v hv i
    have h5 := (abs_lt.mp ((Ker.abs_coord_le (E s) i).trans_lt (lt_of_le_of_lt (b := 2 * ℓ) h1 (by
      linarith : 2 * ℓ < 2 * ℓ + 1)))).2
    constructor
    · linarith [h3.1]
    · -- strict inequality
      have h6 : (E s) i < 2 * ℓ := by
        refine lt_of_le_of_lt (le_abs_self _) (lt_of_le_of_lt (Ker.abs_coord_le (E s) i) ?_)
        rw [hE]
        refine lt_of_le_of_lt (norm_add_le _ _) ?_
        rw [norm_smul, norm_smul, rot6.norm_map, hg, Real.norm_of_nonneg s0.1, Real.norm_of_nonneg s1.1]
        nlinarith [s0.2, s1.2]
      change (p + lat g v) i + (E s) i < _
      linarith [h4.2]
  have h1 := measure_mono (μ := volume) hsub
  rw [measure_biUnion_finset hdis fun v _ => hPm v, Finset.sum_congr rfl fun v _ => hPv v, Finset.sum_const,
    nsmul_eq_mul, volume_Sq _ hM, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)] at h1
  exact (ENNReal.ofReal_le_ofReal_iff (sq_nonneg _)).mp h1

/-! ### Nets -/

/-- A finite net of a bounded set, consisting of points of the set. -/
lemma exists_net {E : Set Plane} {q : Plane} {R r : ℝ} (hR : 0 < R) (hr : 0 < r) (hE : E ⊆ Sq q R) :
    ∃ N : Finset Plane, (N : Set Plane) ⊆ E ∧ (N.card : ℝ) ≤ (2 * R / r + 1) ^ 2 ∧
      ∀ x ∈ E, ∃ y ∈ N, ‖x - y‖ ≤ r := by
  classical
  set s := r / 2 with hs
  have hs0 : 0 < s := by positivity
  set key : Plane → ℤ × ℤ := fun x => (⌊(x 0 - q 0) / s⌋, ⌊(x 1 - q 1) / s⌋) with hkey
  set n : ℕ := ⌈R / s⌉₊ with hn
  set B : Finset (ℤ × ℤ) := Finset.Ico (0 : ℤ) n ×ˢ Finset.Ico (0 : ℤ) n with hB
  have hin : ∀ x ∈ E, key x ∈ B := fun x hx => by
    have h : ∀ i, ⌊(x i - q i) / s⌋ ∈ Finset.Ico (0 : ℤ) n := fun i => by
      have h1 := hE hx i
      rw [Finset.mem_Ico]
      refine ⟨Int.floor_nonneg.mpr (div_nonneg (by linarith [h1.1]) hs0.le), ?_⟩
      rw [Int.floor_lt]
      have h2 : (x i - q i) / s < R / s := div_lt_div_of_pos_right (by linarith [h1.2]) hs0
      exact h2.trans_le (by exact_mod_cast Nat.le_ceil _)
    exact Finset.mem_product.mpr ⟨h 0, h 1⟩
  set f : ℤ × ℤ → Plane := fun k => if h : ∃ x ∈ E, key x = k then h.choose else 0 with hf
  refine ⟨(B.filter fun k => ∃ x ∈ E, key x = k).image f, ?_, ?_, fun x hx => ?_⟩
  · intro y hy
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hy)
    have h := (Finset.mem_filter.mp hk).2
    rw [hf]; dsimp only; rw [dite_eq_left h]; exact h.choose_spec.1
  · have h1 : ((B.filter fun k => ∃ x ∈ E, key x = k).image f).card ≤ n ^ 2 := by
      refine Finset.card_image_le.trans ((Finset.card_filter_le _ _).trans (le_of_eq ?_))
      rw [hB, Finset.card_product, Int.card_Ico, pow_two]; simp
    have h2 : (n : ℝ) ≤ 2 * R / r + 1 := by
      have := (Nat.ceil_lt_add_one (div_nonneg hR.le hs0.le)).le
      rw [← hn] at this
      refine this.trans (le_of_eq ?_)
      rw [hs]; field_simp
    calc (((B.filter fun k => ∃ x ∈ E, key x = k).image f).card : ℝ) ≤ ((n ^ 2 : ℕ) : ℝ) := by exact_mod_cast h1
      _ = (n : ℝ) ^ 2 := by push_cast; ring
      _ ≤ _ := pow_le_pow_left₀ (Nat.cast_nonneg _) h2 2
  · have h : ∃ x' ∈ E, key x' = key x := ⟨x, hx, rfl⟩
    refine ⟨f (key x), Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨hin x hx, h⟩), ?_⟩
    have h1 : f (key x) = h.choose := by rw [hf]; dsimp only; rw [dite_eq_left h]
    have h2 := h.choose_spec.2
    rw [h1]
    set y := h.choose
    have h3 : ∀ i, |x i - y i| ≤ s := fun i => by
      have h4 : ⌊(y i - q i) / s⌋ = ⌊(x i - q i) / s⌋ := by
        fin_cases i
        · exact congrArg Prod.fst h2
        · exact congrArg Prod.snd h2
      have h5 := Int.abs_sub_lt_one_of_floor_eq_floor h4
      have e : (y i - q i) / s - (x i - q i) / s = (y i - x i) / s := by ring
      rw [e, abs_div, abs_of_pos hs0, div_lt_one hs0, abs_sub_comm] at h5
      exact h5.le
    have h4 := h3 0; have h5 := h3 1
    refine le_of_sq_le_sq ?_ hr.le
    rw [norm_two, PiLp.sub_apply, PiLp.sub_apply, ← sq_abs, ← sq_abs (x 1 - y 1)]
    have e : r = 2 * s := by rw [hs]; ring
    rw [e]
    nlinarith [abs_nonneg (x 0 - y 0), abs_nonneg (x 1 - y 1)]

/-! ### Pair terms and the number of points -/

/-- The cell of a point. -/
noncomputable def cellOf (s : ℝ) (q x : Plane) : ℤ × ℤ := (⌊(x 0 - q 0) / s⌋, ⌊(x 1 - q 1) / s⌋)

lemma dist_cellOf {s : ℝ} (hs : 0 < s) {q x y : Plane} (h : cellOf s q x = cellOf s q y) :
    ‖x - y‖ ≤ 3 / 2 * s := by
  have h3 : ∀ i, |x i - y i| ≤ s := fun i => by
    have h4 : ⌊(x i - q i) / s⌋ = ⌊(y i - q i) / s⌋ := by
      fin_cases i
      · exact congrArg Prod.fst h
      · exact congrArg Prod.snd h
    have h5 := Int.abs_sub_lt_one_of_floor_eq_floor h4
    have e : (x i - q i) / s - (y i - q i) / s = (x i - y i) / s := by ring
    rw [e, abs_div, abs_of_pos hs, div_lt_one hs] at h5
    exact h5.le
  have h4 := h3 0; have h5 := h3 1
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [norm_two, PiLp.sub_apply, PiLp.sub_apply, ← sq_abs, ← sq_abs (x 1 - y 1)]
  nlinarith [abs_nonneg (x 0 - y 0), abs_nonneg (x 1 - y 1)]

namespace SPair

variable {m n ℓ : ℝ} (S : SPair m n ℓ)

/-- Lower bound for the pair terms by the number of points. -/
lemma pairs_ge {w₀ : ℝ} (hℓ : 0 < ℓ) (hw₀ : 0 < w₀)
    (hlow : ∀ x : Plane, x ≠ 0 → ‖x‖ ≤ 9 / 10 * ℓ → w₀ ≤ S.w x) {q : Plane} {M : ℝ} (hM : 0 ≤ M) {K : ℕ}
    (hK : (2 * M / ℓ + 1) ^ 2 ≤ K) {X : Finset Plane} (hX : (X : Set Plane) ⊆ Sq q M) :
    w₀ * ((X.card : ℝ) ^ 2 / K - X.card) ≤ ∑ p ∈ X.offDiag, S.w (p.1 - p.2) := by
  classical
  set s := ℓ / 2 with hs
  have hs0 : 0 < s := by positivity
  set c := cellOf s q with hc
  have hK0 : (0 : ℝ) < K := lt_of_lt_of_le (by positivity) hK
  -- the number of cells
  have hcells : ((X.image c).card : ℝ) ≤ K := by
    refine le_trans ?_ hK
    set n : ℕ := ⌈M / s⌉₊ with hn
    have h1 : X.image c ⊆ Finset.Ico (0 : ℤ) n ×ˢ Finset.Ico (0 : ℤ) n := fun k hk => by
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hk
      have h : ∀ i, ⌊(x i - q i) / s⌋ ∈ Finset.Ico (0 : ℤ) n := fun i => by
        have h1 := hX hx i
        rw [Finset.mem_Ico]
        refine ⟨Int.floor_nonneg.mpr (div_nonneg (by linarith [h1.1]) hs0.le), ?_⟩
        rw [Int.floor_lt]
        have h2 : (x i - q i) / s < M / s := div_lt_div_of_pos_right (by linarith [h1.2]) hs0
        exact h2.trans_le (by exact_mod_cast Nat.le_ceil _)
      exact Finset.mem_product.mpr ⟨h 0, h 1⟩
    have h2 : (X.image c).card ≤ n ^ 2 := by
      refine (Finset.card_le_card h1).trans (le_of_eq ?_)
      rw [Finset.card_product, Int.card_Ico, pow_two]; simp
    have h3 : (n : ℝ) ≤ 2 * M / ℓ + 1 := by
      have := (Nat.ceil_lt_add_one (div_nonneg hM hs0.le)).le
      rw [← hn] at this
      refine this.trans (le_of_eq ?_)
      rw [hs]; field_simp
    calc ((X.image c).card : ℝ) ≤ ((n ^ 2 : ℕ) : ℝ) := by exact_mod_cast h2
      _ = (n : ℝ) ^ 2 := by push_cast; ring
      _ ≤ _ := pow_le_pow_left₀ (Nat.cast_nonneg _) h3 2
  -- pairs in the same cell
  have h1 : w₀ * ((X.offDiag.filter fun p => c p.1 = c p.2).card : ℝ) ≤
      ∑ p ∈ X.offDiag, S.w (p.1 - p.2) := by
    have h2 : ∑ p ∈ X.offDiag.filter (fun p => c p.1 = c p.2), S.w (p.1 - p.2) ≤
        ∑ p ∈ X.offDiag, S.w (p.1 - p.2) :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun p hp _ =>
        S.w_nonneg (sub_ne_zero.mpr (Finset.mem_offDiag.mp hp).2.2)
    refine le_trans ?_ h2
    rw [mul_comm, ← nsmul_eq_mul]
    refine Finset.card_nsmul_le_sum _ _ _ fun p hp => ?_
    obtain ⟨hp1, hp2⟩ := Finset.mem_filter.mp hp
    refine hlow _ (sub_ne_zero.mpr (Finset.mem_offDiag.mp hp1).2.2) ((dist_cellOf hs0 hp2).trans ?_)
    rw [hs]; linarith
  refine le_trans (mul_le_mul_of_nonneg_left ?_ hw₀.le) h1
  have h2 : ((X ×ˢ X).filter fun p => c p.1 = c p.2).card = ∑ k ∈ X.image c, (X.filter fun x => c x = k).card ^ 2 := by
    rw [Finset.card_eq_sum_card_fiberwise (f := fun p : Plane × Plane => c p.1) (t := X.image c) fun p hp =>
      Finset.mem_image_of_mem _ (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).1]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [pow_two, ← Finset.card_product]
    congr 1
    ext p
    simp only [Finset.mem_filter, Finset.mem_product]
    constructor
    · rintro ⟨⟨⟨a, b⟩, h⟩, h'⟩; exact ⟨⟨a, h'⟩, b, by rw [← h, h']⟩
    · rintro ⟨⟨a, h⟩, b, h'⟩; exact ⟨⟨⟨a, b⟩, by rw [h, h']⟩, h⟩
  have h3 : ((X ×ˢ X).filter fun p => c p.1 = c p.2).card ≤
      (X.offDiag.filter fun p => c p.1 = c p.2).card + X.card := by
    rw [← Finset.diag_union_offDiag X, Finset.filter_union]
    refine (Finset.card_union_le _ _).trans ?_
    rw [add_comm]
    refine Nat.add_le_add_left ((Finset.card_filter_le _ _).trans (le_of_eq ?_)) _
    exact Finset.diag_card X
  have h4 : ((X.card : ℝ)) ^ 2 ≤ (X.image c).card * ∑ k ∈ X.image c, ((X.filter fun x => c x = k).card : ℝ) ^ 2 := by
    have h5 : (X.card : ℝ) = ∑ k ∈ X.image c, ((X.filter fun x => c x = k).card : ℝ) := by
      exact_mod_cast Finset.card_eq_sum_card_image c X
    rw [h5]
    exact sq_sum_le_card_mul_sum_sq
  have h5 : (X.card : ℝ) ^ 2 / K ≤ ∑ k ∈ X.image c, ((X.filter fun x => c x = k).card : ℝ) ^ 2 := by
    rw [div_le_iff₀ hK0]
    refine h4.trans ?_
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_left hcells (Finset.sum_nonneg fun _ _ => by positivity)
  have h6 : ∑ k ∈ X.image c, ((X.filter fun x => c x = k).card : ℝ) ^ 2 ≤
      ((X.offDiag.filter fun p => c p.1 = c p.2).card : ℝ) + X.card := by
    have : ∑ k ∈ X.image c, (X.filter fun x => c x = k).card ^ 2 ≤
      (X.offDiag.filter fun p => c p.1 = c p.2).card + X.card := by rw [← h2]; exact h3
    exact_mod_cast this
  linarith

end SPair

/-! ### Elementary sums -/

lemma sum_pow_div_le {z : ℝ} (hz : 0 ≤ z) (k₀ : ℕ) :
    ∑ k ∈ Finset.range (k₀ + 1), z ^ k / k.factorial ≤ (1 + z) ^ k₀ := by
  rw [add_comm 1 z, add_pow]
  refine Finset.sum_le_sum fun k hk => ?_
  rw [one_pow, mul_one, div_eq_mul_inv]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have h1 : (1 : ℝ) ≤ k₀.choose k := by
    exact_mod_cast Nat.choose_pos (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))
  refine le_trans (inv_le_one_of_one_le₀ ?_) h1
  exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Nat.factorial_ne_zero k)

end LJ.Low
