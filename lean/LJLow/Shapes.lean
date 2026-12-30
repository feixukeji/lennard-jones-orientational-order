import LJLow.Join
import LJLow.StatementRect

/-!
# Part III: the potential with the exponents `12, n`, and the definitions of the statement files
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace LJ.Low

open LJ LJ.LowStatement

lemma configInt_eq (D : Set Plane) (F : Finset Plane → ℝ≥0∞) : configInt D F = cI D F := rfl

lemma pairSum_eq (n : ℝ) (hn : 0 < n) (X : Finset Plane) : pairSum n X = EF 12 n X := by
  classical
  unfold pairSum EF
  congr 1
  refine Finset.sum_congr rfl fun x hx => ?_
  simp_rw [dist_eq_norm]
  rw [← Finset.add_sum_erase X _ hx, sub_self, norm_zero]
  have h0 : Gen.V 12 n 0 = 0 := by
    unfold Gen.V
    rw [Real.zero_rpow (by norm_num), Real.zero_rpow (by linarith)]; simp
  rw [h0, zero_add]

lemma ofReal_weight (n : ℝ) (hn : 0 < n) (β μ : ℝ) (X : Finset Plane) : ENNReal.ofReal (weight n β μ X) = gW 12 n β μ X := by
  unfold weight gW; rw [pairSum_eq n hn]; congr 2; ring

namespace Jn

/-- `V` is increasing on `[1, ∞)`. -/
lemma V_mono {m n r s : ℝ} (hn : 0 < n) (hm : n < m) (hr : 1 ≤ r) (hrs : r ≤ s) : Gen.V m n r ≤ Gen.V m n s := by
  have hr0 : 0 < r := by linarith
  have hs0 : 0 < s := by linarith
  set v := r ^ (-n) with hv
  set u := s ^ (-n) with hu
  have hv0 : 0 < v := Real.rpow_pos_of_pos hr0 _
  have hu0 : 0 < u := Real.rpow_pos_of_pos hs0 _
  have hv1 : v ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hr (by linarith)
  have huv : u ≤ v := Real.rpow_le_rpow_of_nonpos hr0 hrs (by linarith)
  have hp : 1 ≤ m / n := by rw [le_div_iff₀ hn]; linarith
  have e : ∀ t : ℝ, 0 < t → t ^ (-m) = (t ^ (-n)) ^ (m / n) := fun t ht => by
    rw [← Real.rpow_mul ht.le]; congr 1; field_simp
  have h1 := one_add_mul_self_le_rpow_one_add (s := u / v - 1) (by have := div_pos hu0 hv0; linarith) hp
  rw [add_sub_cancel, Real.div_rpow hu0.le hv0.le] at h1
  have h2 : 0 < v ^ (m / n) := Real.rpow_pos_of_pos hv0 _
  rw [le_div_iff₀ h2] at h1
  have h3 : v ^ (m / n) ≤ v := by
    calc v ^ (m / n) ≤ v ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_ge hv0 hv1 hp
      _ = v := Real.rpow_one v
  have h4 : v ^ (m / n) * (1 - u / v) ≤ v * (1 - u / v) := mul_le_mul_of_nonneg_right h3 (by rw [sub_nonneg, div_le_one hv0]; exact huv)
  have h5 : v * (1 - u / v) = v - u := by field_simp
  have h6 : v ^ (m / n) - u ^ (m / n) ≤ m / n * (v - u) := by
    have h7 := mul_le_mul_of_nonneg_left h4 (show 0 ≤ m / n by positivity)
    rw [h5] at h7
    linarith
  have h7 : n * (v ^ (m / n) - u ^ (m / n)) ≤ m * (v - u) := by
    have := mul_le_mul_of_nonneg_left h6 hn.le
    have h8 : n * (m / n * (v - u)) = m * (v - u) := by field_simp
    linarith
  unfold Gen.V
  refine div_le_div_of_nonneg_right ?_ (by linarith)
  rw [e r hr0, e s hs0, ← hv, ← hu]
  linarith

lemma V_le_neg {m n r : ℝ} (hn : 0 < n) (hm : n < m) (hr : 1 ≤ r) : Gen.V m n r ≤ -r ^ (-n) := by
  have h1 : r ^ (-m) ≤ r ^ (-n) := Real.rpow_le_rpow_of_exponent_le hr (by linarith)
  unfold Gen.V
  rw [div_le_iff₀ (by linarith)]
  nlinarith

section

variable {m n : ℝ} (hn : 2 < n) (hm : n < m) {l : Fin 2 → ℝ}

include hn hm

/-- Facing pairs of points give a gain. -/
lemma side_gain {T : Type*} (s : Finset T) (A : T → Set Plane) (hA : ∀ a ∈ s, ∀ b ∈ s, a ≠ b → Disjoint (A a) (A b))
    {X Y : Finset Plane} (hs : ∀ x ∈ X, ∀ y ∈ Y, 1 ≤ ‖x - y‖) {e : Plane → Plane} {γ : ℝ}
    (hX : ∀ a ∈ s, ∃ x ∈ X, x ∈ A a) (hY : ∀ a ∈ s, ∃ y ∈ Y, e y ∈ A a)
    (hV : ∀ a ∈ s, ∀ x ∈ X, x ∈ A a → ∀ y ∈ Y, e y ∈ A a → Gen.V m n ‖x - y‖ ≤ -γ) : cW m n X Y ≤ -(s.card * γ) := by
  classical
  choose! x hx hxA using hX
  choose! y hy hyA using hY
  have h1 : cW m n X Y = ∑ p ∈ X ×ˢ Y, Gen.V m n ‖p.1 - p.2‖ := (Finset.sum_product' X Y fun x y => Gen.V m n ‖x - y‖).symm
  have hinj : Set.InjOn (fun a => (x a, y a)) s := fun a ha b hb h => by
    by_contra hab
    have h2 : x a = x b := congrArg Prod.fst h
    exact Set.disjoint_left.mp (hA a ha b hb hab) (hxA a ha) (h2 ▸ hxA b hb)
  have h2 : s.image (fun a => (x a, y a)) ⊆ X ×ˢ Y := fun p hp => by
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hp
    exact Finset.mem_product.mpr ⟨hx a ha, hy a ha⟩
  rw [h1, ← Finset.sum_sdiff h2, Finset.sum_image hinj]
  have h3 : ∑ p ∈ (X ×ˢ Y) \ s.image (fun a => (x a, y a)), Gen.V m n ‖p.1 - p.2‖ ≤ 0 := Finset.sum_nonpos fun p hp => by
    have h4 := Finset.mem_product.mp (Finset.mem_sdiff.mp hp).1
    exact V_nonpos hn hm (hs _ h4.1 _ h4.2)
  have h4 : ∑ a ∈ s, Gen.V m n ‖x a - y a‖ ≤ ∑ _a ∈ s, -γ := Finset.sum_le_sum fun a ha =>
    hV a ha _ (hx a ha) (hxA a ha) _ (hy a ha) (hyA a ha)
  rw [Finset.sum_const, nsmul_eq_mul] at h4
  linarith

end

/-- The distance in terms of the coordinates. -/
lemma norm_le_coord {z : Plane} {a b c : ℝ} (hc : 0 ≤ c) (h0 : |z 0| ≤ a) (h1 : |z 1| ≤ b) (h : a ^ 2 + b ^ 2 ≤ c ^ 2) : ‖z‖ ≤ c := by
  refine le_of_sq_le_sq ?_ hc
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
  have e0 : z 0 ^ 2 ≤ a ^ 2 := sq_le_sq' (abs_le.mp h0).1 (abs_le.mp h0).2
  have e1 : z 1 ^ 2 ≤ b ^ 2 := sq_le_sq' (abs_le.mp h1).1 (abs_le.mp h1).2
  linarith

end Jn

/-! ### Unit squares -/

/-- The index of the unit square which contains `z`. -/
noncomputable def sqIx (z : Plane) : Site := (⌊z 0⌋, ⌊z 1⌋)

lemma mem_unitSq {z : Plane} {q : ℤ × ℤ} : z ∈ unitSq q ↔ sqIx z = q := by
  unfold unitSq sqIx
  rw [Prod.ext_iff, Int.floor_eq_iff, Int.floor_eq_iff]
  rfl

lemma mem_region {G : Set (ℤ × ℤ)} {z : Plane} : z ∈ region G ↔ sqIx z ∈ G := by
  unfold region
  simp only [mem_iUnion, mem_unitSq, exists_prop]
  exact ⟨fun ⟨q, hq, h⟩ => h ▸ hq, fun h => ⟨_, h, rfl⟩⟩

lemma measurable_sqIx : Measurable sqIx :=
  (Int.measurable_floor.comp (by fun_prop : Measurable fun z : Plane => z 0)).prodMk
    (Int.measurable_floor.comp (by fun_prop : Measurable fun z : Plane => z 1))

lemma measurableSet_region (G : Set (ℤ × ℤ)) : MeasurableSet (region G) := by
  have : region G = sqIx ⁻¹' G := by ext z; exact mem_region
  rw [this]
  exact measurable_sqIx (Set.to_countable G).measurableSet

lemma mem_occNbhd {K : ℕ} {X : Set Plane} {q : ℤ × ℤ} :
    q ∈ occNbhd K X ↔ ∃ x ∈ X, |q.1 - (sqIx x).1| ≤ K ∧ |q.2 - (sqIx x).2| ≤ K := by
  constructor
  · rintro ⟨q', h1, h2, x, hx, hq⟩
    rw [mem_unitSq] at hq
    subst hq
    exact ⟨x, hx, h1, h2⟩
  · rintro ⟨x, hx, h1, h2⟩
    exact ⟨sqIx x, h1, h2, x, hx, mem_unitSq.mpr rfl⟩

lemma occNbhd_union (K : ℕ) (X Y : Set Plane) : occNbhd K (X ∪ Y) = occNbhd K X ∪ occNbhd K Y := by
  ext q
  simp only [mem_occNbhd, mem_union]
  constructor
  · rintro ⟨x, hx | hx, h⟩
    · exact Or.inl ⟨x, hx, h⟩
    · exact Or.inr ⟨x, hx, h⟩
  · rintro (⟨x, hx, h⟩ | ⟨x, hx, h⟩)
    · exact ⟨x, Or.inl hx, h⟩
    · exact ⟨x, Or.inr hx, h⟩

lemma occNbhd_empty (K : ℕ) : occNbhd K (∅ : Set Plane) = ∅ := by ext q; simp [mem_occNbhd]

lemma sqIx_mem_occNbhd {K : ℕ} {X : Set Plane} {x : Plane} (hx : x ∈ X) : sqIx x ∈ occNbhd K X :=
  mem_occNbhd.mpr ⟨x, hx, by simp, by simp⟩

lemma sub_region {K : ℕ} {X : Set Plane} {G : Set (ℤ × ℤ)} (h : occNbhd K X ⊆ G) : X ⊆ region G := fun x hx =>
  mem_region.mpr (h (sqIx_mem_occNbhd hx))

lemma sqIx_le (z : Plane) : ((sqIx z).1 : ℝ) ≤ z 0 ∧ z 0 < (sqIx z).1 + 1 ∧ ((sqIx z).2 : ℝ) ≤ z 1 ∧ z 1 < (sqIx z).2 + 1 :=
  ⟨Int.floor_le _, Int.lt_floor_add_one _, Int.floor_le _, Int.lt_floor_add_one _⟩

lemma volume_unitSq (q : ℤ × ℤ) : volume (unitSq q) ≤ 1 := by
  have h : unitSq q ⊆ (· + WithLp.toLp 2 ![-(q.1 : ℝ), -(q.2 : ℝ)]) ⁻¹' squareBox 1 := by
    intro z hz i
    have h1 := hz
    fin_cases i
    · exact ⟨by simp; linarith [h1.1.1], by simp; linarith [h1.1.2]⟩
    · exact ⟨by simp; linarith [h1.2.1], by simp; linarith [h1.2.2]⟩
  refine (measure_mono h).trans ?_
  rw [measure_preimage_add_right, volume_squareBox (by norm_num)]
  simp

lemma volume_region_ne_top (G : Finset (ℤ × ℤ)) : volume (region (G : Set (ℤ × ℤ))) ≠ ∞ := by
  refine ((measure_biUnion_finset_le G unitSq).trans_lt ?_).ne
  refine (Finset.sum_le_sum fun q _ => volume_unitSq q).trans_lt ?_
  simp

/-- The integrand vanishes unless `X ⊆ D'`. -/
lemma cI_supp {D D' : Set Plane} (hD' : MeasurableSet D') {F : Finset Plane → ℝ≥0∞} (h : ∀ X, F X ≠ 0 → (X : Set Plane) ⊆ D') :
    cI D F ≤ cI D' F := by
  unfold cI
  refine ENNReal.tsum_le_tsum fun k => mul_le_mul_right ?_ _
  unfold cT
  refine (setLIntegral_le_lintegral _ _).trans (le_of_eq ?_)
  rw [← lintegral_indicator (measurableSet_pi hD')]
  refine lintegral_congr fun x => ?_
  by_cases hx : x ∈ {x : Fin k → Plane | ∀ i, x i ∈ D'}
  · rw [Set.indicator_of_mem hx]
  · rw [Set.indicator_of_notMem hx]
    by_contra h0
    exact hx fun i => h _ h0 (mem_im.mpr ⟨i, rfl⟩)

end LJ.Low
