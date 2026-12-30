import LJLow.Isl

/-!
# Two pieces of a configuration (Lemma 16.5) and the attraction between them

`P.Int W 𝒢 = ∫ 𝒢(𝒪(X)) ω(X) dΠ_W(X)` for functions `𝒢` of the set `𝒪(X)` of the occupied cells.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace LJ.Low

open LJ LJ.LowStatement

/-- The parameters of Section 16. -/
structure Prm where
  n : ℝ
  β : ℝ
  μ : ℝ
  γ : ℝ
  M : ℕ
  K : ℕ

namespace Prm

variable (P : Prm)

/-- `ω(X)`. -/
noncomputable def g (X : Finset Plane) : ℝ≥0∞ := gW 12 P.n P.β P.μ X

/-- `∑_{c' ⊄ G} v_{cc'}`. -/
noncomputable def out (G : Finset Site) (c : Site) : ℝ := ∑' c' : Site, if cellSq P.M c' ∈ G then 0 else attr P.n P.M c c'

/-- `u_G` as a function of the occupied cells. -/
noncomputable def uu (G : Finset Site) (O : Finset Site) : ℝ := ∑ c ∈ O, P.out G c

/-- The constant `A₁`. -/
noncomputable def A1 : ℝ := Cl.farSum P.n P.M 0

/-- `∫ 𝒢(𝒪(X)) ω(X) dΠ_W(X)`. -/
noncomputable def Int (W : Finset Site) (𝒢 : Finset Site → ℝ≥0∞) : ℝ≥0∞ :=
  cI (region (W : Set Site)) fun X => 𝒢 (X.image (cellIx P.M)) * P.g X

/-- The standing assumptions: `n ∈ (3, 12)`, good cells, and `β` large. -/
structure Ok : Prop where
  hn : 3 < P.n
  hn12 : P.n < 12
  hM : GoodCells P.n P.M
  hK : 1 ≤ P.K
  hβ : 3 / 2 ≤ P.β
  hβA : attrSum P.n P.M ≤ P.β
  hμ : P.μ ≤ 0
  hA1 : Real.exp (-P.β) * P.A1 ≤ 1

variable {P} (h : P.Ok)
include h

lemma Ok.M0 : 0 < P.M := by have := h.hM.1; omega
lemma Ok.β0 : 0 < P.β := by linarith [h.hβ]
lemma Ok.n0 : 0 < P.n := by linarith [h.hn]

lemma region_eq (W : Finset Site) : region (W : Set Site) = Mu.regC P.M (Cl.cells P.M W : Set Site) := by
  ext z
  rw [mem_region]
  change _ ↔ cellIx P.M z ∈ (Cl.cells P.M W : Set Site)
  rw [Finset.mem_coe, Finset.mem_coe, Cl.mem_cells h.M0, Cl.cellSq_cellIx h.M0]

lemma occ_sub {W : Finset Site} {X : Finset Plane} (hX : (X : Set Plane) ⊆ region (W : Set Site)) : X.image (cellIx P.M) ⊆ Cl.cells P.M W := fun c hc => by
  obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hc
  have := hX (Finset.mem_coe.mpr hz)
  rw [region_eq h] at this
  exact Finset.mem_coe.mp this

omit h in
lemma MF.g : MF P.g := MF.gW 12 P.n P.β P.μ

omit h in
lemma MF.int (𝒢 : Finset Site → ℝ≥0∞) : MF fun X => 𝒢 (X.image (cellIx P.M)) * P.g X := (MF.occ P.M 𝒢).mul MF.g

lemma Int_mono {W : Finset Site} {𝒢 𝒢' : Finset Site → ℝ≥0∞} (hle : ∀ O ⊆ Cl.cells P.M W, 𝒢 O ≤ 𝒢' O) : P.Int W 𝒢 ≤ P.Int W 𝒢' :=
  cI_mono (measurableSet_region _) fun X hX => mul_le_mul_left (hle _ (occ_sub h hX)) _

lemma g_ne_top (W : Finset Site) : cI (region (W : Set Site)) P.g ≠ ∞ :=
  cI_gW_ne_top (by linarith [h.hn]) h.hn12 h.β0 P.μ (measurableSet_region _) (volume_region_ne_top _)

lemma Int_ne_top {W : Finset Site} {𝒢 : Finset Site → ℝ≥0∞} (hle : ∀ O ⊆ Cl.cells P.M W, 𝒢 O ≠ ∞) : P.Int W 𝒢 ≠ ∞ := by
  classical
  have h1 : P.Int W 𝒢 ≤ P.Int W fun _ => ∑ O ∈ (Cl.cells P.M W).powerset, 𝒢 O := Int_mono h fun O hO =>
    Finset.single_le_sum (f := 𝒢) (fun _ _ => zero_le) (Finset.mem_powerset.mpr hO)
  refine ne_top_of_le_ne_top ?_ h1
  unfold Int
  rw [cI_mul_left MF.g]
  exact ENNReal.mul_ne_top (ENNReal.sum_ne_top.mpr fun O hO => hle O (Finset.mem_powerset.mp hO)) (g_ne_top h W)

/-! ### The sums `∑ v_{cc'}` -/

lemma summable_attr0 : Summable fun w : Site => attr P.n P.M 0 w := by
  have := Cl.summable_attr (M := P.M) (q := 0) (by linarith [h.hn]) h.hn12 le_rfl (by linarith [h.hn]) (by have := h.hM.1; omega)
  simpa only [Real.rpow_zero, one_mul] using this

lemma summable_attr1 (c : Site) : Summable fun c' : Site => attr P.n P.M c c' := by
  have := (summable_attr0 h).comp_injective (sub_left_injective (b := c))
  refine this.congr fun c' => ?_
  exact (Cl.attr_eq P.n c c').symm

lemma summable_out (G : Finset Site) (c : Site) : Summable fun c' : Site => if cellSq P.M c' ∈ G then 0 else attr P.n P.M c c' :=
  Summable.of_nonneg_of_le (fun c' => by split_ifs; exacts [le_refl _, Cl.attr_nonneg _ _ _])
    (fun c' => by split_ifs; exacts [Cl.attr_nonneg _ _ _, le_refl _]) (summable_attr1 h c)

omit h in
lemma out_nonneg (G : Finset Site) (c : Site) : 0 ≤ P.out G c := tsum_nonneg fun c' => by split_ifs; exacts [le_refl _, Cl.attr_nonneg _ _ _]

omit h in
lemma uu_nonneg (G O : Finset Site) : 0 ≤ P.uu G O := Finset.sum_nonneg fun c _ => out_nonneg G c

lemma out_anti {G G' : Finset Site} (hG : G ⊆ G') (c : Site) : P.out G' c ≤ P.out G c :=
  (summable_out h G' c).tsum_le_tsum (fun c' => by
    by_cases h1 : cellSq P.M c' ∈ G
    · rw [ite_eq_left h1, ite_eq_left (hG h1)]
    · rw [ite_eq_right h1]; split_ifs; exacts [Cl.attr_nonneg _ _ _, le_refl _]) (summable_out h G c)

lemma uu_anti {G G' : Finset Site} (hG : G ⊆ G') (O : Finset Site) : P.uu G' O ≤ P.uu G O := Finset.sum_le_sum fun c _ => out_anti h hG c

omit h in
lemma uu_mono (G : Finset Site) {O O' : Finset Site} (hO : O ⊆ O') : P.uu G O ≤ P.uu G O' :=
  Finset.sum_le_sum_of_subset_of_nonneg hO fun c _ _ => out_nonneg G c

omit h in
lemma uu_union_le (G O O' : Finset Site) : P.uu G (O ∪ O') ≤ P.uu G O + P.uu G O' := by
  classical
  have := Finset.sum_union_inter (s₁ := O) (s₂ := O') (f := P.out G)
  have h1 : 0 ≤ ∑ c ∈ O ∩ O', P.out G c := Finset.sum_nonneg fun c _ => out_nonneg G c
  unfold uu; linarith

/-- The attraction from outside `Λ` is the one from outside `W` and the one from `W ∖ Λ`. -/
lemma out_split {Λ W : Finset Site} (hΛ : Λ ⊆ W) (c : Site) : P.out W c + ∑ c' ∈ Cl.cells P.M (W \ Λ), attr P.n P.M c c' = P.out Λ c := by
  classical
  have h1 : ∑ c' ∈ Cl.cells P.M (W \ Λ), attr P.n P.M c c' = ∑' c' : Site, if c' ∈ Cl.cells P.M (W \ Λ) then attr P.n P.M c c' else 0 := by
    rw [tsum_eq_sum (s := Cl.cells P.M (W \ Λ)) fun c' hc' => by rw [ite_eq_right hc']]
    exact Finset.sum_congr rfl fun c' hc' => by rw [ite_eq_left hc']
  have h2 : Summable fun c' : Site => if c' ∈ Cl.cells P.M (W \ Λ) then attr P.n P.M c c' else 0 :=
    Summable.of_nonneg_of_le (fun c' => by split_ifs; exacts [Cl.attr_nonneg _ _ _, le_refl _])
      (fun c' => by split_ifs; exacts [le_refl _, Cl.attr_nonneg _ _ _]) (summable_attr1 h c)
  unfold out
  rw [h1, ← (summable_out h W c).tsum_add h2]
  refine tsum_congr fun c' => ?_
  simp only [Cl.mem_cells h.M0, Finset.mem_sdiff]
  by_cases a : cellSq P.M c' ∈ W
  · by_cases b : cellSq P.M c' ∈ Λ <;> simp [a, b]
  · have b : cellSq P.M c' ∉ Λ := fun h' => a (hΛ h')
    simp [a, b]

/-- (A1). -/
lemma sum_out_le (G : Finset Site) : ∑ c ∈ Cl.cells P.M G, P.out G c ≤ P.A1 * bd (G : Set Site) := by
  classical
  have hM2 : 2 ≤ P.M := by have := h.hM.1; omega
  have e : Cl.far P.n P.M 0 = attr P.n P.M 0 := by
    funext w; unfold Cl.far; rw [ite_eq_left (by rw [Nat.cast_zero]; exact Cl.cellNorm_nonneg _ _)]
  obtain ⟨s1, s2⟩ := Cl.summable_far h.hn h.hn12 hM2 0
  have h1 := Cl.boundary_sum h.M0 G (Cl.far_nonneg P.n P.M 0) s2 s1
  refine le_trans (le_of_eq ?_) h1
  refine Finset.sum_congr rfl fun c _ => tsum_congr fun c' => ?_
  rw [e, ← Cl.attr_eq]
  refine if_congr ?_ rfl rfl
  exact (Cl.mem_cells h.M0).symm

/-- The attraction between `Λ` and `W ∖ Λ`. -/
lemma sum_cross_le {Λ W : Finset Site} (hΛ : Λ ⊆ W) :
    ∑ c ∈ Cl.cells P.M Λ, ∑ c' ∈ Cl.cells P.M (W \ Λ), attr P.n P.M c c' ≤ P.A1 * bd (Λ : Set Site) := by
  refine le_trans (Finset.sum_le_sum fun c _ => ?_) (sum_out_le h Λ)
  rw [← out_split h hΛ c]
  linarith [out_nonneg (P := P) W c]

/-! ### The energy of two pieces -/

omit h in
lemma g_union {Y Z : Finset Plane} (hd : Disjoint Y Z) : P.g (Y ∪ Z) = P.g Y * P.g Z * ENNReal.ofReal (Real.exp (-(P.β * Jn.cW 12 P.n Y Z))) := by
  unfold g gW
  rw [← ENNReal.ofReal_mul (Real.exp_nonneg _), ← ENNReal.ofReal_mul (by positivity), ← Real.exp_add, ← Real.exp_add, Jn.EF_union_eq _ _ hd,
    Finset.card_union_of_disjoint hd]
  congr 2; push_cast; ring

lemma cW_lower {Y Z : Finset Plane} {S₁ S₂ : Finset Site} (hY : Y.image (cellIx P.M) ⊆ S₁) (hZ : Z.image (cellIx P.M) ⊆ S₂) :
    -Jn.cW 12 P.n Y Z ≤ ∑ c ∈ S₁, ∑ c' ∈ S₂, (Mu.nc P.M Y c : ℝ) * Mu.nc P.M Z c' * attr P.n P.M c c' := by
  classical
  have h1 : ∑ c ∈ S₁, ∑ c' ∈ S₂, (Mu.nc P.M Y c : ℝ) * Mu.nc P.M Z c' * attr P.n P.M c c' =
      ∑ y ∈ Y, ∑ z ∈ Z, attr P.n P.M (cellIx P.M y) (cellIx P.M z) := by
    have key : ∀ (X : Finset Plane) (S : Finset Site), X.image (cellIx P.M) ⊆ S → ∀ f : Site → ℝ, ∑ c ∈ S, (Mu.nc P.M X c : ℝ) * f c = ∑ x ∈ X, f (cellIx P.M x) :=
      fun X S hS f => by
        rw [← Finset.sum_fiberwise_of_maps_to (t := S) (g := cellIx P.M) fun x hx => hS (Finset.mem_image_of_mem _ hx)]
        refine Finset.sum_congr rfl fun c _ => ?_
        rw [Finset.sum_congr rfl fun x hx => show f (cellIx P.M x) = f c by rw [(Finset.mem_filter.mp hx).2], Finset.sum_const, nsmul_eq_mul]; rfl
    simp_rw [mul_assoc, ← Finset.mul_sum]
    rw [key Y S₁ hY fun c => ∑ c' ∈ S₂, (Mu.nc P.M Z c' : ℝ) * attr P.n P.M c c']
    exact Finset.sum_congr rfl fun y _ => key Z S₂ hZ fun c' => attr P.n P.M (cellIx P.M y) c'
  rw [h1]
  unfold Jn.cW
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_le_sum fun y _ => ?_
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_le_sum fun z _ => ?_
  have := Cl.neg_attr_le h.n0 h.hn12 ((Cl.mem_cell h.M0).mpr (rfl : cellIx P.M y = _)) ((Cl.mem_cell h.M0).mpr (rfl : cellIx P.M z = _))
  linarith

omit h in
/-- `n_c n_{c'} ≤ 1 + ½ m_c + ½ m_{c'}` for occupied cells. -/
lemma nc_mul_le (Y Z : Finset Plane) (c c' : Site) : (Mu.nc P.M Y c : ℝ) * Mu.nc P.M Z c' ≤
    (if c ∈ Y.image (cellIx P.M) ∧ c' ∈ Z.image (cellIx P.M) then 1 else 0) + 1 / 2 * Mu.mc P.M Y c + 1 / 2 * Mu.mc P.M Z c' := by
  classical
  have hz : ∀ (X : Finset Plane) (c : Site), c ∉ X.image (cellIx P.M) → Mu.nc P.M X c = 0 := fun X c hc => by
    unfold Mu.nc; rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]; exact fun x hx hxc => hc (Finset.mem_image.mpr ⟨x, hx, hxc⟩)
  have hp : ∀ (X : Finset Plane) (c : Site), c ∈ X.image (cellIx P.M) → 1 ≤ Mu.nc P.M X c := fun X c hc => by
    obtain ⟨x, hx, hxc⟩ := Finset.mem_image.mp hc
    exact Finset.card_pos.mpr ⟨x, Finset.mem_filter.mpr ⟨hx, hxc⟩⟩
  have m1 := Mu.mc_nonneg (M := P.M) Y c
  have m2 := Mu.mc_nonneg (M := P.M) Z c'
  by_cases h1 : c ∈ Y.image (cellIx P.M)
  · by_cases h2 : c' ∈ Z.image (cellIx P.M)
    · rw [ite_eq_left ⟨h1, h2⟩, Mu.mc_eq (hp Y c h1), Mu.mc_eq (hp Z c' h2)]
      nlinarith [sq_nonneg ((Mu.nc P.M Y c : ℝ) - Mu.nc P.M Z c')]
    · rw [hz Z c' h2, Nat.cast_zero, mul_zero]; split_ifs <;> linarith
  · rw [hz Y c h1, Nat.cast_zero, zero_mul]; split_ifs <;> linarith

/-- The weight of two pieces; the attraction is assigned to `Z`. -/
lemma g_union_le {Y Z : Finset Plane} (hd : Disjoint Y Z) {S₁ S₂ : Finset Site} (hY : Y.image (cellIx P.M) ⊆ S₁) (hZ : Z.image (cellIx P.M) ⊆ S₂) :
    P.g (Y ∪ Z) ≤ P.g Y * ENNReal.ofReal (Real.exp (P.β * ∑ c ∈ S₁, (1 / 2 * ∑ c' ∈ S₂, attr P.n P.M c c') * Mu.mc P.M Y c)) *
      (ENNReal.ofReal (Real.exp (P.β * ∑ c' ∈ Z.image (cellIx P.M), ∑ c ∈ S₁, attr P.n P.M c' c)) * P.g Z *
        ENNReal.ofReal (Real.exp (P.β * ∑ c' ∈ S₂, (1 / 2 * ∑ c ∈ S₁, attr P.n P.M c' c) * Mu.mc P.M Z c'))) := by
  classical
  rw [g_union hd]
  have e : ∀ a b x y z : ℝ≥0∞, a * x * (y * b * z) = a * b * (x * y * z) := fun a b x y z => by ring
  rw [e]
  refine mul_le_mul_right ?_ _
  rw [← ENNReal.ofReal_mul (Real.exp_nonneg _), ← ENNReal.ofReal_mul (by positivity), ← Real.exp_add, ← Real.exp_add]
  refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_)
  have h1 : -Jn.cW 12 P.n Y Z ≤ ∑ c ∈ S₁, (1 / 2 * ∑ c' ∈ S₂, attr P.n P.M c c') * Mu.mc P.M Y c +
      ∑ c' ∈ Z.image (cellIx P.M), ∑ c ∈ S₁, attr P.n P.M c' c + ∑ c' ∈ S₂, (1 / 2 * ∑ c ∈ S₁, attr P.n P.M c' c) * Mu.mc P.M Z c' := by
    refine (cW_lower h hY hZ).trans ?_
    have h2 : ∑ c ∈ S₁, ∑ c' ∈ S₂, (Mu.nc P.M Y c : ℝ) * Mu.nc P.M Z c' * attr P.n P.M c c' ≤
        ∑ c ∈ S₁, ∑ c' ∈ S₂, (1 / 2 * attr P.n P.M c c' * Mu.mc P.M Y c + (if c' ∈ Z.image (cellIx P.M) then attr P.n P.M c' c else 0) +
          1 / 2 * attr P.n P.M c' c * Mu.mc P.M Z c') := by
      refine Finset.sum_le_sum fun c _ => Finset.sum_le_sum fun c' _ => ?_
      have h3 := mul_le_mul_of_nonneg_right (nc_mul_le (P := P) Y Z c c') (Cl.attr_nonneg (M := P.M) P.n c c')
      rw [Cl.attr_comm P.n c' c]
      refine h3.trans ?_
      have h4 : (if c ∈ Y.image (cellIx P.M) ∧ c' ∈ Z.image (cellIx P.M) then (1 : ℝ) else 0) * attr P.n P.M c c' ≤
          if c' ∈ Z.image (cellIx P.M) then attr P.n P.M c c' else 0 := by
        by_cases a : c' ∈ Z.image (cellIx P.M)
        · rw [ite_eq_left a]; split_ifs
          · rw [one_mul]
          · rw [zero_mul]; exact Cl.attr_nonneg _ _ _
        · rw [ite_eq_right a, ite_eq_right fun h => a h.2, zero_mul]
      linarith
    refine h2.trans (le_of_eq ?_)
    simp only [Finset.sum_add_distrib]
    congr 1
    · congr 1
      · refine Finset.sum_congr rfl fun c _ => ?_
        rw [← Finset.sum_mul, ← Finset.mul_sum]
      · rw [Finset.sum_comm, ← Finset.sum_subset hZ fun c' _ hc' => by
          refine Finset.sum_eq_zero fun c _ => ?_
          rw [ite_eq_right hc']]
        exact Finset.sum_congr rfl fun c' hc' => Finset.sum_congr rfl fun c _ => by rw [ite_eq_left hc']
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun c' _ => ?_
      rw [← Finset.sum_mul, ← Finset.mul_sum]
  have h2 := mul_le_mul_of_nonneg_left h1 h.β0.le
  linarith

/-! ### The integral over two pieces -/

omit h in
lemma region_sdiff {Λ W : Finset Site} (hΛ : Λ ⊆ W) : region (W : Set Site) = region ((W \ Λ : Finset Site) : Set Site) ∪ region (Λ : Set Site) ∧
    Disjoint (region ((W \ Λ : Finset Site) : Set Site)) (region (Λ : Set Site)) := by
  constructor
  · ext z
    simp only [Set.mem_union, mem_region, Finset.mem_coe, Finset.mem_sdiff]
    by_cases hz : sqIx z ∈ Λ
    · simp [hz, hΛ hz]
    · simp [hz]
  · refine Set.disjoint_left.mpr fun z h1 h2 => ?_
    rw [mem_region, Finset.mem_coe] at h1 h2
    exact (Finset.mem_sdiff.mp h1).2 h2

/-- **Lemma 16.5**, upper bound: the attraction between the pieces is assigned to the particles in `Λ`. -/
theorem two_piece {Λ W : Finset Site} (hΛ : Λ ⊆ W) {𝒢 𝒢₁ 𝒢₂ : Finset Site → ℝ≥0∞} (h𝒢₁ : ∀ O ⊆ Cl.cells P.M (W \ Λ), 𝒢₁ O ≠ ∞)
    (h𝒢₂ : ∀ O ⊆ Cl.cells P.M Λ, 𝒢₂ O ≠ ∞)
    (hle : ∀ Y Z : Finset Plane, (Y : Set Plane) ⊆ region ((W \ Λ : Finset Site) : Set Site) → (Z : Set Plane) ⊆ region (Λ : Set Site) →
      𝒢 ((Y ∪ Z).image (cellIx P.M)) ≤ 𝒢₁ (Y.image (cellIx P.M)) * 𝒢₂ (Z.image (cellIx P.M))) :
    P.Int W 𝒢 ≤ ENNReal.ofReal (Real.exp (bd (Λ : Set Site))) * (P.Int (W \ Λ) 𝒢₁ *
      P.Int Λ fun O => 𝒢₂ O * ENNReal.ofReal (Real.exp (P.β * ∑ c ∈ O, ∑ c' ∈ Cl.cells P.M (W \ Λ), attr P.n P.M c c'))) := by
  classical
  obtain ⟨hsp, hdj⟩ := region_sdiff hΛ
  set S₁ := Cl.cells P.M (W \ Λ) with hS₁
  set S₂ := Cl.cells P.M Λ with hS₂
  set 𝒢₃ : Finset Site → ℝ≥0∞ := fun O => 𝒢₂ O * ENNReal.ofReal (Real.exp (P.β * ∑ c ∈ O, ∑ c' ∈ S₁, attr P.n P.M c c')) with h𝒢₃
  set η₁ : Site → ℝ := fun c => 1 / 2 * ∑ c' ∈ S₂, attr P.n P.M c c' with hη₁
  set η₂ : Site → ℝ := fun c => 1 / 2 * ∑ c' ∈ S₁, attr P.n P.M c c' with hη₂
  have hM2 : 2 ≤ P.M := by have := h.hM.1; omega
  have hA := Mu.one_le_attrSum P.n P.M
  have hη : ∀ (S : Finset Site) (c : Site), 0 ≤ 1 / 2 * ∑ c' ∈ S, attr P.n P.M c c' ∧ 1 / 2 * ∑ c' ∈ S, attr P.n P.M c c' ≤ 2 * attrSum P.n P.M := fun S c => by
    have h1 : 0 ≤ ∑ c' ∈ S, attr P.n P.M c c' := Finset.sum_nonneg fun c' _ => Cl.attr_nonneg _ _ _
    have h2 := Mu.sum_attr_le (M := P.M) h.hn h.hn12 hM2 c S
    exact ⟨by positivity, by linarith⟩
  have f1 : cI (region ((W \ Λ : Finset Site) : Set Site)) (Mu.wm P.n P.M P.β P.μ S₁ 𝒢₁ η₁) ≤
      ENNReal.ofReal (Real.exp (Real.exp (-P.β) * ∑ c ∈ S₁, η₁ c)) * P.Int (W \ Λ) 𝒢₁ := by
    have h1 := Int_ne_top h h𝒢₁
    unfold Int at h1 ⊢
    rw [region_eq h] at h1 ⊢
    exact (Mu.mult h.hn h.hn12 h.hM h.hβ h.hβA h.hμ h1 fun c => hη S₂ c).2.2
  have f2 : cI (region (Λ : Set Site)) (Mu.wm P.n P.M P.β P.μ S₂ 𝒢₃ η₂) ≤
      ENNReal.ofReal (Real.exp (Real.exp (-P.β) * ∑ c ∈ S₂, η₂ c)) * P.Int Λ 𝒢₃ := by
    have h1 := Int_ne_top h (𝒢 := 𝒢₃) fun O hO => ENNReal.mul_ne_top (h𝒢₂ O hO) ENNReal.ofReal_ne_top
    unfold Int at h1 ⊢
    rw [region_eq h] at h1 ⊢
    exact (Mu.mult h.hn h.hn12 h.hM h.hβ h.hβA h.hμ h1 fun c => hη S₁ c).2.2
  have hcr : ∑ c ∈ S₂, ∑ c' ∈ S₁, attr P.n P.M c c' ≤ P.A1 * bd (Λ : Set Site) := sum_cross_le h hΛ
  have e1 : ∑ c ∈ S₁, η₁ c = 1 / 2 * ∑ c ∈ S₂, ∑ c' ∈ S₁, attr P.n P.M c c' := by
    rw [hη₁, ← Finset.mul_sum, Finset.sum_comm]
    congr 1
    refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun c' _ => Cl.attr_comm _ _ _
  have e2 : ∑ c ∈ S₂, η₂ c = 1 / 2 * ∑ c ∈ S₂, ∑ c' ∈ S₁, attr P.n P.M c c' := by rw [hη₂, ← Finset.mul_sum]
  have hexp : Real.exp (Real.exp (-P.β) * ∑ c ∈ S₁, η₁ c) * Real.exp (Real.exp (-P.β) * ∑ c ∈ S₂, η₂ c) ≤ Real.exp (bd (Λ : Set Site)) := by
    rw [← Real.exp_add, e1, e2]
    refine Real.exp_le_exp.mpr ?_
    have h1 := mul_le_mul_of_nonneg_left hcr (Real.exp_nonneg (-P.β))
    have h2 := mul_le_mul_of_nonneg_right h.hA1 (Nat.cast_nonneg (α := ℝ) (bd (Λ : Set Site)))
    linarith
  -- the iterated integral
  have h3 : P.Int W 𝒢 ≤ cI (region ((W \ Λ : Finset Site) : Set Site)) (Mu.wm P.n P.M P.β P.μ S₁ 𝒢₁ η₁) *
      cI (region (Λ : Set Site)) (Mu.wm P.n P.M P.β P.μ S₂ 𝒢₃ η₂) := by
    unfold Int
    rw [hsp, cI_union_eq (measurableSet_region _) (measurableSet_region _) hdj (MF.int 𝒢), mul_comm, ← cI_mul_left (Mu.MF.wm η₁)]
    refine cI_mono (measurableSet_region _) fun Y hY => ?_
    rw [mul_comm, ← cI_mul_left (Mu.MF.wm η₂)]
    refine cI_mono (measurableSet_region _) fun Z hZ => ?_
    have hd : Disjoint Y Z := Finset.disjoint_left.mpr fun z a b => Set.disjoint_left.mp hdj (hY (Finset.mem_coe.mpr a)) (hZ (Finset.mem_coe.mpr b))
    refine (mul_le_mul' (hle Y Z hY hZ) (g_union_le h hd (occ_sub h hY) (occ_sub h hZ))).trans (le_of_eq ?_)
    unfold Mu.wm
    rw [h𝒢₃]
    change _ = 𝒢₁ _ * P.g Y * _ * (𝒢₂ _ * _ * P.g Z * _)
    ring
  refine h3.trans ((mul_le_mul' f1 f2).trans ?_)
  rw [mul_mul_mul_comm, ← ENNReal.ofReal_mul (Real.exp_nonneg _)]
  exact mul_le_mul_left (ENNReal.ofReal_le_ofReal hexp) _

/-- **Lemma 16.5**, lower bound. -/
theorem two_piece_ge {Λ W : Finset Site} (hΛ : Λ ⊆ W) {𝒢 𝒢₁ 𝒢₂ : Finset Site → ℝ≥0∞}
    (hle : ∀ Y Z : Finset Plane, (Y : Set Plane) ⊆ region ((W \ Λ : Finset Site) : Set Site) → (Z : Set Plane) ⊆ region (Λ : Set Site) →
      𝒢₁ (Y.image (cellIx P.M)) * 𝒢₂ (Z.image (cellIx P.M)) ≠ 0 →
        𝒢₁ (Y.image (cellIx P.M)) * 𝒢₂ (Z.image (cellIx P.M)) ≤ 𝒢 ((Y ∪ Z).image (cellIx P.M)) ∧ ∀ y ∈ Y, ∀ z ∈ Z, 1 ≤ ‖y - z‖) :
    P.Int (W \ Λ) 𝒢₁ * P.Int Λ 𝒢₂ ≤ P.Int W 𝒢 := by
  classical
  obtain ⟨hsp, hdj⟩ := region_sdiff hΛ
  unfold Int
  rw [hsp]
  refine cI_union_ge' (measurableSet_region _) (measurableSet_region _) subset_union_left subset_union_right hdj fun X hX => ?_
  set Y := X.filter (· ∈ region ((W \ Λ : Finset Site) : Set Site)) with hYdef
  set Z := X.filter (· ∈ region (Λ : Set Site)) with hZdef
  have hXYZ : X = Y ∪ Z := by
    ext z
    rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter]
    exact ⟨fun hz => (hX (Finset.mem_coe.mpr hz)).imp (fun a => ⟨hz, a⟩) fun a => ⟨hz, a⟩, fun hz => hz.elim And.left And.left⟩
  have hY : (Y : Set Plane) ⊆ region ((W \ Λ : Finset Site) : Set Site) := fun z hz => (Finset.mem_filter.mp (Finset.mem_coe.mp hz)).2
  have hZ : (Z : Set Plane) ⊆ region (Λ : Set Site) := fun z hz => (Finset.mem_filter.mp (Finset.mem_coe.mp hz)).2
  by_cases h0 : 𝒢₁ (Y.image (cellIx P.M)) * 𝒢₂ (Z.image (cellIx P.M)) = 0
  · rw [mul_mul_mul_comm, h0, zero_mul]; exact zero_le
  obtain ⟨h1, h2⟩ := hle Y Z hY hZ h0
  have hd : Disjoint Y Z := Finset.disjoint_left.mpr fun z a b => Set.disjoint_left.mp hdj (hY (Finset.mem_coe.mpr a)) (hZ (Finset.mem_coe.mpr b))
  rw [mul_mul_mul_comm]
  conv_rhs => rw [hXYZ]
  refine mul_le_mul' h1 ?_
  rw [g_union hd]
  refine le_mul_of_one_le_right zero_le ?_
  rw [ENNReal.one_le_ofReal, Real.one_le_exp_iff]
  have := Jn.cW_nonpos (by linarith [h.hn]) h.hn12 h2
  have := mul_nonneg h.β0.le (neg_nonneg.mpr this)
  linarith

end Prm

end LJ.Low