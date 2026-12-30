import LJLow.Neg

/-!
# Gluing by reflections

Let `S` be a class of finite configurations in a rectangle, such that the interaction of any two elements of `S`, the second one
reflected in a line at distance `1/2` outside a side of the rectangle, is at most `-g` with a number `g` depending on the side.
Joining two pieces by such a reflection gives a class of the same kind for a larger rectangle.  The quantity
`log Z + β/2 ∑ g` is at least doubled, which in the limit gives `log Z + β/2 ∑ g ≤ β p (l₁ + 1) (l₂ + 1)`.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace LJ.Low

open LJ LJ.LowStatement

namespace Jn

/-- Measure preserving changes of variables. -/
lemma cI_map (e : Plane ≃ᵐ Plane) (he : MeasurePreserving e) (D : Set Plane) (F : Finset Plane → ℝ≥0∞) :
    cI (e ⁻¹' D) (fun X => F (X.image e)) = cI D F := by
  classical
  unfold cI
  refine tsum_congr fun k => ?_
  congr 1
  unfold cT
  have h := (volume_preserving_pi (fun _ : Fin k => he)).setLIntegral_comp_preimage_emb
    (MeasurableEquiv.piCongrRight fun _ : Fin k => e).measurableEmbedding (fun x => F (im x)) {x : Fin k → Plane | ∀ i, x i ∈ D}
  rw [← h]
  refine lintegral_congr fun x => ?_
  change F ((Finset.univ.image x).image e) = F (Finset.univ.image fun i => e (x i))
  rw [Finset.image_image]
  rfl

/-- The interaction energy. -/
noncomputable def cW (m n : ℝ) (X Y : Finset Plane) : ℝ := ∑ x ∈ X, ∑ y ∈ Y, Gen.V m n ‖x - y‖

lemma cW_comm (m n : ℝ) (X Y : Finset Plane) : cW m n X Y = cW m n Y X := by
  unfold cW; rw [Finset.sum_comm]; simp_rw [norm_sub_rev]

lemma cW_union_left (m n : ℝ) {X X' : Finset Plane} (h : Disjoint X X') (Y : Finset Plane) :
    cW m n (X ∪ X') Y = cW m n X Y + cW m n X' Y := Finset.sum_union h

lemma cW_union_right (m n : ℝ) (X : Finset Plane) {Y Y' : Finset Plane} (h : Disjoint Y Y') :
    cW m n X (Y ∪ Y') = cW m n X Y + cW m n X Y' := by
  rw [cW_comm, cW_union_left m n h, cW_comm m n Y, cW_comm m n Y']

lemma EF_union_eq (m n : ℝ) {X Y : Finset Plane} (h : Disjoint X Y) : EF m n (X ∪ Y) = EF m n X + EF m n Y + cW m n X Y := by
  have h1 : ∀ Z : Finset Plane, EF m n Z = 1 / 2 * cW m n Z Z := fun _ => rfl
  rw [h1, h1, h1, cW_union_left m n h, cW_union_right m n _ h, cW_union_right m n _ h, cW_comm m n Y X]
  ring

lemma cW_nonpos {m n : ℝ} (hn : 2 < n) (hm : n < m) {X Y : Finset Plane} (h : ∀ x ∈ X, ∀ y ∈ Y, 1 ≤ ‖x - y‖) : cW m n X Y ≤ 0 :=
  Finset.sum_nonpos fun x hx => Finset.sum_nonpos fun y hy => V_nonpos hn hm (h x hx y hy)

lemma cW_image (m n : ℝ) {e : Plane → Plane} (he : Isometry e) (X Y : Finset Plane) :
    cW m n (X.image e) (Y.image e) = cW m n X Y := by
  unfold cW
  rw [Finset.sum_image fun a _ b _ h => he.injective h]
  simp_rw [Finset.sum_image fun a _ b _ h => he.injective h, ← dist_eq_norm, he.dist_eq]

lemma EF_image (m n : ℝ) {e : Plane → Plane} (he : Isometry e) (X : Finset Plane) : EF m n (X.image e) = EF m n X :=
  congrArg (1 / 2 * ·) (cW_image m n he X X)

lemma gW_image (m n β μ : ℝ) {e : Plane → Plane} (he : Isometry e) (X : Finset Plane) : gW m n β μ (X.image e) = gW m n β μ X := by
  unfold gW; rw [EF_image m n he, Finset.card_image_of_injective _ he.injective]

/-- The reflection of the coordinate `i` in the line `z i = c / 2`. -/
noncomputable def rf (i : Fin 2) (c : ℝ) : Plane ≃ᵢ Plane :=
  (LinearIsometryEquiv.piLpCongrRight 2 fun j : Fin 2 =>
    if j = i then LinearIsometryEquiv.neg ℝ (E := ℝ) else LinearIsometryEquiv.refl ℝ ℝ).toIsometryEquiv.trans
      (IsometryEquiv.addRight (WithLp.toLp 2 (Pi.single i c)))

lemma rf_same (i : Fin 2) (c : ℝ) (z : Plane) : rf i c z i = c - z i := by
  simp [rf]; ring

lemma rf_ne {i j : Fin 2} (h : j ≠ i) (c : ℝ) (z : Plane) : rf i c z j = z j := by
  simp [rf, h]

lemma rf_mp (i : Fin 2) (c : ℝ) : MeasurePreserving (rf i c) := by
  have h1 := (LinearIsometryEquiv.piLpCongrRight 2 fun j : Fin 2 =>
    if j = i then LinearIsometryEquiv.neg ℝ (E := ℝ) else LinearIsometryEquiv.refl ℝ ℝ).measurePreserving
  exact (measurePreserving_add_right volume (WithLp.toLp 2 (Pi.single i c) : Plane)).comp h1

lemma rf_ext {z w : Plane} (i : Fin 2) (h1 : z i = w i) (h2 : ∀ j, j ≠ i → z j = w j) : z = w := by
  ext j
  by_cases h : j = i
  · rw [h]; exact h1
  · exact h2 j h

lemma rf_rf (i : Fin 2) (c : ℝ) (z : Plane) : rf i c (rf i c z) = z :=
  rf_ext i (by rw [rf_same, rf_same]; ring) fun j hj => by rw [rf_ne hj, rf_ne hj]

lemma rf_conj (i : Fin 2) (c c' : ℝ) (z : Plane) : rf i c (rf i c' (rf i c z)) = rf i (2 * c - c') z :=
  rf_ext i (by rw [rf_same, rf_same, rf_same, rf_same]; ring) fun j hj => by rw [rf_ne hj, rf_ne hj, rf_ne hj, rf_ne hj]

lemma rf_comm {i j : Fin 2} (h : j ≠ i) (c c' : ℝ) (z : Plane) : rf j c' (rf i c z) = rf i c (rf j c' z) := by
  refine rf_ext i ?_ fun k hk => ?_
  · rw [rf_ne h.symm, rf_same, rf_same, rf_ne h.symm]
  · obtain rfl : k = j := by omega
    rw [rf_same, rf_ne hk, rf_ne hk, rf_same]

lemma rf_image_image (i : Fin 2) (c : ℝ) (X : Finset Plane) : (X.image (rf i c)).image (rf i c) = X := by
  rw [Finset.image_image]
  have : (rf i c : Plane → Plane) ∘ rf i c = id := funext fun z => rf_rf i c z
  rw [this, Finset.image_id]

/-- The rectangle `[0, l 0] × [0, l 1]`. -/
def Bxs (l : Fin 2 → ℝ) : Set Plane := {z | ∀ i, z i ∈ Icc (0 : ℝ) (l i)}

lemma measurableSet_Bxs (l : Fin 2 → ℝ) : MeasurableSet (Bxs l) := by
  have : Bxs l = ⋂ i, (fun z : Plane => z i) ⁻¹' Icc (0 : ℝ) (l i) := by ext z; simp [Bxs]
  rw [this]
  exact MeasurableSet.iInter fun i => (by fun_prop : Measurable fun z : Plane => z i) measurableSet_Icc

lemma one_le_dist {x y : Plane} (i : Fin 2) (h : x i + 1 ≤ y i) : 1 ≤ ‖x - y‖ := by
  refine le_trans ?_ (PiLp.norm_apply_le (x - y) i)
  rw [PiLp.sub_apply, Real.norm_eq_abs, abs_sub_comm]
  exact le_trans (by linarith) (le_abs_self _)

/-- A class of configurations in a rectangle, with the gains at the four sides. -/
structure Pc (m n : ℝ) (l : Fin 2 → ℝ) (S : Set (Finset Plane)) (g h : Fin 2 → ℝ) : Prop where
  pos : ∀ i, 0 ≤ l i
  sub : ∀ X ∈ S, (X : Set Plane) ⊆ Bxs l
  lo : ∀ i, ∀ X ∈ S, ∀ Y ∈ S, cW m n X (Y.image (rf i (-1))) ≤ -g i
  hi : ∀ i, ∀ X ∈ S, ∀ Y ∈ S, cW m n X (Y.image (rf i (2 * l i + 1))) ≤ -h i

/-- The sides after a doubling. -/
noncomputable def dl (i : Fin 2) (l : Fin 2 → ℝ) : Fin 2 → ℝ := Function.update l i (2 * l i + 1)

/-- The class after a doubling. -/
def dS (i : Fin 2) (l : Fin 2 → ℝ) (S : Set (Finset Plane)) : Set (Finset Plane) :=
  {Z | ∃ X ∈ S, ∃ Y ∈ S, Z = X ∪ Y.image (rf i (2 * l i + 1))}

/-- The gains after a doubling. -/
noncomputable def dg (i : Fin 2) (g h : Fin 2 → ℝ) : Fin 2 → ℝ := Function.update (fun j => 2 * h j) i (g i)

lemma dl_same (i : Fin 2) (l : Fin 2 → ℝ) : dl i l i = 2 * l i + 1 := Function.update_self ..
lemma dl_ne {i j : Fin 2} (h : j ≠ i) (l : Fin 2 → ℝ) : dl i l j = l j := Function.update_of_ne h ..
lemma dg_same (i : Fin 2) (g h : Fin 2 → ℝ) : dg i g h i = g i := Function.update_self ..
lemma dg_ne {i j : Fin 2} (h : j ≠ i) (g g' : Fin 2 → ℝ) : dg i g g' j = 2 * g' j := Function.update_of_ne h ..

section

variable {m n : ℝ} (hn : 2 < n) (hm : n < m) {l : Fin 2 → ℝ} {S : Set (Finset Plane)} {g h : Fin 2 → ℝ}

lemma mem_rf {i : Fin 2} {c : ℝ} {Y : Finset Plane} {z : Plane} (hz : z ∈ Y.image (rf i c)) : rf i c z ∈ Y := by
  obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hz
  rwa [rf_rf]

lemma Pc.disj (hP : Pc m n l S g h) (i : Fin 2) {X Y : Finset Plane} (hX : X ∈ S) (hY : Y ∈ S) :
    Disjoint X (Y.image (rf i (2 * l i + 1))) := by
  refine Finset.disjoint_left.mpr fun z hz hz' => ?_
  have h1 := (hP.sub X hX hz i).2
  have h2 := (hP.sub Y hY (mem_rf hz') i).2
  rw [rf_same] at h2
  linarith

/-- The four interactions between two glued pairs, of which two are dropped. -/
lemma cW_four {A B C D : Finset Plane} (hAB : Disjoint A B) (hCD : Disjoint C D) (h1 : cW m n A D ≤ 0) (h2 : cW m n B C ≤ 0) :
    cW m n (A ∪ B) (C ∪ D) ≤ cW m n A C + cW m n B D := by
  rw [cW_union_left m n hAB, cW_union_right m n _ hCD, cW_union_right m n _ hCD]
  linarith

include hn hm

omit hn hm in
lemma sep_rf {X Y : Finset Plane} (hX : (X : Set Plane) ⊆ Bxs l) (hY : (Y : Set Plane) ⊆ Bxs l) {j : Fin 2} {c : ℝ}
    (hc : c = -1 ∨ c = 2 * l j + 1) : ∀ x ∈ X, ∀ y ∈ Y.image (rf j c), 1 ≤ ‖x - y‖ := fun x hx y hy => by
  have h1 := hX hx j
  have h2 := hY (mem_rf hy) j
  rw [rf_same] at h2
  rcases hc with rfl | rfl
  · rw [norm_sub_rev]; exact one_le_dist j (by linarith [h1.1, h2.1])
  · exact one_le_dist j (by linarith [h1.2, h2.2])

omit hn hm in
lemma Pc.dsub (hP : Pc m n l S g h) (i : Fin 2) {X Y : Finset Plane} (hX : X ∈ S) (hY : Y ∈ S) :
    (X : Set Plane) ⊆ Bxs (dl i l) ∧ ((Y.image (rf i (2 * l i + 1)) : Finset Plane) : Set Plane) ⊆ Bxs (dl i l) := by
  constructor
  · intro z hz j
    have h1 := hP.sub X hX hz j
    by_cases hj : j = i
    · subst hj; rw [dl_same]; have := hP.pos j; exact ⟨h1.1, by linarith [h1.2]⟩
    · rw [dl_ne hj]; exact h1
  · intro z hz j
    have h1 := hP.sub Y hY (mem_rf hz) j
    by_cases hj : j = i
    · subst hj; rw [rf_same] at h1; rw [dl_same]; have := hP.pos j; exact ⟨by linarith [h1.2], by linarith [h1.1]⟩
    · rw [rf_ne hj] at h1; rw [dl_ne hj]; exact h1

/-- The interaction of two glued pairs. -/
lemma Pc.pair (hP : Pc m n l S g h) (i j : Fin 2) {c : ℝ} (hc : c = -1 ∨ c = 2 * dl i l j + 1) {X₁ X₂ Y₁ Y₂ : Finset Plane}
    (hX₁ : X₁ ∈ S) (hX₂ : X₂ ∈ S) (hY₁ : Y₁ ∈ S) (hY₂ : Y₂ ∈ S) :
    cW m n X₁ (Y₁.image (rf j c)) ≤ 0 ∧
    cW m n (X₂.image (rf i (2 * l i + 1))) ((Y₂.image (rf i (2 * l i + 1))).image (rf j c)) ≤ 0 ∧
    cW m n (X₁ ∪ X₂.image (rf i (2 * l i + 1))) ((Y₁ ∪ Y₂.image (rf i (2 * l i + 1))).image (rf j c)) ≤
      cW m n X₁ (Y₁.image (rf j c)) +
        cW m n (X₂.image (rf i (2 * l i + 1))) ((Y₂.image (rf i (2 * l i + 1))).image (rf j c)) := by
  have hx := hP.dsub i hX₁ hX₂
  have hy := hP.dsub i hY₁ hY₂
  refine ⟨cW_nonpos hn hm (sep_rf hx.1 hy.1 hc), cW_nonpos hn hm (sep_rf hx.2 hy.2 hc), ?_⟩
  rw [Finset.image_union]
  exact cW_four (hP.disj i hX₁ hX₂) ((Finset.disjoint_image (rf j c).injective).mpr (hP.disj i hY₁ hY₂))
    (cW_nonpos hn hm (sep_rf hx.1 hy.2 hc)) (cW_nonpos hn hm (sep_rf hx.2 hy.1 hc))

omit hn hm in
lemma cW_rf_ne {i j : Fin 2} (hj : j ≠ i) (c c' : ℝ) (X Y : Finset Plane) :
    cW m n (X.image (rf i c)) ((Y.image (rf i c)).image (rf j c')) = cW m n X (Y.image (rf j c')) := by
  have h1 : (Y.image (rf i c)).image (rf j c') = (Y.image (rf j c')).image (rf i c) := by
    rw [Finset.image_image, Finset.image_image]
    exact Finset.image_congr fun z _ => rf_comm hj c c' z
  rw [h1, cW_image m n (rf i c).isometry]

omit hn hm in
lemma cW_rf_same (i : Fin 2) (c c' : ℝ) (X Y : Finset Plane) :
    cW m n (X.image (rf i c)) ((Y.image (rf i c)).image (rf i c')) = cW m n X (Y.image (rf i (2 * c - c'))) := by
  have h1 : (Y.image (rf i c)).image (rf i c') = (Y.image (rf i (2 * c - c'))).image (rf i c) := by
    rw [Finset.image_image, Finset.image_image]
    refine Finset.image_congr fun z _ => ?_
    change rf i c' (rf i c z) = rf i c (rf i (2 * c - c') z)
    rw [← rf_conj, rf_rf]
  rw [h1, cW_image m n (rf i c).isometry]

/-- The class of the glued pairs. -/
lemma Pc.double (hP : Pc m n l S g h) (i : Fin 2) : Pc m n (dl i l) (dS i l S) (dg i g g) (dg i g h) where
  pos j := by
    by_cases hj : j = i
    · subst hj; rw [dl_same]; linarith [hP.pos j]
    · rw [dl_ne hj]; exact hP.pos j
  sub := by
    rintro _ ⟨X, hX, Y, hY, rfl⟩
    rw [Finset.coe_union]
    exact union_subset (hP.dsub i hX hY).1 (hP.dsub i hX hY).2
  lo := by
    rintro j _ ⟨X₁, hX₁, X₂, hX₂, rfl⟩ _ ⟨Y₁, hY₁, Y₂, hY₂, rfl⟩
    obtain ⟨-, h2, h3⟩ := hP.pair hn hm i j (Or.inl rfl) hX₁ hX₂ hY₁ hY₂
    have h4 := hP.lo j X₁ hX₁ Y₁ hY₁
    by_cases hj : j = i
    · subst hj; rw [dg_same]; linarith
    · rw [dg_ne hj]
      rw [cW_rf_ne hj] at h3
      have h5 := hP.lo j X₂ hX₂ Y₂ hY₂
      linarith
  hi := by
    rintro j _ ⟨X₁, hX₁, X₂, hX₂, rfl⟩ _ ⟨Y₁, hY₁, Y₂, hY₂, rfl⟩
    obtain ⟨h1, -, h3⟩ := hP.pair hn hm i j (Or.inr rfl) hX₁ hX₂ hY₁ hY₂
    by_cases hj : j = i
    · subst hj
      rw [cW_rf_same] at h3
      have h5 := hP.lo j X₂ hX₂ Y₂ hY₂
      rw [show 2 * (2 * l j + 1) - (2 * dl j l j + 1) = -1 by rw [dl_same]; ring] at h3
      rw [dg_same]; linarith
    · rw [cW_rf_ne hj] at h3
      rw [dl_ne hj] at h1 h3 ⊢
      have h4 := hP.hi j X₁ hX₁ Y₁ hY₁
      have h5 := hP.hi j X₂ hX₂ Y₂ hY₂
      rw [dg_ne hj]; linarith

end

/-- The integral of the weight over a class. -/
noncomputable def ZP (m n β μ : ℝ) (l : Fin 2 → ℝ) (S : Set (Finset Plane)) : ℝ≥0∞ :=
  cI (Bxs l) (S.indicator (gW m n β μ))

section

variable {m n β : ℝ} (hβ : 0 < β) (μ : ℝ) {l : Fin 2 → ℝ} {S : Set (Finset Plane)} {g h : Fin 2 → ℝ}

include hβ

/-- Gluing with a reflected copy. -/
lemma Pc.Z_double (hP : Pc m n l S g h) (i : Fin 2) :
    ZP m n β μ l S * (ENNReal.ofReal (Real.exp (β * h i)) * ZP m n β μ l S) ≤ ZP m n β μ (dl i l) (dS i l S) := by
  classical
  set ρ := rf i (2 * l i + 1) with hρ
  have hm1 := measurableSet_Bxs l
  have hρm : Measurable ρ := ρ.continuous.measurable
  have h1 : cI (ρ ⁻¹' Bxs l) (fun X => ENNReal.ofReal (Real.exp (β * h i)) * S.indicator (gW m n β μ) (X.image ρ)) =
      ENNReal.ofReal (Real.exp (β * h i)) * ZP m n β μ l S := by
    rw [cI_const_mul ENNReal.ofReal_ne_top]
    congr 1
    exact cI_map ρ.toHomeomorph.toMeasurableEquiv (rf_mp i _) (Bxs l) (S.indicator (gW m n β μ))
  rw [← h1]
  have hl := hP.pos i
  have hs1 : Bxs l ⊆ Bxs (dl i l) := by
    intro z hz j
    have h2 := hz j
    by_cases hj : j = i
    · subst hj; rw [dl_same]; exact ⟨h2.1, by linarith [h2.2]⟩
    · rw [dl_ne hj]; exact h2
  have hs2 : ρ ⁻¹' Bxs l ⊆ Bxs (dl i l) := by
    intro z hz j
    have h2 : ρ z j ∈ Icc (0 : ℝ) (l j) := hz j
    by_cases hj : j = i
    · subst hj; rw [hρ, rf_same] at h2; rw [dl_same]; exact ⟨by linarith [h2.2], by linarith [h2.1]⟩
    · rw [hρ, rf_ne hj] at h2; rw [dl_ne hj]; exact h2
  refine cI_union_ge' hm1 (hρm hm1) hs1 hs2 (Set.disjoint_left.mpr fun z hz hz' => ?_) fun X hX => ?_
  · have h2 := (hz i).2
    have h3 := (hz' i).2
    rw [hρ, rf_same] at h3
    linarith
  · set X₁ := X.filter (· ∈ Bxs l) with hX₁
    set X₂ := X.filter (· ∈ ρ ⁻¹' Bxs l) with hX₂
    by_cases h2 : X₁ ∈ S
    swap
    · rw [Set.indicator_of_notMem h2, zero_mul]; exact zero_le
    by_cases h3 : X₂.image ρ ∈ S
    swap
    · rw [Set.indicator_of_notMem h3, mul_zero, mul_zero]; exact zero_le
    have h4 : X = X₁ ∪ (X₂.image ρ).image ρ := by
      rw [hρ, rf_image_image]
      ext z
      rw [Finset.mem_union, hX₁, hX₂, Finset.mem_filter, Finset.mem_filter]
      exact ⟨fun hz => (hX hz).imp (fun h' => ⟨hz, h'⟩) fun h' => ⟨hz, h'⟩, fun hz => hz.elim And.left And.left⟩
    have h5 : X ∈ dS i l S := ⟨X₁, h2, X₂.image ρ, h3, h4⟩
    rw [Set.indicator_of_mem h2, Set.indicator_of_mem h3, Set.indicator_of_mem h5, gW_image m n β μ ρ.isometry]
    have h6 := hP.disj i h2 h3
    have h7 := hP.hi i X₁ h2 _ h3
    rw [← hρ] at h6 h7
    have h8 : (X₂.image ρ).image ρ = X₂ := rf_image_image i _ X₂
    rw [h8] at h4 h6 h7
    have h9 : EF m n X ≤ EF m n X₁ + EF m n X₂ - h i := by rw [h4, EF_union_eq m n h6]; linarith
    have h10 : (X.card : ℝ) = X₁.card + X₂.card := by
      have := Finset.card_union_of_disjoint h6
      rw [← h4] at this
      exact_mod_cast this
    unfold gW
    rw [← ENNReal.ofReal_mul (Real.exp_nonneg _), ← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_add, ← Real.exp_add, h10]
    refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_)
    have := mul_le_mul_of_nonneg_left h9 hβ.le
    linarith

end

section

variable {m n β : ℝ} (hn : 2 < n) (hm : n < m) (hβ : 0 < β) (μ : ℝ) {l : Fin 2 → ℝ}

lemma Bxs_mono {l l' : Fin 2 → ℝ} (h : ∀ i, l i ≤ l' i) : Bxs l ⊆ Bxs l' := by
  intro z hz i
  exact ⟨(hz i).1, (hz i).2.trans (h i)⟩

lemma volume_Bxs_ne_top (l : Fin 2 → ℝ) : volume (Bxs l) ≠ ∞ := by
  have h : Bxs l ⊆ squareBox (|l 0| + |l 1|) := by
    intro z hz i
    refine ⟨(hz i).1, (hz i).2.trans ?_⟩
    have h0 := le_abs_self (l 0); have h1 := le_abs_self (l 1)
    have h2 := abs_nonneg (l 0); have h3 := abs_nonneg (l 1)
    fin_cases i
    · exact (show l 0 ≤ _ by linarith)
    · exact (show l 1 ≤ _ by linarith)
  exact ((measure_mono h).trans_lt (isCompact_squareBox _).measure_lt_top).ne

include hn hm hβ

lemma Bxs_ne_top (l : Fin 2 → ℝ) : cI (Bxs l) (gW m n β μ) ≠ ∞ :=
  cI_gW_ne_top hn hm hβ μ (measurableSet_Bxs l) (volume_Bxs_ne_top l)

lemma one_le_Bxs (l : Fin 2 → ℝ) : 1 ≤ (cI (Bxs l) (gW m n β μ)).toReal := by
  have h := le_cI (Bxs l) (gW m n β μ)
  rw [gW_empty] at h
  have := ENNReal.toReal_mono (Bxs_ne_top hn hm hβ μ l) h
  simpa using this

/-- Packing translates of a rectangle into a square. -/
lemma rect_super (hl : ∀ i, 0 ≤ l i) (k : Fin 2 → ℕ) {L : ℝ} (hk : ∀ i, k i * (l i + 1) ≤ L) :
    (k 0 * k 1 : ℝ) * Real.log (cI (Bxs l) (gW m n β μ)).toReal ≤ lX m n β μ L := by
  classical
  set t : ℕ × ℕ → Plane := fun q => WithLp.toLp 2 ![-((l 0 + 1) * q.1), -((l 1 + 1) * q.2)] with ht
  set D : ℕ × ℕ → Set Plane := fun q => (· + t q) ⁻¹' Bxs l with hD
  have hDm : ∀ q z, z ∈ D q ↔ (0 ≤ z 0 - (l 0 + 1) * q.1 ∧ z 0 - (l 0 + 1) * q.1 ≤ l 0) ∧ 0 ≤ z 1 - (l 1 + 1) * q.2 ∧ z 1 - (l 1 + 1) * q.2 ≤ l 1 := by
    intro q z
    simp only [hD, Bxs, ht, Set.mem_preimage, Set.mem_ofPred_eq, Fin.forall_fin_two, mem_Icc, PiLp.add_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, sub_eq_add_neg]
  have hsep : ∀ q q' : ℕ × ℕ, q ≠ q' → ∀ z ∈ D q, ∀ z' ∈ D q', 1 ≤ ‖z - z'‖ := fun q q' hq z hz z' hz' => by
    rw [hDm] at hz hz'
    have key : ∀ (i : Fin 2) (a b : ℕ), a ≠ b → 0 ≤ z i - (l i + 1) * a → z i - (l i + 1) * a ≤ l i → 0 ≤ z' i - (l i + 1) * b →
        z' i - (l i + 1) * b ≤ l i → 1 ≤ ‖z - z'‖ := fun i a b hab h1 h2 h3 h4 => by
      have hli := hl i
      rcases lt_or_gt_of_ne hab with h | h
      · have h5 : (a : ℝ) + 1 ≤ b := by exact_mod_cast h
        have h6 := mul_le_mul_of_nonneg_left h5 (show 0 ≤ l i + 1 by linarith)
        exact one_le_dist i (by linarith)
      · have h5 : (b : ℝ) + 1 ≤ a := by exact_mod_cast h
        have h6 := mul_le_mul_of_nonneg_left h5 (show 0 ≤ l i + 1 by linarith)
        rw [norm_sub_rev]
        exact one_le_dist i (by linarith)
    by_cases h : q.1 = q'.1
    · exact key 1 q.2 q'.2 (fun h2 => hq (Prod.ext h h2)) hz.2.1 hz.2.2 hz'.2.1 hz'.2.2
    · exact key 0 q.1 q'.1 h hz.1.1 hz.1.2 hz'.1.1 hz'.1.2
  have h1 := cI_prod_ge (Finset.range (k 0) ×ˢ Finset.range (k 1)) (D := D) (fun q _ => (measurable_id.add_const _) (measurableSet_Bxs l))
    (fun q _ q' _ hq => Set.disjoint_left.mpr fun z hz hz' => by
      have := hsep q q' hq z hz z hz'
      rw [sub_self, norm_zero] at this; linarith)
    (gW_empty m n β μ) (gW_meas m n β μ) fun a _ J' _ ha X X' hX hX' => gW_union hn hm hβ μ fun x hx y hy => by
      obtain ⟨q, hq, hy'⟩ := mem_iUnion₂.mp (hX' hy)
      exact hsep a q (fun h => ha (h ▸ hq)) x (hX hx) y hy'
  have hDc : ∀ q, cI (D q) (gW m n β μ) = cI (Bxs l) (gW m n β μ) := fun q => by
    rw [← cI_map (MeasurableEquiv.addRight (t q)) (measurePreserving_add_right volume (t q)) (Bxs l) (gW m n β μ)]
    refine congrArg (cI (D q)) (funext fun X => ?_)
    exact (gW_image m n β μ (isometry_add_right (t q)) X).symm
  simp_rw [hDc] at h1
  rw [Finset.prod_const, Finset.card_product, Finset.card_range, Finset.card_range] at h1
  have h2 : ⋃ q ∈ Finset.range (k 0) ×ˢ Finset.range (k 1), D q ⊆ squareBox L := by
    refine iUnion₂_subset fun q hq z hz => ?_
    rw [Finset.mem_product, Finset.mem_range, Finset.mem_range] at hq
    rw [hDm] at hz
    have key : ∀ (i : Fin 2) (a : ℕ), a < k i → 0 ≤ z i - (l i + 1) * a → z i - (l i + 1) * a ≤ l i → z i ∈ Icc (0 : ℝ) L :=
      fun i a h1 h2 h3 => by
        have hli := hl i
        have h5 : (a : ℝ) + 1 ≤ k i := by exact_mod_cast h1
        have h6 := mul_le_mul_of_nonneg_left h5 (show 0 ≤ l i + 1 by linarith)
        have h7 : 0 ≤ (l i + 1) * a := by positivity
        have h8 := hk i
        constructor <;> linarith
    intro i
    fin_cases i
    · exact key 0 _ hq.1 hz.1.1 hz.1.2
    · exact key 1 _ hq.2 hz.2.1 hz.2.2
  have h3 := ENNReal.toReal_mono (sqX_ne_top hn hm hβ μ _) (h1.trans (cI_mono_set h2 _))
  rw [ENNReal.toReal_pow] at h3
  have h4 := Real.log_le_log (by have := one_le_Bxs hn hm hβ μ l; positivity) h3
  rw [Real.log_pow] at h4
  push_cast at h4
  exact h4

lemma lX_tendsto : Tendsto (fun L : ℝ => lX m n β μ L / L ^ 2) atTop (𝓝 (β * pressure m n β μ)) := by
  refine ((pressure_tendsto hn hm hβ μ).const_mul β).congr' ?_
  filter_upwards [eventually_gt_atTop 0] with L hL
  rw [lX_eq hn hm hβ μ hL]
  field_simp

/-- `log Ξ ≤ β p (l₁ + 1) (l₂ + 1)` for rectangles. -/
theorem rect_le (hl : ∀ i, 0 ≤ l i) :
    Real.log (cI (Bxs l) (gW m n β μ)).toReal ≤ β * pressure m n β μ * ((l 0 + 1) * (l 1 + 1)) := by
  set R := Real.log (cI (Bxs l) (gW m n β μ)).toReal with hR
  have hR0 : 0 ≤ R := Real.log_nonneg (one_le_Bxs hn hm hβ μ l)
  have ha : 0 < l 0 + 1 := by linarith [hl 0]
  have hb : 0 < l 1 + 1 := by linarith [hl 1]
  have h1 : Tendsto (fun L : ℝ => (1 - (l 0 + 1) / L) * (1 - (l 1 + 1) / L) * R) atTop (𝓝 ((1 - 0) * (1 - 0) * R)) :=
    (((tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop tendsto_id)).mul
      (tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop tendsto_id))).mul_const R)
  have h2 := (lX_tendsto hn hm hβ μ).mul_const ((l 0 + 1) * (l 1 + 1))
  have h3 := le_of_tendsto_of_tendsto h1 h2 ?_
  · linarith
  filter_upwards [eventually_ge_atTop (l 0 + 1 + (l 1 + 1))] with L hL
  have hL0 : 0 < L := by linarith
  have key : ∀ a : ℝ, 0 < a → (⌊L / a⌋₊ : ℝ) * a ≤ L ∧ L - a ≤ ⌊L / a⌋₊ * a := fun a ha' => by
    have e1 := Nat.floor_le (div_nonneg hL0.le ha'.le)
    have e2 := Nat.lt_floor_add_one (L / a)
    have e3 : L / a * a = L := div_mul_cancel₀ _ ha'.ne'
    exact ⟨by nlinarith, by nlinarith⟩
  have h4 := rect_super hn hm hβ μ hl ![⌊L / (l 0 + 1)⌋₊, ⌊L / (l 1 + 1)⌋₊] (L := L) (by
    intro i; fin_cases i
    · exact (key _ ha).1
    · exact (key _ hb).1)
  rw [← hR] at h4
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] at h4
  have h5 := mul_le_mul (key _ ha).2 (key _ hb).2 (by linarith) (by positivity)
  have h6 : (1 - (l 0 + 1) / L) * (1 - (l 1 + 1) / L) * R = (L - (l 0 + 1)) * (L - (l 1 + 1)) * R / L ^ 2 := by field_simp
  rw [h6, div_mul_eq_mul_div]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  have h7 := mul_le_mul_of_nonneg_right h5 hR0
  have h8 := mul_le_mul_of_nonneg_right h4 (mul_pos ha hb).le
  linarith

/-- One doubling in both directions. -/
lemma Pc.round {S : Set (Finset Plane)} {g h : Fin 2 → ℝ} (hP : Pc m n l S g h) (hZ : ZP m n β μ l S ≠ 0) :
    ∃ S', Pc m n (fun i => 2 * l i + 1) S' (fun i => 2 * g i) (fun i => 2 * g i) ∧ ZP m n β μ (fun i => 2 * l i + 1) S' ≠ 0 ∧
      4 * Real.log (ZP m n β μ l S).toReal + β * (2 * h 0 + 2 * h 1) ≤
        Real.log (ZP m n β μ (fun i => 2 * l i + 1) S').toReal := by
  have hfin : ∀ (l : Fin 2 → ℝ) (S : Set (Finset Plane)), ZP m n β μ l S ≠ ∞ := fun l S =>
    ((cI_mono (measurableSet_Bxs l) fun X _ => Set.indicator_le_self _ _ X).trans_lt (Bxs_ne_top hn hm hβ μ l).lt_top).ne
  have step : ∀ {l : Fin 2 → ℝ} {S : Set (Finset Plane)} {g h : Fin 2 → ℝ} (_ : Pc m n l S g h) (_ : ZP m n β μ l S ≠ 0) (i : Fin 2),
      ZP m n β μ (dl i l) (dS i l S) ≠ 0 ∧
        2 * Real.log (ZP m n β μ l S).toReal + β * h i ≤ Real.log (ZP m n β μ (dl i l) (dS i l S)).toReal := by
    intro l S g h hP hZ i
    have h1 := hP.Z_double hβ μ i
    have hz : 0 < (ZP m n β μ l S).toReal := ENNReal.toReal_pos hZ (hfin l S)
    have h2 := ENNReal.toReal_mono (hfin _ _) h1
    rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.exp_nonneg _)] at h2
    have h3 := Real.log_le_log (by positivity) h2
    rw [Real.log_mul hz.ne' (by positivity), Real.log_mul (Real.exp_pos _).ne' hz.ne', Real.log_exp] at h3
    refine ⟨fun h0 => ?_, by linarith⟩
    rw [h0, ENNReal.toReal_zero] at h2
    have : 0 < (ZP m n β μ l S).toReal * (Real.exp (β * h i) * (ZP m n β μ l S).toReal) := by positivity
    linarith
  obtain ⟨z1, s1⟩ := step hP hZ 0
  have hP1 := hP.double hn hm 0
  obtain ⟨z2, s2⟩ := step hP1 z1 1
  have hP2 := hP1.double hn hm 1
  have e1 : dl 1 (dl 0 l) = fun i => 2 * l i + 1 := by
    funext i; fin_cases i
    · exact (dl_ne (show (0 : Fin 2) ≠ 1 by decide) _).trans (dl_same 0 l)
    · exact (dl_same 1 _).trans (by rw [dl_ne (show (1 : Fin 2) ≠ 0 by decide)]; rfl)
  have e2 : dg 1 (dg 0 g g) (dg 0 g g) = fun i => 2 * g i := by
    funext i; fin_cases i
    · exact (dg_ne (show (0 : Fin 2) ≠ 1 by decide) _ _).trans (by rw [dg_same]; rfl)
    · exact (dg_same 1 _ _).trans (dg_ne (show (1 : Fin 2) ≠ 0 by decide) _ _)
  have e3 : dg 1 (dg 0 g g) (dg 0 g h) = fun i => 2 * g i := by
    funext i; fin_cases i
    · exact (dg_ne (show (0 : Fin 2) ≠ 1 by decide) _ _).trans (by rw [dg_same]; rfl)
    · exact (dg_same 1 _ _).trans (dg_ne (show (1 : Fin 2) ≠ 0 by decide) _ _)
  rw [e1, e2, e3] at hP2
  rw [e1] at z2 s2
  refine ⟨_, hP2, z2, ?_⟩
  rw [dg_ne (show (1 : Fin 2) ≠ 0 by decide)] at s2
  linarith

/-- **Gluing by reflections.** -/
theorem Pc.bound {S : Set (Finset Plane)} {g h : Fin 2 → ℝ} (hP : Pc m n l S g h) :
    ZP m n β μ l S ≤ ENNReal.ofReal (Real.exp (β * pressure m n β μ * ((l 0 + 1) * (l 1 + 1)) - β / 2 * (g 0 + g 1 + h 0 + h 1))) := by
  by_cases hZ : ZP m n β μ l S = 0
  · rw [hZ]; exact zero_le
  have hfin : ∀ (l : Fin 2 → ℝ) (S : Set (Finset Plane)), ZP m n β μ l S ≠ ∞ := fun l S =>
    ((cI_mono (measurableSet_Bxs l) fun X _ => Set.indicator_le_self _ _ X).trans_lt (Bxs_ne_top hn hm hβ μ l).lt_top).ne
  set A := (l 0 + 1) * (l 1 + 1) with hA
  set Φ := Real.log (ZP m n β μ l S).toReal + β / 2 * (g 0 + g 1 + h 0 + h 1) with hΦ
  -- the iteration
  have key : ∀ k : ℕ, ∃ S' : Set (Finset Plane), Pc m n (fun i => 2 ^ (k + 1) * (l i + 1) - 1) S' (fun i => 2 ^ (k + 1) * g i) (fun i => 2 ^ (k + 1) * g i) ∧
      ZP m n β μ (fun i => 2 ^ (k + 1) * (l i + 1) - 1) S' ≠ 0 ∧
      4 ^ (k + 1) * Φ ≤ Real.log (ZP m n β μ (fun i => 2 ^ (k + 1) * (l i + 1) - 1) S').toReal + β * 2 ^ (k + 1) * (g 0 + g 1) := by
    intro k
    induction k with
    | zero =>
      obtain ⟨S', h1, h2, h3⟩ := hP.round hn hm hβ μ hZ
      have e1 : (fun i => 2 * l i + 1) = fun i => 2 ^ (0 + 1) * (l i + 1) - 1 := by funext i; ring
      have e2 : (fun i => 2 * g i) = fun i => 2 ^ (0 + 1) * g i := by funext i; ring
      rw [e1, e2] at h1
      rw [e1] at h2 h3
      refine ⟨S', h1, h2, ?_⟩
      have e3 : (4 : ℝ) ^ (0 + 1) * Φ = 4 * Real.log (ZP m n β μ l S).toReal + β * (2 * h 0 + 2 * h 1) + β * 2 ^ (0 + 1) * (g 0 + g 1) := by
        rw [hΦ]; ring
      rw [e3]
      exact add_le_add_left h3 _
    | succ k ih =>
      obtain ⟨S', h1, h2, h3⟩ := ih
      obtain ⟨S'', h1', h2', h3'⟩ := h1.round hn hm hβ μ h2
      have e1 : (fun i => 2 * (2 ^ (k + 1) * (l i + 1) - 1) + 1) = fun i => 2 ^ (k + 1 + 1) * (l i + 1) - 1 := by funext i; ring
      have e2 : (fun i => 2 * (2 ^ (k + 1) * g i)) = fun i => 2 ^ (k + 1 + 1) * g i := by funext i; ring
      rw [e1, e2] at h1'
      rw [e1] at h2' h3'
      refine ⟨S'', h1', h2', ?_⟩
      have e3 : (4 : ℝ) ^ (k + 1 + 1) * Φ = 4 * (4 ^ (k + 1) * Φ) := by ring
      have e4 : β * 2 ^ (k + 1 + 1) * (g 0 + g 1) = 2 * (β * 2 ^ (k + 1) * (g 0 + g 1)) := by ring
      rw [e3, e4]
      linarith
  have h1 : Φ ≤ β * pressure m n β μ * A := by
    have h2 : Tendsto (fun k : ℕ => β * pressure m n β μ * A + β * (g 0 + g 1) * (1 / 2 : ℝ) ^ (k + 1)) atTop
        (𝓝 (β * pressure m n β μ * A + β * (g 0 + g 1) * 0)) :=
      tendsto_const_nhds.add (((tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).comp (tendsto_add_atTop_nat 1)).const_mul _)
    rw [mul_zero, add_zero] at h2
    refine ge_of_tendsto' h2 fun k => ?_
    obtain ⟨S', h3, h4, h5⟩ := key k
    have h6 := rect_le hn hm hβ μ h3.pos
    have h7 : Real.log (ZP m n β μ (fun i => 2 ^ (k + 1) * (l i + 1) - 1) S').toReal ≤
        Real.log (cI (Bxs fun i => 2 ^ (k + 1) * (l i + 1) - 1) (gW m n β μ)).toReal :=
      Real.log_le_log (ENNReal.toReal_pos h4 (hfin _ _)) (ENNReal.toReal_mono (Bxs_ne_top hn hm hβ μ _)
        (cI_mono (measurableSet_Bxs _) fun X _ => Set.indicator_le_self _ _ X))
    have h8 : (2 : ℝ) ^ (k + 1) * 2 ^ (k + 1) = 4 ^ (k + 1) := by rw [← mul_pow]; norm_num
    have h9 : (4 : ℝ) ^ (k + 1) * (1 / 2) ^ (k + 1) = 2 ^ (k + 1) := by rw [← mul_pow]; norm_num
    have h10 : (0 : ℝ) < 4 ^ (k + 1) := by positivity
    refine le_of_mul_le_mul_left ?_ h10
    have e1 : (4 : ℝ) ^ (k + 1) * (β * pressure m n β μ * A + β * (g 0 + g 1) * (1 / 2) ^ (k + 1)) =
        β * pressure m n β μ * (4 ^ (k + 1) * A) + β * (g 0 + g 1) * (4 ^ (k + 1) * (1 / 2) ^ (k + 1)) := by ring
    have e2 : ((2 : ℝ) ^ (k + 1) * (l 0 + 1) - 1 + 1) * (2 ^ (k + 1) * (l 1 + 1) - 1 + 1) = 4 ^ (k + 1) * A := by rw [← h8, hA]; ring
    rw [e1, h9, ← e2]
    linarith
  have hz : 0 < (ZP m n β μ l S).toReal := ENNReal.toReal_pos hZ (hfin l S)
  rw [← ENNReal.ofReal_toReal (hfin l S)]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [← Real.log_le_iff_le_exp hz]
  linarith

end

end Jn

end LJ.Low
