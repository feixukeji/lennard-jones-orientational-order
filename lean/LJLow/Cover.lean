import LJLow.Upper

/-!
# The upper bound for a bounded region

A bounded region `D` is covered by the squares of a grid which are contained in `D` and by small cells
in the other squares which meet `D`.  Their number is controlled by `bsq D M`.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace LJ.Low

open LJ

/-- The points of the grid. -/
noncomputable def gpt (M : ℝ) (z : Site) : Plane := WithLp.toLp 2 ![M * z.1, M * z.2]

/-- The squares of the grid. -/
noncomputable def gsq (M : ℝ) (z : Site) : Set Plane := Sq (gpt M z) M

lemma mem_gsq {M : ℝ} {z : Site} {x : Plane} : x ∈ gsq M z ↔
    (M * z.1 ≤ x 0 ∧ x 0 < M * z.1 + M) ∧ (M * z.2 ≤ x 1 ∧ x 1 < M * z.2 + M) := by
  unfold gsq Sq gpt
  rw [Set.mem_ofPred_eq, Fin.forall_fin_two]
  simp

lemma floor_of_mem {M t : ℝ} (hM : 0 < M) {k : ℤ} (h : M * k ≤ t ∧ t < M * k + M) : k = ⌊t / M⌋ := by
  symm
  rw [Int.floor_eq_iff, le_div_iff₀ hM, div_lt_iff₀ hM]
  constructor <;> nlinarith [h.1, h.2]

lemma mem_gsq_floor {M : ℝ} (hM : 0 < M) (x : Plane) : x ∈ gsq M (⌊x 0 / M⌋, ⌊x 1 / M⌋) := by
  have h : ∀ t : ℝ, M * ⌊t / M⌋ ≤ t ∧ t < M * ⌊t / M⌋ + M := fun t => by
    have h1 := Int.floor_le (t / M)
    have h2 := Int.lt_floor_add_one (t / M)
    rw [le_div_iff₀ hM] at h1
    rw [div_lt_iff₀ hM] at h2
    constructor <;> linarith
  exact mem_gsq.mpr ⟨h _, h _⟩

lemma gsq_eq {M : ℝ} (hM : 0 < M) {x : Plane} {z : Site} (h : x ∈ gsq M z) : z = (⌊x 0 / M⌋, ⌊x 1 / M⌋) := by
  obtain ⟨h1, h2⟩ := mem_gsq.mp h
  exact Prod.ext (floor_of_mem hM h1) (floor_of_mem hM h2)

lemma gsq_disjoint {M : ℝ} (hM : 0 < M) {z w : Site} (h : z ≠ w) : Disjoint (gsq M z) (gsq M w) :=
  Set.disjoint_left.mpr fun _ h1 h2 => h ((gsq_eq hM h1).trans (gsq_eq hM h2).symm)

/-- Only finitely many squares meet a bounded set. -/
lemma finite_gsq {M : ℝ} (hM : 0 < M) {D : Set Plane} (hD : Bornology.IsBounded D) :
    {z : Site | (gsq M z ∩ D).Nonempty}.Finite := by
  obtain ⟨R, hR⟩ := hD.exists_norm_le
  refine (((Set.finite_Icc (-⌈R / M⌉ - 1) ⌈R / M⌉).prod (Set.finite_Icc (-⌈R / M⌉ - 1) ⌈R / M⌉)).subset ?_)
  rintro z ⟨x, hx, hxD⟩
  have h1 := hR x hxD
  have key : ∀ (t : ℝ) (k : ℤ), |t| ≤ R → (M * k ≤ t ∧ t < M * k + M) → k ∈ Icc (-⌈R / M⌉ - 1) ⌈R / M⌉ := by
    intro t k ht hk
    have h2 := Int.le_ceil (R / M)
    rw [div_le_iff₀ hM] at h2
    have h3 := abs_le.mp ht
    constructor
    · have h4 : (-⌈R / M⌉ - 1 : ℝ) ≤ k := by
        by_contra hc
        push Not at hc
        nlinarith [hk.2]
      exact_mod_cast h4
    · have h4 : (k : ℝ) ≤ ⌈R / M⌉ := by
        by_contra hc
        push Not at hc
        nlinarith [hk.1]
      exact_mod_cast h4
  obtain ⟨h2, h3⟩ := mem_gsq.mp hx
  exact ⟨key _ _ ((Ker.abs_coord_le x 0).trans h1) h2, key _ _ ((Ker.abs_coord_le x 1).trans h1) h3⟩

/-- The squares which meet `D` and are not contained in `D`. -/
def bset (D : Set Plane) (M : ℝ) : Set Site := {z | (gsq M z ∩ D).Nonempty ∧ ¬ gsq M z ⊆ D}

/-- The number of the squares which meet `D` and are not contained in `D`. -/
noncomputable def bsq (D : Set Plane) (M : ℝ) : ℕ := (bset D M).ncard

/-- The subdivision of a square. -/
lemma exists_cell {M : ℝ} (hM : 0 < M) {K : ℕ} (hK : 0 < K) {z : Site} {x : Plane} (hx : x ∈ gsq M z) :
    ∃ i j : Fin K, x ∈ gsq (M / K) (K * z.1 + i, K * z.2 + j) := by
  have hKr : (0 : ℝ) < K := by exact_mod_cast hK
  have hr : 0 < M / K := by positivity
  have key : ∀ (t : ℝ) (k : ℤ), (M * k ≤ t ∧ t < M * k + M) → ∃ i : Fin K,
      M / K * ((K * k + (i : ℕ) : ℤ) : ℝ) ≤ t ∧ t < M / K * ((K * k + (i : ℕ) : ℤ) : ℝ) + M / K := by
    intro t k ht
    set f := ⌊t / (M / K)⌋ with hf
    have h1 := Int.floor_le (t / (M / K))
    have h2 := Int.lt_floor_add_one (t / (M / K))
    rw [le_div_iff₀ hr] at h1
    rw [div_lt_iff₀ hr] at h2
    rw [← hf] at h1 h2
    have e : M / K * K = M := by field_simp
    have h3 : (K : ℤ) * k ≤ f := by
      rw [hf, Int.le_floor, le_div_iff₀ hr]
      push_cast
      calc (K : ℝ) * k * (M / K) = M / K * K * k := by ring
        _ ≤ t := by rw [e]; exact ht.1
    have h4 : f < K * k + K := by
      rw [hf, Int.floor_lt, div_lt_iff₀ hr]
      push_cast
      calc t < M / K * K * k + M / K * K := by rw [e]; exact ht.2
        _ = _ := by ring
    refine ⟨⟨(f - K * k).toNat, by omega⟩, ?_⟩
    have e2 : (K * k + (((f - K * k).toNat : ℕ) : ℤ) : ℤ) = f := by omega
    dsimp only
    rw [e2]
    constructor <;> linarith
  obtain ⟨h1, h2⟩ := mem_gsq.mp hx
  obtain ⟨i, hi⟩ := key _ _ h1
  obtain ⟨j, hj⟩ := key _ _ h2
  exact ⟨i, j, mem_gsq.mpr ⟨hi, hj⟩⟩

lemma gsq_diam {r : ℝ} (hr : 0 < r) {z : Site} {x y : Plane} (hx : x ∈ gsq r z) (hy : y ∈ gsq r z) :
    ‖x - y‖ ≤ 3 / 2 * r := by
  obtain ⟨a1, a2⟩ := mem_gsq.mp hx
  obtain ⟨b1, b2⟩ := mem_gsq.mp hy
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [norm_two, PiLp.sub_apply, PiLp.sub_apply]
  have h1 : (x 0 - y 0) ^ 2 ≤ r ^ 2 := sq_le_sq' (by linarith [a1.1, b1.2]) (by linarith [a1.2, b1.1])
  have h2 : (x 1 - y 1) ^ 2 ≤ r ^ 2 := sq_le_sq' (by linarith [a2.1, b2.2]) (by linarith [a2.2, b2.1])
  nlinarith

/-- The cover of a bounded region. -/
theorem exists_cover {ℓ : ℝ} (hℓ : 0 < ℓ) {M : ℝ} (hM : 0 < M) {D : Set Plane} (hD : Bornology.IsBounded D)
    (hDm : MeasurableSet D) : ∃ (I J : Type) (_ : Fintype I) (_ : Fintype J) (q : I → Plane) (c : J → Set Plane),
    (∀ i, Sq (q i) M ⊆ D) ∧ (∀ j, c j ⊆ D) ∧ (∀ j, MeasurableSet (c j)) ∧
    (∀ j, ∀ x ∈ c j, ∀ y ∈ c j, ‖x - y‖ ≤ 9 / 10 * ℓ) ∧
    (Pairwise fun i j => Disjoint (Sq (q i) M) (Sq (q j) M)) ∧ (Pairwise fun i j => Disjoint (c i) (c j)) ∧
    (∀ i j, Disjoint (Sq (q i) M) (c j)) ∧ (⋃ i, Sq (q i) M) ∪ ⋃ j, c j = D ∧
    ENNReal.ofReal (Fintype.card I * M ^ 2) ≤ volume D ∧
    Fintype.card J = ⌈2 * M / ℓ⌉₊ ^ 2 * bsq D M := by
  classical
  set K := ⌈2 * M / ℓ⌉₊ with hK
  have hK0 : 0 < K := Nat.ceil_pos.mpr (by positivity)
  have hKr : (0 : ℝ) < K := by exact_mod_cast hK0
  have hr0 : 0 < M / K := by positivity
  have hr : M / K ≤ ℓ / 2 := by
    have := Nat.le_ceil (2 * M / ℓ)
    rw [div_le_iff₀ hℓ] at this
    rw [div_le_iff₀ hKr]
    linarith
  have hfin := finite_gsq hM hD
  have hIf : {z : Site | gsq M z ⊆ D}.Finite := hfin.subset fun z hz => by
    refine ⟨gpt M z, ?_, hz ?_⟩ <;>
    · refine mem_gsq.mpr ?_
      simp [gpt, hM]
  have hBf : (bset D M).Finite := hfin.subset fun z hz => hz.1
  have : Fintype {z : Site // gsq M z ⊆ D} := hIf.fintype
  have := hBf.fintype
  set c : ↥(bset D M) × Fin K × Fin K → Set Plane := fun p =>
    D ∩ gsq (M / K) (K * p.1.1.1 + p.2.1, K * p.1.1.2 + p.2.2) with hc
  -- cells lie in their squares
  have hcs : ∀ p, c p ⊆ gsq M p.1.1 := fun p x hx => by
    obtain ⟨h1, h2⟩ := mem_gsq.mp hx.2
    have key : ∀ (t : ℝ) (k : ℤ) (i : Fin K), (M / K * ((K * k + (i : ℕ) : ℤ) : ℝ) ≤ t ∧
        t < M / K * ((K * k + (i : ℕ) : ℤ) : ℝ) + M / K) → M * k ≤ t ∧ t < M * k + M := fun t k i h => by
      push_cast at h
      have e : M / K * K = M := by field_simp
      have e1 : M / K * (K * k + i) = M * k + M / K * i := by
        calc _ = M / K * K * k + M / K * i := by ring
          _ = _ := by rw [e]
      have h3 : (i : ℝ) + 1 ≤ K := by exact_mod_cast i.2
      have h4 : M / K * ((i : ℝ) + 1) ≤ M / K * K := by gcongr
      have h5 : 0 ≤ M / K * (i : ℝ) := by positivity
      rw [e] at h4
      rw [e1] at h
      constructor <;> linarith [h.1, h.2]
    exact mem_gsq.mpr ⟨key _ _ _ h1, key _ _ _ h2⟩
  refine ⟨{z : Site // gsq M z ⊆ D}, ↥(bset D M) × Fin K × Fin K, ‹_›, inferInstance, fun z => gpt M z.1, c,
    fun i => i.2, fun j x hx => hx.1, fun j => hDm.inter (measurableSet_Sq _ _), fun j x hx y hy => ?_,
    fun i j hij => ?_, fun i j hij => ?_, fun i j => ?_, ?_, ?_, ?_⟩
  · refine (gsq_diam hr0 hx.2 hy.2).trans ?_
    linarith
  · exact gsq_disjoint hM fun h => hij (Subtype.ext h)
  · refine Set.disjoint_left.mpr fun x hx hy => hij ?_
    have h1 : i.1.1 = j.1.1 := (gsq_eq hM (hcs i hx)).trans (gsq_eq hM (hcs j hy)).symm
    have h2 := (gsq_eq hr0 hx.2).trans (gsq_eq hr0 hy.2).symm
    have h3 := congrArg Prod.fst h2
    have h4 := congrArg Prod.snd h2
    simp only [h1] at h3 h4
    refine Prod.ext (Subtype.ext h1) (Prod.ext (Fin.ext ?_) (Fin.ext ?_)) <;> omega
  · refine Set.disjoint_left.mpr fun x hx hy => j.1.2.2 ?_
    have h1 : i.1 = j.1.1 := (gsq_eq hM hx).trans (gsq_eq hM (hcs j hy)).symm
    rw [← h1]; exact i.2
  · ext x
    simp only [Set.mem_union, Set.mem_iUnion]
    constructor
    · rintro (⟨i, hx⟩ | ⟨j, hx⟩)
      · exact i.2 hx
      · exact hx.1
    · intro hx
      have h1 := mem_gsq_floor hM x
      set z : Site := (⌊x 0 / M⌋, ⌊x 1 / M⌋) with hz
      by_cases h : gsq M z ⊆ D
      · exact Or.inl ⟨⟨z, h⟩, h1⟩
      · obtain ⟨i, j, hij⟩ := exists_cell hM hK0 h1
        exact Or.inr ⟨⟨⟨z, ⟨x, h1, hx⟩, h⟩, i, j⟩, hx, hij⟩
  · have h1 : volume (⋃ i : {z : Site // gsq M z ⊆ D}, gsq M i.1) = ∑ i : {z : Site // gsq M z ⊆ D}, volume (gsq M i.1) := by
      rw [measure_iUnion (fun i j hij => gsq_disjoint hM fun h => hij (Subtype.ext h)) fun i => measurableSet_Sq _ _,
        tsum_fintype]
    have h2 : ∀ i : {z : Site // gsq M z ⊆ D}, volume (gsq M i.1) = ENNReal.ofReal (M ^ 2) := fun i => volume_Sq _ hM.le
    simp_rw [h2, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at h1
    rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast, ← h1]
    exact measure_mono (Set.iUnion_subset fun i => i.2)
  · rw [Fintype.card_prod, Fintype.card_prod, Fintype.card_fin, ← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]
    unfold bsq; ring

namespace SPair

variable {m n ℓ : ℝ} (S : SPair m n ℓ)

/-- **The upper bound for a bounded region.** -/
theorem upper_dom (hn : 2 < n) (hm : n < m) (hℓ : 0 < ℓ) {c₀ w₀ η K₀ : ℝ} (hc₀ : 0 < c₀) (hw₀ : 0 < w₀) (hη : 0 < η) :
    ∃ G : Ker, G.Rapid ∧ (∀ ξ, G.k ξ ^ 2 ≤ S.K.k ξ) ∧ G.k 0 = 0 ∧ ∃ b₁ : ℝ, 2 ≤ b₁ ∧ ∀ b, b₁ ≤ b →
      ∀ μ : ℝ, |μ| ≤ K₀ → ∀ D : Set Plane, Bornology.IsBounded D → MeasurableSet D → ∀ δ : Finset Plane → ℝ,
      (∀ X : Finset Plane, (X : Set Plane) ⊆ D → ∀ {I J : Type} [Fintype I] [Fintype J] (q : I → Plane) (c : J → Set Plane),
        (∀ i, Sq (q i) (b ^ 2) ⊆ D) → (∀ j, c j ⊆ D) → (∀ j, ∀ x ∈ c j, ∀ y ∈ c j, ‖x - y‖ ≤ 9 / 10 * ℓ) →
        (Pairwise fun i j => Disjoint (Sq (q i) (b ^ 2)) (Sq (q j) (b ^ 2))) →
        (Pairwise fun i j => Disjoint (c i) (c j)) → (∀ i j, Disjoint (Sq (q i) (b ^ 2)) (c j)) →
        S.LocIneq G c₀ w₀ b q c X (δ X)) →
      cI D (fun X => ENNReal.ofReal ((b ^ 60 * Real.exp (thL m n ℓ + μ)) ^ X.card) *
        ENNReal.ofReal (Real.exp (-(b ^ 60 * δ X)))) ≤
        ENNReal.ofReal (Real.exp ((volume D).toReal * (rhoL ℓ * max μ 0 + η) +
          62 * ⌈2 * b ^ 2 / ℓ⌉₊ ^ 2 * Real.log b * bsq D (b ^ 2))) := by
  obtain ⟨G, hr, hG, hG0, b₁, hb₁, h⟩ := S.upper hn hm hℓ (K₀ := K₀) hc₀ hw₀ hη
  refine ⟨G, hr, hG, hG0, b₁, hb₁, fun b hb μ hμ D hD hDm δ hδ => ?_⟩
  have hb0 : 0 < b := by linarith
  have hρ := rhoL_pos hℓ
  obtain ⟨I, J, _, _, q, c, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := exists_cover hℓ (pow_pos hb0 2) hD hDm
  have h11 := h b hb μ hμ q c h3 h4 h5 h6 h7 δ fun X hX => hδ X (by rwa [h8] at hX) q c h1 h2 h4 h5 h6 h7
  rw [h8] at h11
  refine h11.trans ?_
  rw [← ENNReal.ofReal_mul (Real.exp_pos _).le]
  refine ENNReal.ofReal_le_ofReal ?_
  have hv : volume D ≠ ∞ := hD.measure_lt_top.ne
  have h12 : Fintype.card I * (b ^ 2) ^ 2 ≤ (volume D).toReal := by
    rwa [← ENNReal.ofReal_le_iff_le_toReal hv]
  have h13 : (b ^ 62) ^ Fintype.card J = Real.exp (62 * ⌈2 * b ^ 2 / ℓ⌉₊ ^ 2 * Real.log b * bsq D (b ^ 2)) := by
    have h14 : ∀ k : ℕ, b ^ k = Real.exp (k * Real.log b) := fun k => by rw [Real.exp_nat_mul, Real.exp_log hb0]
    rw [h10, ← pow_mul, h14]; congr 1; push_cast; ring
  rw [h13, ← Real.exp_add]
  refine Real.exp_le_exp.mpr (add_le_add ?_ le_rfl)
  have h14 : 0 ≤ rhoL ℓ * max μ 0 + η := add_nonneg (mul_nonneg hρ.le (le_max_right _ _)) hη.le
  calc _ = Fintype.card I * (b ^ 2) ^ 2 * (rhoL ℓ * max μ 0 + η) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right h12 h14

/-- **The upper bound for configurations with a local lower bound for the excess.** -/
theorem upper_cfg (hn : 2 < n) (hm : n < m) (hℓ : 0 < ℓ) {c₀ η K₀ : ℝ} (hc₀ : 0 < c₀) (hη : 0 < η) :
    ∃ b₁ : ℝ, 2 ≤ b₁ ∧ ∀ b, b₁ ≤ b →
      ∀ μ : ℝ, |μ| ≤ K₀ → ∀ D : Set Plane, Bornology.IsBounded D → MeasurableSet D → ∀ δ : Finset Plane → ℝ,
      (∀ X : Finset Plane, (X : Set Plane) ⊆ D → ∃ Y : Set Plane, Y ∩ D = X ∧ IsCfg S c₀ Y (δ X)) →
      cI D (fun X => ENNReal.ofReal ((b ^ 60 * Real.exp (thL m n ℓ + μ)) ^ X.card) *
        ENNReal.ofReal (Real.exp (-(b ^ 60 * δ X)))) ≤
        ENNReal.ofReal (Real.exp ((volume D).toReal * (rhoL ℓ * max μ 0 + η) +
          62 * ⌈2 * b ^ 2 / ℓ⌉₊ ^ 2 * Real.log b * bsq D (b ^ 2))) := by
  classical
  obtain ⟨w₀, hw₀, hlow⟩ : ∃ w₀ : ℝ, 0 < w₀ ∧ ∀ x : Plane, x ≠ 0 → ‖x‖ ≤ 9 / 10 * ℓ → w₀ ≤ S.w x := S.low
  obtain ⟨G, hr, hG, hG0, b₁, hb₁, h⟩ := S.upper_dom hn hm hℓ (K₀ := K₀) hc₀ hw₀ hη
  obtain ⟨b₀, hb₀, hloc⟩ := S.loc hℓ hc₀ hw₀ hlow hr hG hG0
  refine ⟨max b₁ b₀, hb₁.trans (le_max_left _ _), fun b hb μ hμ D hD hDm δ hδ =>
    h b ((le_max_left _ _).trans hb) μ hμ D hD hDm δ fun X hX I J _ _ q c h1 h2 h4 h5 h6 h7 => ?_⟩
  obtain ⟨Y, hY, hcfg⟩ := hδ X hX
  have hXY : ∀ x, x ∈ X ↔ x ∈ Y ∧ x ∈ D := fun x => by rw [← Finset.mem_coe, ← hY]; rfl
  exact hloc b ((le_max_right _ _).trans hb) Y (δ X) hcfg q c (fun i => X.filter (· ∈ Sq (q i) (b ^ 2)))
    (fun j => X.filter (· ∈ c j)) (fun i => by
      ext x
      simp only [Finset.coe_filter, Set.mem_ofPred_eq, Set.mem_inter_iff, hXY]
      exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, h1 i h.2⟩, h.2⟩⟩) (fun j x hx => by
      rw [Finset.mem_coe, Finset.mem_filter, hXY] at hx
      exact ⟨hx.1.1, hx.2⟩) h4 h5 h6 h7

end SPair

end LJ.Low