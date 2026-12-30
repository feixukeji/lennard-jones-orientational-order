import LJLow.Loc

/-!
# The excess identity for free configurations and for frozen boundary conditions

Lemma "identity" of the paper, in the situations (F) and (B).  Note that `Gen.V m n 0 = 0`, so that
diagonal terms may be kept in the sums.
-/

open MeasureTheory Set Filter Topology

namespace LJ.Low

open LJ LJ.Gen

lemma V_zero {m n : ℝ} (hn : 2 < n) (hm : n < m) : Gen.V m n ‖(0 : Plane)‖ = 0 := by
  unfold Gen.V
  rw [norm_zero, Real.zero_rpow (by linarith), Real.zero_rpow (by linarith)]; simp

/-- Lattice sums of the potential. -/
lemma summable_V {m n ℓ : ℝ} (hn : 2 < n) (hm : n < m) (hℓ : 0 < ℓ) (z : Plane) :
    Summable fun p : ℤ × ℤ => Gen.V m n ‖z - triPoint ℓ p‖ := by
  obtain ⟨D, hD, h⟩ := SPair.abs_V_le hn hm (half_pos hℓ)
  have hs := (summable_dcy hℓ hn z).mul_left D
  refine Summable.of_norm_bounded_eventually hs ?_
  have hf := (summable_dcy hℓ hn z).tendsto_cofinite_zero
  have h2 : 0 < (1 + ℓ / 2) ^ (-n) := Real.rpow_pos_of_pos (by positivity) _
  filter_upwards [hf.eventually (gt_mem_nhds h2)] with p hp
  refine h _ ?_
  by_contra hlt
  push Not at hlt
  refine absurd hp (not_lt.mpr ?_)
  exact Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith) (by linarith)

/-- The energy of the mobile particles, including the interaction with the frozen ones. -/
noncomputable def HB (m n ℓ : ℝ) (S : Finset (ℤ × ℤ)) {ι : Type*} [Fintype ι] (x : ι → Plane) : ℝ :=
  1 / 2 * ∑ i, ∑ j, Gen.V m n ‖x i - x j‖ +
    ∑ i, ∑' p : {p : ℤ × ℤ // p ∉ S}, Gen.V m n ‖x i - triPoint ℓ p.1‖

/-- The sites of `S` as a configuration. -/
noncomputable def sites (ℓ : ℝ) (S : Finset (ℤ × ℤ)) : S → Plane := fun s => triPoint ℓ s.1

lemma tsum_notMem {f : ℤ × ℤ → ℝ} (hf : Summable f) (S : Finset (ℤ × ℤ)) :
    ∑' p : {p : ℤ × ℤ // p ∉ S}, f p.1 = ∑' p, f p - ∑ s : S, f s.1 := by
  rw [← hf.sum_add_tsum_subtype_compl S, Finset.sum_coe_sort S f]; ring

namespace SPair

variable {m n ℓ : ℝ} (P : SPair m n ℓ)

/-- The excess for frozen boundary conditions; the number of particles may differ from `#S`. -/
noncomputable def dB (S : Finset (ℤ × ℤ)) {ι : Type*} [Fintype ι] (x : ι → Plane) : ℝ :=
  HB m n ℓ S x - HB m n ℓ S (sites ℓ S) -
    (siteSum m n ℓ + P.cst) / 2 * ((Fintype.card ι : ℝ) - S.card)

/-- The signs of the signed configuration `X - S`. -/
def sgn (S : Finset (ℤ × ℤ)) (ι : Type*) : ι ⊕ S → ℝ := Sum.elim (fun _ => 1) fun _ => -1

/-- The points of the signed configuration `X - S`. -/
noncomputable def spt (ℓ : ℝ) (S : Finset (ℤ × ℤ)) {ι : Type*} (x : ι → Plane) : ι ⊕ S → Plane :=
  Sum.elim x (sites ℓ S)

/-- Double sums over the signed configuration. -/
lemma sum_sgn {S : Finset (ℤ × ℤ)} {ι : Type*} [Fintype ι] (x : ι → Plane) {f : Plane → ℝ}
    (hf : ∀ z, f (-z) = f z) :
    ∑ k, ∑ l, sgn S ι k * sgn S ι l * f (spt ℓ S x k - spt ℓ S x l) =
      ∑ i, ∑ j, f (x i - x j) - 2 * ∑ i, ∑ s : S, f (x i - triPoint ℓ s.1) +
        ∑ s : S, ∑ s' : S, f (triPoint ℓ s.1 - triPoint ℓ s'.1) := by
  simp only [Fintype.sum_sum_type, sgn, spt, sites, Sum.elim_inl, Sum.elim_inr, one_mul, mul_one,
    neg_mul, mul_neg, Finset.sum_add_distrib, Finset.sum_neg_distrib]
  have : ∑ s : S, ∑ i, f (triPoint ℓ s.1 - x i) = ∑ i, ∑ s : S, f (x i - triPoint ℓ s.1) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun s _ => ?_
    rw [← hf, neg_sub]
  rw [this]; ring

/-- The excess as a quadratic expression in the signed configuration. -/
lemma dB_signed (hn : 2 < n) (hm : n < m) (hℓ : 0 < ℓ) (S : Finset (ℤ × ℤ)) {ι : Type*} [Fintype ι]
    (x : ι → Plane) : 2 * P.dB S x =
    2 * ∑ k, sgn S ι k * ∑' p : ℤ × ℤ, Gen.V m n ‖spt ℓ S x k - triPoint ℓ p‖ +
      ∑ k, ∑ l, sgn S ι k * sgn S ι l * Gen.V m n ‖spt ℓ S x k - spt ℓ S x l‖ -
      (siteSum m n ℓ + P.cst) * ((Fintype.card ι : ℝ) - S.card) := by
  have hsum := fun z => summable_V hn hm hℓ z
  rw [sum_sgn (ℓ := ℓ) x (f := fun z => Gen.V m n ‖z‖) fun z => by rw [norm_neg]]
  have h1 : ∀ z, ∑' p : {p : ℤ × ℤ // p ∉ S}, Gen.V m n ‖z - triPoint ℓ p.1‖ =
      ∑' p : ℤ × ℤ, Gen.V m n ‖z - triPoint ℓ p‖ - ∑ s : S, Gen.V m n ‖z - triPoint ℓ s.1‖ :=
    fun z => tsum_notMem (hsum z) S
  unfold dB HB
  simp only [h1, Fintype.sum_sum_type, sgn, spt, sites, Sum.elim_inl, Sum.elim_inr, one_mul,
    neg_mul, Finset.sum_sub_distrib, Finset.sum_neg_distrib]
  ring

/-- The pair terms of the excess. -/
noncomputable def phiB (S : Finset (ℤ × ℤ)) {ι : Type*} [Fintype ι] [DecidableEq ι] (x : ι → Plane) : ℝ :=
  ∑ i, ∑ j ∈ Finset.univ.erase i, P.w (x i - x j) +
    2 * ∑ i, ∑' p : {p : ℤ × ℤ // p ∉ S}, P.w (x i - triPoint ℓ p.1)

lemma w_zero (hn : 2 < n) (hm : n < m) : P.w 0 = -P.K.F 0 := by
  unfold w; rw [V_zero hn hm]; ring

/-- The excess identity in the situation (B). -/
theorem dB_identity (hn : 2 < n) (hm : n < m) (hℓ : 0 < ℓ) (S : Finset (ℤ × ℤ)) {ι : Type*} [Fintype ι]
    [DecidableEq ι] (x : ι → Plane) : 2 * P.dB S x = P.phiB S x +
      ∑ k, ∑ l, sgn S ι k * sgn S ι l * P.K.F (spt ℓ S x k - spt ℓ S x l) := by
  have hw := fun z => P.summable_w hℓ z
  have hF := fun z => P.poisson hn hm hℓ z
  have h0 : ∀ z, ∑' p : ℤ × ℤ, Gen.V m n ‖z - triPoint ℓ p‖ =
      P.cst + ∑' p : ℤ × ℤ, P.w (z - triPoint ℓ p) := fun z => by
    rw [← (hF z).tsum_eq, ← (hF z).summable.tsum_add (hw z)]
    exact tsum_congr fun p => P.V_eq_add _
  have h1 : ∀ s : ℤ × ℤ, ∑' p : ℤ × ℤ, P.w (triPoint ℓ s - triPoint ℓ p) = -P.K.F 0 := fun s => by
    rw [tsum_eq_single s fun p hp => ?_, sub_self, P.w_zero hn hm]
    rw [← triPoint_sub']; exact P.w_lattice (sub_ne_zero.mpr hp.symm)
  have h2 : ∑ s : S, ∑ s' : S, P.w (triPoint ℓ s.1 - triPoint ℓ s'.1) = -(S.card * P.K.F 0) := by
    have : ∀ s : S, ∑ s' : S, P.w (triPoint ℓ s.1 - triPoint ℓ s'.1) = -P.K.F 0 := fun s => by
      rw [Finset.sum_eq_single s (fun s' _ hs' => ?_) (fun h => absurd (Finset.mem_univ _) h),
        sub_self, P.w_zero hn hm]
      rw [← triPoint_sub']
      exact P.w_lattice (sub_ne_zero.mpr fun h => hs' (Subtype.ext h.symm))
    rw [Finset.sum_congr rfl fun s _ => this s, Finset.sum_const, Finset.card_univ, Fintype.card_coe,
      nsmul_eq_mul]; ring
  have h3 : ∀ i, ∑ j, P.w (x i - x j) = ∑ j ∈ Finset.univ.erase i, P.w (x i - x j) - P.K.F 0 :=
    fun i => by
      rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i), sub_self, P.w_zero hn hm]; ring
  have h4 : ∀ i, ∑' p : {p : ℤ × ℤ // p ∉ S}, P.w (x i - triPoint ℓ p.1) =
      ∑' p : ℤ × ℤ, P.w (x i - triPoint ℓ p) - ∑ s : S, P.w (x i - triPoint ℓ s.1) :=
    fun i => tsum_notMem (hw (x i)) S
  have h5 : ∑ k, ∑ l, sgn S ι k * sgn S ι l * Gen.V m n ‖spt ℓ S x k - spt ℓ S x l‖ =
      ∑ k, ∑ l, sgn S ι k * sgn S ι l * P.K.F (spt ℓ S x k - spt ℓ S x l) +
      ∑ k, ∑ l, sgn S ι k * sgn S ι l * P.w (spt ℓ S x k - spt ℓ S x l) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [P.V_eq_add]; ring
  rw [P.dB_signed hn hm hℓ, h5, sum_sgn (ℓ := ℓ) x P.w_neg, h2, P.siteSum_eq hn hm hℓ]
  unfold phiB
  simp only [h0, Fintype.sum_sum_type, sgn, spt, sites, Sum.elim_inl, Sum.elim_inr, one_mul,
    neg_mul, h1, h3, h4, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_neg_distrib,
    Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul]
  ring

/-- The points of the configuration with frozen boundary. -/
def frY (ℓ : ℝ) (S : Finset (ℤ × ℤ)) {ι : Type*} (x : ι → Plane) : Set Plane :=
  range (Sum.elim x fun p : {p : ℤ × ℤ // p ∉ S} => triPoint ℓ p.1)

/-- Finite sums of pair terms. -/
lemma pairs_le (hℓ : 0 < ℓ) {S : Finset (ℤ × ℤ)} {ι : Type*} [Fintype ι] [DecidableEq ι]
    {x : ι → Plane}
    (hx : Function.Injective (Sum.elim x fun p : {p : ℤ × ℤ // p ∉ S} => triPoint ℓ p.1))
    (T : Finset (Plane × Plane))
    (hT : ∀ q ∈ T, q.1 ∈ frY ℓ S x ∧ q.2 ∈ frY ℓ S x ∧ q.1 ≠ q.2) :
    ∑ q ∈ T, P.w (q.1 - q.2) ≤ P.phiB S x := by
  classical
  set y := Sum.elim x fun p : {p : ℤ × ℤ // p ∉ S} => triPoint ℓ p.1 with hy
  -- finite set of indices
  set T1 : Finset Plane := T.image Prod.fst ∪ T.image Prod.snd with hT1
  have hT1y : ∀ z ∈ T1, ∃ k, y k = z := fun z hz => by
    rcases Finset.mem_union.mp hz with h | h
    · obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp h; exact (hT q hq).1
    · obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp h; exact (hT q hq).2.1
  set J : Finset (ι ⊕ {p : ℤ × ℤ // p ∉ S}) := T1.preimage y hx.injOn with hJ
  set Q : Finset {p : ℤ × ℤ // p ∉ S} := J.toRight with hQ
  set J' : Finset (ι ⊕ {p : ℤ × ℤ // p ∉ S}) := Finset.univ.disjSum Q with hJ'
  have hJJ : J ⊆ J' := fun k hk => by
    rcases k with i | p
    · exact Finset.inl_mem_disjSum.mpr (Finset.mem_univ _)
    · exact Finset.inr_mem_disjSum.mpr (Finset.mem_toRight.mpr hk)
  have hwn : ∀ k l, k ≠ l → 0 ≤ P.w (y k - y l) := fun k l h =>
    P.w_nonneg (sub_ne_zero.mpr fun e => h (hx e))
  have h1 : ∑ q ∈ T, P.w (q.1 - q.2) ≤ ∑ k ∈ J', ∑ l ∈ J', if k = l then 0 else P.w (y k - y l) := by
    rw [← Finset.sum_product' (f := fun k l => if k = l then 0 else P.w (y k - y l))]
    have h2 : T ⊆ (J' ×ˢ J').image fun r => (y r.1, y r.2) := fun q hq => by
      obtain ⟨k, hk1⟩ := (hT q hq).1
      obtain ⟨l, hl1⟩ := (hT q hq).2.1
      have hk : y k = q.1 := hk1
      have hl : y l = q.2 := hl1
      refine Finset.mem_image.mpr ⟨(k, l), Finset.mem_product.mpr ⟨hJJ ?_, hJJ ?_⟩, Prod.ext hk hl⟩
      · exact Finset.mem_preimage.mpr (by
          change y k ∈ T1
          rw [hk]
          exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ hq))
      · exact Finset.mem_preimage.mpr (by
          change y l ∈ T1
          rw [hl]
          exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ hq))
    have h3 : ∑ q ∈ T, P.w (q.1 - q.2) = ∑ q ∈ T, if q.1 = q.2 then 0 else P.w (q.1 - q.2) :=
      Finset.sum_congr rfl fun q hq => (ite_eq_right (hT q hq).2.2).symm
    rw [h3]
    refine (Finset.sum_le_sum_of_subset_of_nonneg h2 fun q hq _ => ?_).trans (le_of_eq ?_)
    · obtain ⟨r, -, rfl⟩ := Finset.mem_image.mp hq
      dsimp only
      split_ifs with h
      · exact le_rfl
      · exact hwn _ _ fun e => h (by rw [e])
    · rw [Finset.sum_image fun r _ r' _ h =>
        Prod.ext (hx (congrArg Prod.fst h)) (hx (congrArg Prod.snd h))]
      refine Finset.sum_congr rfl fun r _ => ?_
      exact if_congr hx.eq_iff rfl rfl
  refine h1.trans ?_
  have h4 : ∀ i : ι, ∑ j, (if (Sum.inl i : ι ⊕ {p : ℤ × ℤ // p ∉ S}) = Sum.inl j then 0 else
      P.w (y (Sum.inl i) - y (Sum.inl j))) = ∑ j ∈ Finset.univ.erase i, P.w (x i - x j) := by
    intro i
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i), ite_eq_left rfl, add_zero]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [ite_eq_right fun e => (Finset.ne_of_mem_erase hj) (Sum.inl_injective e).symm]; rfl
  have h5 : ∀ (i : ι), ∑ p ∈ Q, P.w (x i - triPoint ℓ p.1) ≤
      ∑' p : {p : ℤ × ℤ // p ∉ S}, P.w (x i - triPoint ℓ p.1) := fun i =>
    ((P.summable_w hℓ (x i)).subtype _).sum_le_tsum Q fun p _ => hwn (Sum.inl i) (Sum.inr p) (by simp)
  have h6 : ∀ p ∈ Q, ∑ p' ∈ Q, (if (Sum.inr p : ι ⊕ {p : ℤ × ℤ // p ∉ S}) = Sum.inr p' then 0 else
      P.w (y (Sum.inr p) - y (Sum.inr p'))) = 0 := fun p _ => Finset.sum_eq_zero fun p' _ => by
    split_ifs with h
    · rfl
    · change P.w (triPoint ℓ p.1 - triPoint ℓ p'.1) = 0
      rw [← triPoint_sub']
      exact P.w_lattice (sub_ne_zero.mpr fun e => h (by rw [Subtype.ext e]))
  have h7 : ∑ p ∈ Q, ∑ i, P.w (y (Sum.inr p) - y (Sum.inl i)) =
      ∑ i, ∑ p ∈ Q, P.w (x i - triPoint ℓ p.1) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun p _ => ?_
    rw [← P.w_neg, neg_sub]; rfl
  have h8 : ∑ k ∈ J', ∑ l ∈ J', (if k = l then 0 else P.w (y k - y l)) =
      ∑ i, ∑ j ∈ Finset.univ.erase i, P.w (x i - x j) +
        2 * ∑ i, ∑ p ∈ Q, P.w (x i - triPoint ℓ p.1) := by
    rw [hJ']
    simp only [Finset.sum_disjSum, Finset.sum_add_distrib]
    rw [Finset.sum_congr rfl fun i _ => h4 i, Finset.sum_congr rfl h6, Finset.sum_const_zero]
    simp only [reduceCtorEq, ite_false]
    have h9 : ∑ i, ∑ p ∈ Q, P.w (y (Sum.inl i) - y (Sum.inr p)) =
        ∑ i, ∑ p ∈ Q, P.w (x i - triPoint ℓ p.1) := rfl
    rw [h7, h9]
    ring
  rw [h8]
  unfold phiB
  have := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => h5 i
  linarith

/-- The local field of a frozen configuration, written as a finite signed sum. -/
theorem k1_frozen (hn : 2 < n) (hm : n < m) (hℓ : 0 < ℓ) {S : Finset (ℤ × ℤ)} {ι : Type*} [Fintype ι]
    {x : ι → Plane}
    (hx : Function.Injective (Sum.elim x fun p : {p : ℤ × ℤ // p ∉ S} => triPoint ℓ p.1))
    (G : Ker) (hr : G.Rapid) (hG : ∀ ξ, G.k ξ ^ 2 ≤ P.K.k ξ) (hG0 : G.k 0 = 0) : ∃ Γ : Plane → ℝ,
    Continuous Γ ∧ (∀ z, HasSum (fun p : frY ℓ S x => G.F (z - p.1)) (Γ z)) ∧
    Integrable (fun z => Γ z ^ 2) ∧
    ∀ T : Finset (Plane × Plane), (∀ q ∈ T, q.1 ∈ frY ℓ S x ∧ q.2 ∈ frY ℓ S x ∧ q.1 ≠ q.2) →
      ∑ q ∈ T, P.w (q.1 - q.2) + ∫ z, Γ z ^ 2 ≤ 2 * P.dB S x := by
  classical
  have hi := hr.integrable
  refine ⟨fun z => ∑ k, sgn S ι k * G.F (z - spt ℓ S x k), continuous_finsetSum _ fun k _ =>
    continuous_const.mul (G.continuous_F.comp (continuous_id.sub continuous_const)), fun z => ?_,
    (G.plancherel hi (sgn S ι) (spt ℓ S x)).1, fun T hT => ?_⟩
  · -- the lattice sum vanishes
    obtain ⟨C, hC, h3⟩ := hr 3
    have h1 : HasSum (fun p : ℤ × ℤ => G.F (z - triPoint ℓ p)) 0 := by
      have h2 := G.poisson hℓ (r := 3) (D := C) (by norm_num) (fun y => by
        have := (h3 y).1; norm_num at this; exact this) (fun ξ hξ => ?_) z
      · rwa [hG0, mul_zero] at h2
      · have h4 := hG ξ
        rw [P.dual ξ hξ] at h4
        exact pow_eq_zero_iff two_ne_zero |>.mp (le_antisymm h4 (sq_nonneg _))
    have h2 : HasSum (fun p : {p : ℤ × ℤ // p ∉ S} => G.F (z - triPoint ℓ p.1))
        (-∑ s : S, G.F (z - triPoint ℓ s.1)) := by
      have h4 : Summable fun p : {p : ℤ × ℤ // p ∉ S} => G.F (z - triPoint ℓ p.1) :=
        h1.summable.subtype _
      have h5 := tsum_notMem h1.summable S
      rw [h1.tsum_eq, zero_sub] at h5
      rw [← h5]; exact h4.hasSum
    have h3 : HasSum (fun k => G.F (z - Sum.elim x (fun p : {p : ℤ × ℤ // p ∉ S} => triPoint ℓ p.1) k))
        (∑ i, G.F (z - x i) + -∑ s : S, G.F (z - triPoint ℓ s.1)) :=
      HasSum.sum (hasSum_fintype fun i => G.F (z - x i)) h2
    have h4 := (Equiv.ofInjective _ hx).symm.hasSum_iff.mpr h3
    have e : ∑ k, sgn S ι k * G.F (z - spt ℓ S x k) =
        ∑ i, G.F (z - x i) + -∑ s : S, G.F (z - triPoint ℓ s.1) := by
      simp only [Fintype.sum_sum_type, sgn, spt, sites, Sum.elim_inl, Sum.elim_inr, one_mul, neg_mul,
        Finset.sum_neg_distrib]
    change HasSum _ (∑ k, sgn S ι k * G.F (z - spt ℓ S x k))
    rw [e]
    refine h4.congr_fun fun p => ?_
    have := Equiv.apply_ofInjective_symm hx p
    simp only [Function.comp_apply]
    rw [this]
  · rw [P.dB_identity hn hm hℓ]
    exact add_le_add (P.pairs_le hℓ hx T hT) (P.K.quad_ge G hi hG _ _)

end SPair

end LJ.Low
