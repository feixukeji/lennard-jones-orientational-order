import LJLocal.VolGen
import LJLocal.Frozen
import LJLocal.Volume

/-!
# Lemma 9.2 for free and frozen boundary conditions

`free_volume_le`: `ν = 49`, spacing `a`.
`frozen_volume_le`: every spacing `ℓ = a t^{-1/6}`, `ν = 65`, or `ν = 49` if `Λ` is far from the
frozen points.
-/

open MeasureTheory Set Filter Topology
open scoped Real ENNReal Pointwise

namespace LJ.Local

open LJ

variable {N : ℕ}

/-! ### Squares of side `a/2` -/

lemma cellIdx_near {u v : Plane} (h : ‖u - v‖ ^ 2 ≤ 51 / 50 * aLJ ^ 2) :
    cellIdx (aLJ / 2) u - cellIdx (aLJ / 2) v ∈
      Finset.Icc (-3 : ℤ) 3 ×ˢ Finset.Icc (-3 : ℤ) 3 := by
  have ha := aLJ_pos
  have h1 : ‖u - v‖ ≤ 101 / 100 * aLJ := by
    refine le_of_sq_le_sq ?_ (by positivity)
    rw [mul_pow]; nlinarith [sq_nonneg aLJ]
  have key : ∀ l : Fin 2, -3 ≤ ⌊u l / (aLJ / 2)⌋ - ⌊v l / (aLJ / 2)⌋ ∧
      ⌊u l / (aLJ / 2)⌋ - ⌊v l / (aLJ / 2)⌋ ≤ 3 := by
    intro l
    have h2 := (PiLp.norm_apply_le (u - v) l).trans h1
    rw [Real.norm_eq_abs, PiLp.sub_apply] at h2
    obtain ⟨a1, a2⟩ := abs_le.mp h2
    have e1 : u l / (aLJ / 2) - v l / (aLJ / 2) ≤ 202 / 100 := by
      rw [← sub_div, div_le_iff₀ (by positivity)]; linarith
    have e2 : -(202 / 100) ≤ u l / (aLJ / 2) - v l / (aLJ / 2) := by
      rw [← sub_div, le_div_iff₀ (by positivity)]; linarith
    have f1 := Int.floor_le (u l / (aLJ / 2))
    have f2 := Int.lt_floor_add_one (u l / (aLJ / 2))
    have f3 := Int.floor_le (v l / (aLJ / 2))
    have f4 := Int.lt_floor_add_one (v l / (aLJ / 2))
    have g1 : ((⌊u l / (aLJ / 2)⌋ - ⌊v l / (aLJ / 2)⌋ : ℤ) : ℝ) < 4 := by push_cast; linarith
    have g2 : (-4 : ℝ) < ((⌊u l / (aLJ / 2)⌋ - ⌊v l / (aLJ / 2)⌋ : ℤ) : ℝ) := by
      push_cast; linarith
    have g3 : ⌊u l / (aLJ / 2)⌋ - ⌊v l / (aLJ / 2)⌋ < 4 := by exact_mod_cast g1
    have g4 : -4 < ⌊u l / (aLJ / 2)⌋ - ⌊v l / (aLJ / 2)⌋ := by exact_mod_cast g2
    omega
  rw [Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc]
  exact ⟨key 0, key 1⟩

/-- The centre of a square. -/
noncomputable def ctr (k : ℤ × ℤ) : Plane :=
  !₂[((k.1 : ℝ) + 1 / 2) * (aLJ / 2), ((k.2 : ℝ) + 1 / 2) * (aLJ / 2)]

lemma norm_sub_ctr {k : ℤ × ℤ} {z : Plane} (h : cellIdx (aLJ / 2) z = k) :
    ‖z - ctr k‖ ≤ 354 / 1000 * aLJ := by
  have ha := aLJ_pos
  have key : ∀ (t : ℝ) (m : ℤ), ⌊t / (aLJ / 2)⌋ = m →
      (t - ((m : ℝ) + 1 / 2) * (aLJ / 2)) ^ 2 ≤ (aLJ / 4) ^ 2 := by
    intro t m hm
    rw [Int.floor_eq_iff, le_div_iff₀ (by positivity), div_lt_iff₀ (by positivity)] at hm
    refine sq_le_sq' ?_ ?_ <;> linarith [hm.1, hm.2]
  have h0 := key _ _ (congrArg Prod.fst h)
  have h1 := key _ _ (congrArg Prod.snd h)
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [norm_sq_coord]
  have e0 : (z - ctr k) 0 = z 0 - ((k.1 : ℝ) + 1 / 2) * (aLJ / 2) := by simp [ctr]
  have e1 : (z - ctr k) 1 = z 1 - ((k.2 : ℝ) + 1 / 2) * (aLJ / 2) := by simp [ctr]
  rw [e0, e1]
  nlinarith [sq_nonneg aLJ]

lemma triPoint_a_injective : Function.Injective (triPoint aLJ) := by
  intro p q h
  by_contra hne
  have h1 := aLJ_le_norm_ev (sub_ne_zero.mpr hne)
  rw [ev_sub] at h1
  have h2 : ev p - ev q = 0 := sub_eq_zero.mpr h
  rw [h2, norm_zero] at h1
  exact absurd aLJ_pos (not_lt.mpr h1)

lemma triPoint_injective {ℓ : ℝ} (hℓ : 0 < ℓ) : Function.Injective (triPoint ℓ) := by
  intro p q h
  refine triPoint_a_injective ?_
  rw [← triPoint_scale (ℓ' := aLJ) hℓ, ← triPoint_scale (ℓ' := aLJ) hℓ, h]

/-- At most 16 sites are close to a square. -/
lemma sites_near (Z : Set (ℤ × ℤ)) (c : Plane) : ∃ T : Finset Plane, T.card ≤ 16 ∧
    ∀ v ∈ triPoint aLJ '' Z, ‖v - c‖ ≤ 1364 / 1000 * aLJ → v ∈ T := by
  have ha := aLJ_pos
  set X : Set Plane := {v | v ∈ triPoint aLJ '' Z ∧ ‖v - c‖ ≤ 1364 / 1000 * aLJ} with hX
  have h1 : ∀ T : Finset Plane, (T : Set Plane) ⊆ X → T.card ≤ 16 := by
    intro T hT
    have h2 := card_le_disc (ι := Plane) ha (r := 1364 / 1000 * aLJ) (by positivity) T id
      (fun u hu v hv huv => by
        obtain ⟨p, _, rfl⟩ := (hT hu).1
        obtain ⟨q, _, rfl⟩ := (hT hv).1
        have hpq : p - q ≠ 0 := fun e => huv (by rw [sub_eq_zero.mp e])
        have h3 := aLJ_le_norm_ev hpq
        rw [ev_sub] at h3; exact h3) c (fun v hv => (hT hv).2)
    have e : (1 + 2 * (1364 / 1000 * aLJ) / aLJ) ^ 2 ≤ (16 : ℝ) := by
      have : 2 * (1364 / 1000 * aLJ) / aLJ = 2 * (1364 / 1000) := by field_simp
      rw [this]; norm_num
    exact_mod_cast h2.trans e
  have hfin : X.Finite := by
    by_contra hinf
    obtain ⟨T, hT, hc⟩ := (show X.Infinite from hinf).exists_subset_card_eq 17
    have := h1 T hT
    omega
  exact ⟨hfin.toFinset, h1 _ (by simp), fun v h h' => hfin.mem_toFinset.mpr ⟨h, h'⟩⟩

/-! ### The setting without periods -/

open Classical in
/-- `VolSetup` for frozen points at the sites `Z` (`Z = ∅`: free configurations). -/
noncomputable def flatSetup (Z : Set (ℤ × ℤ)) (Λ : Set Plane) (M : Finset (ℤ × ℤ))
    (hM : ∀ z ∈ Λ, cellIdx (aLJ / 2) z ∈ M) (nF : ℕ)
    (hnF : nF = 16 ∨ ∀ z ∈ Λ, ∀ p ∈ Z, 51 / 50 * aLJ ^ 2 < ‖triPoint aLJ p - z‖ ^ 2)
    (δ : (Fin N → Plane) → ℝ) (hδ : Measurable δ) (ok : (Fin N → Plane) → Prop)
    (hok : volume {x | ¬ ok x} = 0)
    (v1 : ∀ x, ok x → ∀ L : OL N, Vd (fun p q => q ∈ Lab ⊥ (triPoint aLJ '' Z) ∧
      |sq (x p) (pos x q) - 1| ≤ 1 / 50) (fun _ _ => True) L →
        kap1 * (L.map fun e => (e.2.map fun q => (sq (x e.1) (pos x q) - 1) ^ 2).sum).sum ≤ δ x)
    (v2 : ∀ x, ok x → ((Finset.univ.filter fun i =>
      ¬ Hexagonal (1 / 50) (pts ⊥ (triPoint aLJ '' Z) x) (bL ⊥ (triPoint aLJ '' Z) i)).card : ℝ) ≤
        K1c * δ x) : VolSetup N where
  Γ := ⊥
  F := triPoint aLJ '' Z
  shiftF v hv γ hγ := by rw [AddSubgroup.mem_bot.mp hγ, sub_zero]; exact hv
  Λ := Λ
  δ := δ
  δ_meas := hδ
  ok := ok
  ok_ae := hok
  v1 x hx _ := v1 x hx
  v2 x hx _ := v2 x hx
  ex := 0
  ex_le := zero_le_one
  exits x _ _ H ν hν S hS hne := by
    obtain ⟨i, hi, hmax⟩ := S.exists_max_image (fun i => x i 1) hne
    obtain ⟨k, h1, h2⟩ := (hν i (hS hi)).two_up
    have key : ∀ k, pts ⊥ (triPoint aLJ '' Z) x (bL ⊥ (triPoint aLJ '' Z) i) 1 <
        pts ⊥ (triPoint aLJ '' Z) x (ν i k) 1 → ∀ j, (ν i k).1.1 = some j → j ∉ S := by
      intro k hk j hj hjS
      have h3 := hmax j hjS
      rw [pts_bL] at hk
      change x i 1 < pos x (ν i k).1 1 at hk
      rw [pos_of_some x hj, AddSubgroup.mem_bot.mp (off_mem (ν i k).2 hj), add_zero] at hk
      exact absurd h3 (not_le.mpr hk)
    rcases e1 : (ν i k).1.1 with _ | j
    · rcases e2 : (ν i (k + 1)).1.1 with _ | j
      · exact Or.inl ⟨i, hi, k, e1, e2⟩
      · exact Or.inr (Or.inl ⟨i, hi, k + 1, j, e2, key _ h2 j e2⟩)
    · exact Or.inr (Or.inl ⟨i, hi, k, j, e1, key _ h1 j e1⟩)
  M := M
  cell := cellIdx (aLJ / 2)
  cell_mem := hM
  cell_meas k := measurableSet_cellSet k
  cell_vol k := (volume_cellSet k).le.trans (ENNReal.ofReal_le_ofReal (le_of_eq (by ring)))
  cell_small z z' h := by
    have h1 := norm_sq_lt_of_cellIdx_eq (half_pos aLJ_pos) h
    have h2 : 0 < aLJ ^ 2 := pow_pos aLJ_pos 2
    nlinarith
  σ _ := 0
  cell_shift γ hγ z := by rw [AddSubgroup.mem_bot.mp hγ, add_zero, add_zero]
  cell_near _ _ h := cellIdx_near h
  nF := nF
  frozen_near k _ := by
    have ha := aLJ_pos
    rcases hnF with h | h
    · obtain ⟨T, h1, h2⟩ := sites_near Z (ctr k)
      refine ⟨T, by rw [h]; exact h1, fun z _ hzk v hv hd => h2 v hv ?_⟩
      have h3 := norm_sub_ctr hzk
      have h4 : ‖v - z‖ ≤ 101 / 100 * aLJ := by
        refine le_of_sq_le_sq ?_ (by positivity)
        rw [mul_pow]; nlinarith [sq_nonneg aLJ]
      have h5 := norm_sub_le_norm_sub_add_norm_sub v z (ctr k)
      linarith
    · refine ⟨∅, by simp, fun z hz _ v hv hd => ?_⟩
      obtain ⟨p, hp, rfl⟩ := hv
      exact absurd hd (not_le.mpr (h z hz p hp))

/-! ### (V1) and (V2) -/

lemma tsum_bot' (g : Plane → ℝ≥0∞) : ∑' γ : (⊥ : AddSubgroup Plane), g γ = g 0 :=
  tsum_eq_single (0 : (⊥ : AddSubgroup Plane)) fun b hb => absurd (Subsingleton.elim b 0) hb

lemma wf_neg (D : AuxData) (z : Plane) : wf D (-z) = wf D z := by
  unfold wf; rw [norm_neg, hf_neg]

lemma wf_quad (D : LocalData) (z : Plane) (h : |‖z‖ ^ 2 / aLJ ^ 2 - 1| ≤ 1 / 50) :
    kap1 * (‖z‖ ^ 2 / aLJ ^ 2 - 1) ^ 2 ≤ wf D.toAuxData z := by
  rw [wf_eq]; exact D.n2 _ h

lemma flat_v1 (D : LocalData) (Z : Set (ℤ × ℤ)) (x : Fin N → Plane) {δ : ℝ} (hδ : 0 ≤ δ)
    (htot : ∑ i, ∑ j ∈ Finset.univ.erase i, ENNReal.ofReal (wf D.toAuxData (x i - x j)) +
      2 * ∑ i, ∑' p : Z, ENNReal.ofReal (wf D.toAuxData (x i - triPoint aLJ p)) ≤
        ENNReal.ofReal (2 * δ)) {L : OL N}
    (hL : Vd (fun p q => q ∈ Lab ⊥ (triPoint aLJ '' Z) ∧ |sq (x p) (pos x q) - 1| ≤ 1 / 50)
      (fun _ _ => True) L) :
    kap1 * (L.map fun e => (e.2.map fun q => (sq (x e.1) (pos x q) - 1) ^ 2).sum).sum ≤ δ := by
  refine v1_of_total ⊥ (triPoint aLJ '' Z) (wf D.toAuxData) (wf_neg _) (wf_quad D) x hδ
    (le_trans (le_of_eq ?_) htot) hL
  refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_)
    (congrArg (2 * ·) (Finset.sum_congr rfl fun i _ => ?_))
  · rw [tsum_bot' fun γ => ENNReal.ofReal (wf D.toAuxData (x i - (x j + γ))), add_zero]
  · exact tsum_image (fun v => ENNReal.ofReal (wf D.toAuxData (x i - v)))
      triPoint_a_injective.injOn

/-! ### Free configurations -/

lemma bL_bijective : Function.Bijective (bL (N := N) ⊥ (triPoint aLJ '' (∅ : Set (ℤ × ℤ)))) := by
  constructor
  · intro i j h
    have h1 : bs i = bs j := congrArg Subtype.val h
    exact Option.some_injective _ (Prod.mk.inj h1).1
  · rintro ⟨q, ⟨j, h1, h2⟩ | ⟨_, h2⟩⟩
    · exact ⟨j, Subtype.ext (Prod.ext h1.symm (AddSubgroup.mem_bot.mp h2).symm)⟩
    · rw [Set.image_empty] at h2; exact absurd h2 (Set.notMem_empty _)

lemma free_total (D : LocalData) {x : Fin N → Plane} (hx : Function.Injective x) :
    ∑ i, ∑ j ∈ Finset.univ.erase i, ENNReal.ofReal (wf D.toAuxData (x i - x j)) +
      2 * ∑ i, ∑' p : (∅ : Set (ℤ × ℤ)), ENNReal.ofReal (wf D.toAuxData (x i - triPoint aLJ p)) ≤
        ENNReal.ofReal (2 * excess x) := by
  classical
  have h1 : ∀ i, ∑' p : (∅ : Set (ℤ × ℤ)),
      ENNReal.ofReal (wf D.toAuxData (x i - triPoint aLJ p)) = 0 := fun i => tsum_empty
  simp only [h1, Finset.sum_const_zero, mul_zero, add_zero]
  have h2 : ∀ i, ∑ j ∈ Finset.univ.erase i, ENNReal.ofReal (wf D.toAuxData (x i - x j)) =
      ENNReal.ofReal (phi D.toAuxData x i) := by
    intro i
    unfold phi
    rw [ENNReal.ofReal_sum_of_nonneg fun j hj =>
      term_nonneg D.toAuxData hx (Finset.ne_of_mem_erase hj).symm]
    rfl
  rw [Finset.sum_congr rfl fun i _ => h2 i,
    ← ENNReal.ofReal_sum_of_nonneg fun i _ => phi_nonneg D.toAuxData hx i]
  exact ENNReal.ofReal_le_ofReal (sum_phi_le D.toAuxData x)

/-- Lemma 9.2 for free configurations. -/
theorem free_volume_le {u : ℝ} (hu : 2e10 ≤ u) (Λ : Set Plane) (M : Finset (ℤ × ℤ))
    (hM : ∀ z ∈ Λ, cellIdx (aLJ / 2) z ∈ M) :
    ∫⁻ x in Set.univ.pi (fun _ : Fin N => Λ), ENNReal.ofReal (Real.exp (-u * excess x)) ≤
      ENNReal.ofReal ((M.card * (2 * 49 ^ 6 * (1.545 / (2 * u)))) ^ N) := by
  classical
  obtain ⟨D⟩ := exists_localData
  have h := (flatSetup (N := N) ∅ Λ M hM 0 (Or.inr fun _ _ _ hp => absurd hp (Set.notMem_empty _))
    excess (measurable_excess N) Function.Injective (volume_not_injective N)
    (fun x hx L hL => flat_v1 D ∅ x (excess_nonneg D.toAuxData hx) (free_total D hx) hL)
    (fun x hx => by
      refine le_trans (Nat.cast_le.mpr (Finset.card_le_card fun i hi => ?_))
        (card_nonhexagonal_le x hx)
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun hh => (Finset.mem_filter.mp hi).2 ?_⟩
      exact hh.map _ bL_bijective fun j k => by rw [pts_bL, pts_bL])).volume_le hu
  refine h.trans (ENNReal.ofReal_le_ofReal (le_of_eq ?_))
  change ((M.card : ℝ) * (2 * (49 + ((0 : ℕ) : ℝ)) ^ 6 * (1.545 / (2 * u)))) ^ N * _ ^ 0 = _
  rw [Nat.cast_zero, add_zero, pow_zero, mul_one]

/-! ### Frozen boundary conditions at spacing `a` -/

lemma measurable_tsum_real {X ι : Type*} [MeasurableSpace X] [Countable ι] {f : ι → X → ℝ}
    (hf : ∀ i, Measurable (f i)) (hs : ∀ x, Summable fun i => f i x) :
    Measurable fun x => ∑' i, f i x := by
  refine measurable_of_tendsto_metrizable' atTop
    (f := fun (S : Finset ι) (x : X) => ∑ i ∈ S, f i x)
    (fun S => Finset.measurable_sum _ fun i _ => hf i) ?_
  rw [tendsto_pi_nhds]
  exact fun x => (hs x).hasSum

lemma measurable_mainPair_v (D : AuxData) : Measurable ((mainPair D).v aLJ) := by
  have e : (mainPair D).v aLJ = fun z => V ‖z‖ := funext fun z => mainPair_v D z
  rw [e]; exact measurable_V.comp measurable_norm

lemma measurable_exc (D : AuxData) (S : Finset (ℤ × ℤ)) :
    Measurable fun x : Fin N → Plane => (mainPair D).exc aLJ S x := by
  have hv := measurable_mainPair_v D
  unfold FPair.exc HE
  refine (((Measurable.div_const ?_ _).add ?_).sub_const _).sub_const _
  · exact Finset.measurable_sum _ fun i _ => Finset.measurable_sum _ fun j _ =>
      hv.comp ((measurable_pi_apply i).sub (measurable_pi_apply j))
  · refine Finset.measurable_sum _ fun i _ => measurable_tsum_real
      (fun p => hv.comp ((measurable_pi_apply i).sub_const _)) fun x => ?_
    exact ((mainPair D).summable_v aLJ_pos (x i)).subtype _

lemma volume_not_frozen_inj {ℓ : ℝ} (hℓ : 0 < ℓ) (S : Finset (ℤ × ℤ)) :
    volume {x : Fin N → Plane | ¬ Function.Injective (withFrozen ℓ S x)} = 0 := by
  have h : {x : Fin N → Plane | ¬ Function.Injective (withFrozen ℓ S x)} ⊆
      {x | ¬ Function.Injective x} ∪
        ⋃ q : Fin N × {p : ℤ × ℤ // p ∉ S}, {x | x q.1 = triPoint ℓ q.2.1} := by
    intro x hx
    by_contra hcon
    rw [Set.mem_union, not_or, Set.mem_iUnion, not_exists] at hcon
    refine hx (Function.Injective.sumElim (not_not.mp hcon.1) (fun p q e => ?_) fun i p => ?_)
    · exact Subtype.ext (triPoint_injective hℓ e)
    · exact hcon.2 (i, p)
  refine measure_mono_null h (measure_union_null (volume_not_injective N)
    (measure_iUnion_null fun q => ?_))
  exact Measure.pi_hyperplane (fun _ : Fin N => (volume : Measure Plane)) q.1 _

section Frozen

variable {S : Finset (ℤ × ℤ)} {x : Fin N → Plane}

lemma frozen_total (D : LocalData) (hx : Function.Injective (allPts S x)) :
    ∑ i, ∑ j ∈ Finset.univ.erase i, ENNReal.ofReal (wf D.toAuxData (x i - x j)) +
      2 * ∑ i, ∑' p : {p : ℤ × ℤ | p ∉ S},
        ENNReal.ofReal (wf D.toAuxData (x i - triPoint aLJ p)) ≤
          ENNReal.ofReal (2 * (mainPair D.toAuxData).exc aLJ S x) := by
  classical
  have h0 := (mainPair D.toAuxData).Psi_nonneg aLJ_pos S x
  refine le_trans (le_of_eq ?_) (ENNReal.ofReal_le_ofReal
    (show 2 * (mainPair D.toAuxData).exc aLJ S x - (mainPair D.toAuxData).Psi aLJ S x ≤ _ by
      linarith))
  rw [← tsum_phiE D.toAuxData hx, tsum_sumType,
    Finset.sum_congr rfl fun i _ => phiE_mobile D.toAuxData hx i,
    tsum_congr (phiE_frozen D.toAuxData hx), Finset.sum_add_distrib,
    Summable.tsum_finsetSum fun _ _ => ENNReal.summable, two_mul, add_assoc]
  refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun i _ => ?_) rfl
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), if_pos rfl, ENNReal.ofReal_zero, zero_add]
  exact Finset.sum_congr rfl fun j hj => by rw [if_neg (Finset.ne_of_mem_erase hj)]

/-- The labels of all points. -/
noncomputable def eFr (S : Finset (ℤ × ℤ)) :
    Fin N ⊕ Fr S → (Lab ⊥ (triPoint aLJ '' {p | p ∉ S}) : Set (Lb N)) :=
  Sum.elim (bL ⊥ _) fun p => ⟨(none, triPoint aLJ p.1), Or.inr ⟨rfl, p.1, p.2, rfl⟩⟩

lemma pts_eFr (k : Fin N ⊕ Fr S) :
    pts ⊥ (triPoint aLJ '' {p | p ∉ S}) x (eFr S k) = allPts S x k := by
  rcases k with i | p
  · exact pts_bL
  · exact pos_none x _

lemma eFr_bijective (hx : Function.Injective (allPts S x)) :
    Function.Bijective (eFr (N := N) S) := by
  constructor
  · intro j k h
    refine hx ?_
    rw [← pts_eFr, ← pts_eFr, h]
  · rintro ⟨q, ⟨j, h1, h2⟩ | ⟨h1, p, h2, h3⟩⟩
    · exact ⟨Sum.inl j, Subtype.ext (Prod.ext h1.symm (AddSubgroup.mem_bot.mp h2).symm)⟩
    · exact ⟨Sum.inr ⟨p, h2⟩, Subtype.ext (Prod.ext h1.symm h3)⟩

open Classical in
lemma frozen_v2 (D : LocalData) (hx : Function.Injective (allPts S x)) :
    ((Finset.univ.filter fun i => ¬ Hexagonal (1 / 50) (pts ⊥ (triPoint aLJ '' {p | p ∉ S}) x)
      (bL ⊥ (triPoint aLJ '' {p | p ∉ S}) i)).card : ℝ) ≤
        K1c * (mainPair D.toAuxData).exc aLJ S x := by
  set sys := frozenSys D.toAuxData hx
  have h1 := cnt_nonhex sys
  obtain ⟨h2, h3⟩ := ncard_of_cnt _ hx (mul_nonneg (by norm_num) sys.excess_nonneg) h1
  have h4 : ((Finset.univ.filter fun i => ¬ Hexagonal (1 / 50)
      (pts ⊥ (triPoint aLJ '' {p | p ∉ S}) x) (bL ⊥ (triPoint aLJ '' {p | p ∉ S}) i)).map
        ⟨Sum.inl, Sum.inl_injective⟩ : Finset (Fin N ⊕ Fr S)).card ≤
      {k | ¬ Hexagonal (1 / 50) (allPts S x) k}.ncard := by
    rw [← Set.ncard_coe_finset]
    refine Set.ncard_le_ncard (fun k hk => ?_) h2
    obtain ⟨i, hi, rfl⟩ := Finset.mem_map.mp (Finset.mem_coe.mp hk)
    refine fun hh => (Finset.mem_filter.mp hi).2 ?_
    exact hh.map (eFr S) (eFr_bijective hx) fun j k => by rw [pts_eFr, pts_eFr]
  rw [Finset.card_map] at h4
  have h5 : K1c = 4.01e7 := by unfold K1c; norm_num
  rw [h5]
  exact (Nat.cast_le.mpr h4).trans h3

end Frozen

/-- Lemma 9.2 for frozen boundary conditions at spacing `a`. -/
theorem frozen_volume_le_a (D : LocalData) {u : ℝ} (hu : 2e10 ≤ u) (S : Finset (ℤ × ℤ))
    (Λ : Set Plane) (M : Finset (ℤ × ℤ)) (hM : ∀ z ∈ Λ, cellIdx (aLJ / 2) z ∈ M) (nF : ℕ)
    (hnF : nF = 16 ∨ ∀ z ∈ Λ, ∀ p ∉ S, 51 / 50 * aLJ ^ 2 < ‖triPoint aLJ p - z‖ ^ 2) :
    ∫⁻ x in Set.univ.pi (fun _ : Fin N => Λ),
        ENNReal.ofReal (Real.exp (-u * (mainPair D.toAuxData).exc aLJ S x)) ≤
      ENNReal.ofReal ((M.card * (2 * (49 + nF : ℝ) ^ 6 * (1.545 / (2 * u)))) ^ N) := by
  classical
  have h := (flatSetup (N := N) {p | p ∉ S} Λ M hM nF hnF
    (fun x => (mainPair D.toAuxData).exc aLJ S x) (measurable_exc D.toAuxData S)
    (fun x => Function.Injective (allPts S x)) (volume_not_frozen_inj aLJ_pos S)
    (fun x hx L hL => flat_v1 D _ x (frozenSys D.toAuxData hx).excess_nonneg (frozen_total D hx) hL)
    (fun x hx => frozen_v2 D hx)).volume_le hu
  refine h.trans (ENNReal.ofReal_le_ofReal (le_of_eq ?_))
  change ((M.card : ℝ) * (2 * (49 + (nF : ℝ)) ^ 6 * (1.545 / (2 * u)))) ^ N * _ ^ 0 = _
  rw [pow_zero, mul_one]

/-! ### Every spacing -/

/-- Scaling of an integral over a power of a set. -/
lemma lintegral_scale {c : ℝ} (hc : 0 < c) (Λ : Set Plane) (G : (Fin N → Plane) → ℝ≥0∞) :
    ∫⁻ x in Set.univ.pi (fun _ : Fin N => Λ), G (c • x) =
      ENNReal.ofReal ((c ^ 2)⁻¹ ^ N) *
        ∫⁻ y in Set.univ.pi (fun _ : Fin N => {z | c⁻¹ • z ∈ Λ}), G y := by
  set e : (Fin N → Plane) ≃ᵐ (Fin N → Plane) :=
    (Homeomorph.smul (Units.mk0 c hc.ne')).toMeasurableEquiv with he
  have hee : ∀ x, e x = c • x := fun x => rfl
  have hpre : e ⁻¹' (Set.univ.pi fun _ : Fin N => {z | c⁻¹ • z ∈ Λ}) =
      Set.univ.pi fun _ : Fin N => Λ := by
    ext x
    simp only [Set.mem_preimage, Set.mem_univ_pi, hee, Pi.smul_apply, Set.mem_setOf_eq,
      inv_smul_smul₀ hc.ne']
  have h1 := Measure.map_addHaar_smul (volume : Measure (Fin N → Plane)) hc.ne'
  have hfr : Module.finrank ℝ (Fin N → Plane) = 2 * N := by
    rw [Module.finrank_pi_fintype]; simp [mul_comm]
  have h2 : ∫⁻ y in Set.univ.pi (fun _ : Fin N => {z | c⁻¹ • z ∈ Λ}), G y
      ∂(Measure.map e volume) = ∫⁻ x in Set.univ.pi (fun _ : Fin N => Λ), G (c • x) := by
    rw [e.measurableEmbedding.restrict_map, e.measurableEmbedding.lintegral_map, hpre]
    rfl
  rw [← h2]
  have h3 : Measure.map e (volume : Measure (Fin N → Plane)) =
      ENNReal.ofReal ((c ^ 2)⁻¹ ^ N) • volume := by
    refine h1.trans ?_
    rw [hfr, abs_of_pos (by positivity), pow_mul, inv_pow]
  rw [h3, Measure.restrict_smul, lintegral_smul_measure, smul_eq_mul]


end LJ.Local
