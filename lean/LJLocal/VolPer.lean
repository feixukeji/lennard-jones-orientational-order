import LJLocal.VolGen
import LJLocal.TorusVolume

/-!
# Lemma 9.2 on the torus

`per_volume_le`: `∫ e^{-uδ} ≤ (4N · 2 · 49⁶ · 1.545/(2u))^N · 1.5 u^{3/2}`, with rhombi of side
`a/2` as cells.
-/

open MeasureTheory Set Filter Topology
open scoped Real ENNReal

namespace LJ.Local

open LJ

variable {N : ℕ} {b1 b2 : ℤ × ℤ}

/-! ### Rhombi of side `a/2` -/

lemma rc_ev (n : ℤ × ℤ) : rc (ev n) = (2 : ℤ) • n := by
  have h0 : rc 0 = 0 := by
    have e1 : co1 0 = 0 := by simp [co1]
    have e2 : co2 0 = 0 := by simp [co2]
    unfold rc; rw [e1, e2]; simp
  have h := rc_add_ev 0 n
  rwa [zero_add, h0, zero_add] at h

lemma rc_near' {u v : Plane} (h : ‖u - v‖ ^ 2 ≤ 51 / 50 * aLJ ^ 2) :
    rc u - rc v ∈ Finset.Icc (-3 : ℤ) 3 ×ˢ Finset.Icc (-3 : ℤ) 3 := by
  have ha := aLJ_pos
  rw [norm_sq_co, co1_sub, co2_sub, mul_comm (51 / 50 : ℝ)] at h
  have h2 := le_of_mul_le_mul_left h (by positivity : 0 < aLJ ^ 2)
  set p := co1 u - co1 v with hp
  set q := co2 u - co2 v with hq
  have key : ∀ s t : ℝ, (s - t) ^ 2 ≤ 34 / 25 → -3 ≤ ⌊2 * s⌋ - ⌊2 * t⌋ ∧ ⌊2 * s⌋ - ⌊2 * t⌋ ≤ 3 := by
    intro s t hst
    have h3 : |s - t| ≤ 117 / 100 := by
      refine (pow_le_pow_iff_left₀ (abs_nonneg _) (by norm_num) two_ne_zero).mp ?_
      rw [sq_abs]; refine hst.trans (by norm_num)
    have h4 := abs_le.mp h3
    have h5 := Int.floor_le (2 * s)
    have h6 := Int.lt_floor_add_one (2 * s)
    have h7 := Int.floor_le (2 * t)
    have h8 := Int.lt_floor_add_one (2 * t)
    have h9 : ((⌊2 * s⌋ - ⌊2 * t⌋ : ℤ) : ℝ) < 4 := by push_cast; linarith [h4.2]
    have h10 : (-4 : ℝ) < ((⌊2 * s⌋ - ⌊2 * t⌋ : ℤ) : ℝ) := by push_cast; linarith [h4.1]
    have h11 : ⌊2 * s⌋ - ⌊2 * t⌋ < 4 := by exact_mod_cast h9
    have h12 : -4 < ⌊2 * s⌋ - ⌊2 * t⌋ := by exact_mod_cast h10
    omega
  have s1 : p ^ 2 ≤ 34 / 25 := by nlinarith [sq_nonneg (p / 2 + q)]
  have s2 : q ^ 2 ≤ 34 / 25 := by nlinarith [sq_nonneg (q / 2 + p)]
  rw [Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc]
  exact ⟨key _ _ s1, key _ _ s2⟩

/-- The rhombi have area `√3 a²/8 ≤ a²/4`. -/
lemma volume_rc_le (k : ℤ × ℤ) : volume {z | rc z = k} ≤ ENNReal.ofReal (aLJ ^ 2 / 4) := by
  have ha := aLJ_pos
  have h3 : (0 : ℝ) < Real.sqrt 3 := by positivity
  have h32 : Real.sqrt 3 ≤ 2 := by
    rw [Real.sqrt_le_iff]; norm_num
  set c : ℝ := aLJ / 2 with hc
  set d : ℝ := aLJ * Real.sqrt 3 / 4 with hd
  have hc0 : 0 < c := by positivity
  have hd0 : 0 < d := by positivity
  set I : Set ℝ := Set.Ico ((k.1 : ℝ) * c) (((k.1 : ℝ) + 1) * c) with hI
  set J : Set ℝ := Set.Ico ((k.2 : ℝ) * d) (((k.2 : ℝ) + 1) * d) with hJ
  set R : Set (ℝ × ℝ) := {q | q.2 ∈ J ∧ q.1 - q.2 / Real.sqrt 3 ∈ I} with hR
  have hRm : MeasurableSet R :=
    (measurable_snd measurableSet_Ico).inter
      ((measurable_fst.sub (measurable_snd.div_const _)) measurableSet_Ico)
  have e : {z : Plane | rc z = k} = (fun z : Plane => (z 0, z 1)) ⁻¹' R := by
    ext z
    have key : ∀ (t s : ℝ) (m : ℤ), 0 < s → (⌊t / s⌋ = m ↔
        t ∈ Set.Ico ((m : ℝ) * s) (((m : ℝ) + 1) * s)) := by
      intro t s m hs
      rw [Int.floor_eq_iff, Set.mem_Ico, le_div_iff₀ hs, div_lt_iff₀ hs]
    have e1 : 2 * co1 z = (z 0 - z 1 / Real.sqrt 3) / c := by
      unfold co1; rw [hc]; field_simp
    have e2 : 2 * co2 z = z 1 / d := by
      unfold co2; rw [hd]; field_simp; ring
    change rc z = k ↔ (z 0, z 1) ∈ R
    rw [rc, Prod.ext_iff, e1, e2]
    exact (and_congr (key _ _ _ hc0) (key _ _ _ hd0)).trans and_comm
  rw [e, coord_measurePreserving.measure_preimage hRm.nullMeasurableSet, Measure.volume_eq_prod,
    Measure.prod_apply_symm hRm]
  have hin : ∀ t : ℝ, volume ((fun s : ℝ => (s, t)) ⁻¹' R) ≤
      J.indicator (fun _ => ENNReal.ofReal c) t := by
    intro t
    by_cases ht : t ∈ J
    · rw [Set.indicator_of_mem ht]
      have e3 : (fun s : ℝ => (s, t)) ⁻¹' R = (fun s => s + -(t / Real.sqrt 3)) ⁻¹' I := by
        ext s
        simp only [hR, Set.mem_preimage, Set.mem_setOf_eq, ht, true_and, sub_eq_add_neg]
      rw [e3, measure_preimage_add_right, hI, Real.volume_Ico]
      exact ENNReal.ofReal_le_ofReal (le_of_eq (by ring))
    · have e3 : (fun s : ℝ => (s, t)) ⁻¹' R = ∅ := by
        ext s
        simp only [hR, Set.mem_preimage, Set.mem_setOf_eq, ht, false_and, Set.mem_empty_iff_false]
      rw [e3, measure_empty]; exact zero_le
  refine (lintegral_mono hin).trans ?_
  rw [lintegral_indicator measurableSet_Ico, setLIntegral_const, Real.volume_Ico,
    ← ENNReal.ofReal_mul hc0.le]
  refine ENNReal.ofReal_le_ofReal ?_
  have e4 : c * (((k.2 : ℝ) + 1) * d - (k.2 : ℝ) * d) = aLJ ^ 2 * (Real.sqrt 3 / 8) := by
    rw [hc, hd]; ring
  rw [e4, div_eq_mul_inv]
  exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)

open Classical in
/-- The `4N` rhombi of side `a/2` making up the fundamental domain. -/
noncomputable def perM (reps : Fin N → ℤ × ℤ) : Finset (ℤ × ℤ) :=
  ((Finset.univ : Finset (Fin N)) ×ˢ (Finset.Icc (-1 : ℤ) 0 ×ˢ Finset.Icc (-1 : ℤ) 0)).image
    fun q => (2 : ℤ) • reps q.1 + q.2

lemma perM_card (reps : Fin N → ℤ × ℤ) : (perM reps).card ≤ 4 * N := by
  classical
  refine Finset.card_image_le.trans (le_of_eq ?_)
  rw [Finset.card_product, Finset.card_product, Int.card_Icc, Finset.card_univ, Fintype.card_fin]
  norm_num [mul_comm]

lemma mem_perM {reps : Fin N → ℤ × ℤ} {z : Plane} (hz : z ∈ repDom reps) : rc z ∈ perM reps := by
  classical
  obtain ⟨i, h1, h2⟩ := hz
  have key : ∀ t : ℝ, t ∈ Set.Ico (-(1 / 2) : ℝ) (1 / 2) → ⌊2 * t⌋ ∈ Finset.Icc (-1 : ℤ) 0 := by
    intro t ht
    rw [Finset.mem_Icc]
    constructor
    · rw [Int.le_floor]; push_cast; linarith [ht.1]
    · have : ⌊2 * t⌋ < 1 := by rw [Int.floor_lt]; push_cast; linarith [ht.2]
      omega
  refine Finset.mem_image.mpr ⟨(i, rc (z - ev (reps i))), Finset.mem_product.mpr
    ⟨Finset.mem_univ _, Finset.mem_product.mpr ⟨key _ h1, key _ h2⟩⟩, ?_⟩
  have h3 := rc_add_ev (z - ev (reps i)) (reps i)
  rw [sub_add_cancel] at h3
  rw [h3, add_comm]

/-! ### Labels -/

/-- The period lattice. -/
noncomputable def perGrp (b1 b2 : ℤ × ℤ) : AddSubgroup Plane :=
  (AddMonoidHom.mk' (lv b1 b2) (lv_add b1 b2)).range

lemma lv_mem (s : ℤ × ℤ) : lv b1 b2 s ∈ perGrp b1 b2 := ⟨s, rfl⟩

lemma lv_injective (hdet : b1.1 * b2.2 - b1.2 * b2.1 ≠ 0) : Function.Injective (lv b1 b2) := by
  intro s t h
  refine perShift_injective hdet ?_
  by_contra hne
  have h1 := aLJ_le_norm_ev (sub_ne_zero.mpr hne)
  have h2 : ev (perShift b1 b2 s) - ev (perShift b1 b2 t) = 0 := sub_eq_zero.mpr h
  rw [ev_sub, h2, norm_zero] at h1
  exact absurd aLJ_pos (not_lt.mpr h1)

/-- The labels of all points of the periodic configuration. -/
noncomputable def ePer (b1 b2 : ℤ × ℤ) (q : Fin N × (ℤ × ℤ)) :
    (Lab (perGrp b1 b2) ∅ : Set (Lb N)) :=
  ⟨(some q.1, lv b1 b2 q.2), Or.inl ⟨q.1, rfl, lv_mem _⟩⟩

lemma pts_ePer (x : Fin N → Plane) (q : Fin N × (ℤ × ℤ)) :
    pts (perGrp b1 b2) ∅ x (ePer b1 b2 q) = lifted b1 b2 x q := rfl

lemma ePer_bijective (hdet : b1.1 * b2.2 - b1.2 * b2.1 ≠ 0) :
    Function.Bijective (ePer (N := N) b1 b2) := by
  constructor
  · intro p q h
    have h1 := Prod.mk.inj (congrArg Subtype.val h)
    exact Prod.ext (Option.some_injective _ h1.1) (lv_injective hdet h1.2)
  · rintro ⟨q, ⟨j, h1, s, h2⟩ | ⟨_, h2⟩⟩
    · exact ⟨(j, s), Subtype.ext (Prod.ext h1.symm h2)⟩
    · exact absurd h2 (Set.notMem_empty _)

lemma ePer_zero (i : Fin N) : ePer b1 b2 (i, 0) = bL (perGrp b1 b2) ∅ i :=
  Subtype.ext (Prod.ext rfl (lv_zero b1 b2))

/-! ### (V1) and (V2) -/

lemma wf_neg' (D : AuxData) (z : Plane) : wf D (-z) = wf D z := by
  unfold wf; rw [norm_neg, hf_neg]

/-- `pair_le_perExcess` for all labels at once. -/
lemma per_total (D : AuxData) (hdet : b1.1 * b2.2 - b1.2 * b2.1 ≠ 0) (x : Fin N → Plane)
    (hx : Function.Injective (lifted b1 b2 x)) :
    ∑ i, ∑ j ∈ Finset.univ.erase i, ∑' γ : perGrp b1 b2, ENNReal.ofReal (wf D (x i - (x j + γ))) +
      2 * ∑ i, ∑' v : (∅ : Set Plane), ENNReal.ofReal (wf D (x i - v)) ≤
        ENNReal.ofReal (2 * perExcess b1 b2 x) := by
  classical
  have h0 : ∀ i, ∑' v : (∅ : Set Plane), ENNReal.ofReal (wf D (x i - v)) = 0 := fun i => tsum_empty
  simp only [h0, Finset.sum_const_zero, mul_zero, add_zero]
  set g : Fin N → Fin N × (ℤ × ℤ) → ℝ := fun i q => if q = (i, 0) then 0 else
    V ‖x i - lifted b1 b2 x q‖ - hf D (x i - lifted b1 b2 x q) with hg
  have hg0 : ∀ i q, 0 ≤ g i q := by
    intro i q
    simp only [hg]
    split
    · exact le_rfl
    rename_i h
    refine sub_nonneg.mpr (hf_le D (sub_ne_zero.mpr fun e => h (hx ?_)))
    rw [← e, lifted_zero]
  have h1 : ∀ i j, ∑' γ : perGrp b1 b2, ENNReal.ofReal (wf D (x i - (x j + γ))) =
      ∑' s : ℤ × ℤ, ENNReal.ofReal (wf D (x i - lifted b1 b2 x (j, s))) := by
    intro i j
    exact tsum_range (fun v => ENNReal.ofReal (wf D (x i - (x j + v)))) (lv_injective hdet)
  have h2 : ∀ i, ∑ j ∈ Finset.univ.erase i, ∑' γ : perGrp b1 b2,
      ENNReal.ofReal (wf D (x i - (x j + γ))) ≤ ∑' q, ENNReal.ofReal (g i q) := by
    intro i
    rw [ENNReal.tsum_prod', tsum_fintype]
    refine le_trans (Finset.sum_le_sum fun j hj => ?_)
      (Finset.sum_le_sum_of_subset (Finset.erase_subset i Finset.univ))
    rw [h1]
    refine ENNReal.tsum_le_tsum fun s => le_of_eq ?_
    simp only [hg]
    rw [if_neg fun e => Finset.ne_of_mem_erase hj (Prod.mk.inj e).1]
    rfl
  refine (Finset.sum_le_sum fun i _ => h2 i).trans ?_
  rw [← Summable.tsum_finsetSum fun _ _ => ENNReal.summable, ENNReal.tsum_eq_iSup_sum]
  refine iSup_le fun T => ?_
  rw [Finset.sum_comm]
  have h3 : ∀ i, ∑ q ∈ T, ENNReal.ofReal (g i q) = ENNReal.ofReal (∑ q ∈ T, g i q) := fun i =>
    (ENNReal.ofReal_sum_of_nonneg fun q _ => hg0 i q).symm
  rw [Finset.sum_congr rfl fun i _ => h3 i,
    ← ENNReal.ofReal_sum_of_nonneg fun i _ => Finset.sum_nonneg fun q _ => hg0 i q]
  exact ENNReal.ofReal_le_ofReal (pair_le_perExcess D hdet x hx T)

lemma perExcess_nonneg (D : AuxData) (hdet : b1.1 * b2.2 - b1.2 * b2.1 ≠ 0) (x : Fin N → Plane)
    (hx : Function.Injective (lifted b1 b2 x)) : 0 ≤ perExcess b1 b2 x := by
  have := pair_le_perExcess D hdet x hx ∅
  simp only [Finset.sum_empty, Finset.sum_const_zero] at this
  linarith

open Classical in
/-- Lemma 7.4 for periodic configurations. -/
theorem nonhexagonal_per_le (hdet : b1.1 * b2.2 - b1.2 * b2.1 ≠ 0) (x : Fin N → Plane)
    (hx : Function.Injective (lifted b1 b2 x)) :
    ((Finset.univ.filter fun i => ¬ Hexagonal (1 / 50) (lifted b1 b2 x) (i, 0)).card : ℝ) ≤
      4.01e7 * perExcess b1 b2 x := by
  obtain ⟨K2, hK2⟩ := block_excess_le hdet x hx
  obtain ⟨k, hk⟩ := near_in_block hdet x (13 / 10 * aLJ)
  set A := Finset.univ.filter fun i => ¬ Hexagonal (1 / 50) (lifted b1 b2 x) (i, 0) with hA
  refine le_of_block_bound (K := K2) k (by norm_num) (fun m hm => ?_)
  set y := blockConf b1 b2 x m with hy
  set Bm := Finset.univ.filter fun l => ¬ Hexagonal (1 / 50) y l with hBm
  have h1 : A.card * (m - 2 * k) ^ 2 ≤ Bm.card := by
    refine deep_count m k hm A Bm (fun i hi s hs l hl => ?_) (fun i s hs => deep_surj m k i s hs)
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun hex => (Finset.mem_filter.mp hi).2 ?_⟩
    obtain ⟨ν, h⟩ := hex
    have h2 : HexAt (1 / 50) (lifted b1 b2 x) (i, s) fun p => blockEmb m (blockEquiv N m (ν p)) := by
      refine ⟨fun p e => h.ne p ?_, fun j hj hd => ?_, fun p => ?_, fun p => h.side p, fun p => ?_⟩
      · rw [← hl] at e
        exact (blockEquiv N m).injective (blockEmb_injective m e)
      · obtain ⟨l', hl'⟩ := hk m i s hs j hd
        have hne : l' ≠ l := fun e => hj (by rw [← hl', e, hl])
        have hd' : ‖y l' - y l‖ ≤ 13 / 10 * aLJ := by
          change ‖lifted b1 b2 x (blockEmb m (blockEquiv N m l')) -
            lifted b1 b2 x (blockEmb m (blockEquiv N m l))‖ ≤ _
          rw [hl', hl]; exact hd
        obtain ⟨p, e⟩ := h.cover l' hne hd'
        exact ⟨p, by rw [e, hl']⟩
      · rw [← hl]; exact h.len p
      · rw [← hl]; exact h.ccw p
    have h3 := (show Hexagonal (1 / 50) (lifted b1 b2 x) (i, s) from ⟨_, h2⟩).map
      (y' := lifted b1 b2 x) (tr (-s)) (tr (-s)).bijective fun p q => by
        rw [lifted_tr, lifted_tr, add_sub_add_right_eq_sub]
    rwa [tr_apply, add_neg_cancel] at h3
  have h2 := card_nonhexagonal_le y (blockConf_injective hx m)
  have h3 : (A.card : ℝ) * ((m : ℝ) - 2 * k) ^ 2 ≤ Bm.card := by
    have : ((A.card * (m - 2 * k) ^ 2 : ℕ) : ℝ) ≤ Bm.card := by exact_mod_cast h1
    rwa [Nat.cast_mul, Nat.cast_pow, Nat.cast_sub hm, Nat.cast_mul, Nat.cast_two] at this
  exact h3.trans (h2.trans (mul_le_mul_of_nonneg_left (hK2 m) (by norm_num)))

/-! ### A component without exit is everything -/

/-- A neighbour of a hexagonal point `y i` is closer to a point `z` with `‖z - y i‖ ≥ 0.98 a`. -/
lemma HexAt.closer {κ : Type*} {y : κ → Plane} {i : κ} {ν : Fin 6 → κ}
    (h : HexAt (1 / 50) y i ν) {z : Plane} (hz : 49 / 50 * aLJ ^ 2 ≤ ‖z - y i‖ ^ 2) :
    ∃ k, ‖z - y (ν k)‖ < ‖z - y i‖ := by
  have ha := aLJ_pos
  set d := ‖z - y i‖ with hd
  have hd1 : 98 / 100 * aLJ ≤ d := by
    refine le_of_sq_le_sq ?_ (norm_nonneg _)
    rw [mul_pow]; nlinarith [sq_nonneg aLJ]
  have hd0 : 0 < d := lt_of_lt_of_le (by positivity) hd1
  set v : Plane := d⁻¹ • (z - y i) with hv
  have hvn : ‖v‖ = 1 := by
    rw [hv, norm_smul, norm_inv, Real.norm_eq_abs, abs_of_pos hd0, ← hd, inv_mul_cancel₀ hd0.ne']
  obtain ⟨Q, hQ⟩ := h.near_frame
  obtain ⟨p, hp, hin⟩ := exists_shell_inner (v := Q.symm v) (by rw [Q.symm.norm_map, hvn])
  obtain ⟨k, rfl⟩ := eu_surj p hp
  have hin' : Real.sqrt 3 / 2 * aLJ ≤ inner ℝ (Q (ev (eu k))) v := by
    have := Q.inner_map_map (ev (eu k)) (Q.symm v)
    rw [Q.apply_symm_apply] at this
    rw [this]; exact hin
  set w := y (ν k) - y i with hw
  have h1 : inner ℝ (Q (ev (eu k))) v - 1 / 12 * aLJ ≤ inner ℝ w v := by
    have h2 := abs_real_inner_le_norm (w - Q (ev (eu k))) v
    rw [hvn, mul_one, inner_sub_left] at h2
    linarith [(abs_le.mp (h2.trans (hQ k))).1]
  have h3 : (173 : ℝ) / 100 ≤ Real.sqrt 3 := Real.le_sqrt_of_sq_le (by norm_num)
  have h6 : 781 / 1000 * aLJ ≤ inner ℝ w v := by
    have := mul_le_mul_of_nonneg_right h3 ha.le
    linarith
  have hnorm := pow_le_pow_left₀ (norm_nonneg _) (h.norm_le le_rfl k) 2
  rw [← hw, mul_pow] at hnorm
  refine ⟨k, ?_⟩
  refine lt_of_pow_lt_pow_left₀ 2 hd0.le ?_
  have e : z - y (ν k) = (z - y i) - w := by rw [hw]; abel
  have e2 : inner ℝ (z - y i) w = d * inner ℝ w v := by
    rw [hv, real_inner_smul_right, real_inner_comm, ← mul_assoc, mul_inv_cancel₀ hd0.ne', one_mul]
  rw [e, norm_sub_sq_real, e2, ← hd]
  have h7 : 98 / 100 * aLJ * (781 / 1000 * aLJ) ≤ d * inner ℝ w v :=
    mul_le_mul hd1 h6 (by positivity) hd0.le
  have : 0 < aLJ ^ 2 := by positivity
  nlinarith

/-- Among finitely many particles and all periods a smallest distance is attained. -/
lemma exists_closest (hdet : b1.1 * b2.2 - b1.2 * b2.1 ≠ 0) (x : Fin N → Plane)
    (S : Finset (Fin N)) (hS : S.Nonempty) (j0 : Fin N) (hj0 : j0 ∉ S) :
    ∃ i ∈ S, ∃ j ∉ S, ∃ s, ∀ i' ∈ S, ∀ j' ∉ S, ∀ s',
      ‖lifted b1 b2 x (j, s) - x i‖ ≤ ‖lifted b1 b2 x (j', s') - x i'‖ := by
  obtain ⟨K, hK, hsb⟩ := shift_bound hdet
  obtain ⟨i0, hi0⟩ := hS
  set P : Set (Fin N × Fin N × (ℤ × ℤ)) := {p | p.1 ∈ S ∧ p.2.1 ∉ S} with hP
  set f : Fin N × Fin N × (ℤ × ℤ) → ℝ := fun p => ‖lifted b1 b2 x p.2 - x p.1‖ with hf
  set r := f (i0, j0, 0) with hr
  set D : ℝ := ∑ i, ∑ j, ‖x i - x j‖ with hD
  have hDij : ∀ i j, ‖x i - x j‖ ≤ D := by
    intro i j
    have h1 := Finset.single_le_sum (f := fun j => ‖x i - x j‖) (fun _ _ => norm_nonneg _)
      (Finset.mem_univ j)
    have h2 := Finset.single_le_sum (f := fun i => ∑ j, ‖x i - x j‖)
      (fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _) (Finset.mem_univ i)
    exact h1.trans h2
  set X : Set (Fin N × Fin N × (ℤ × ℤ)) := {p | p ∈ P ∧ f p ≤ r} with hX
  have hfin : X.Finite := by
    set B : ℤ := ⌈K * (r + D) ^ 2⌉ with hB
    refine Set.Finite.subset (Set.finite_univ.prod (Set.finite_univ.prod
      ((Set.finite_Icc (-B) B).prod (Set.finite_Icc (-B) B)))) fun p hp => ?_
    refine ⟨Set.mem_univ _, Set.mem_univ _, ?_⟩
    have h1 : ‖lv b1 b2 p.2.2‖ ≤ r + D := by
      have e : lv b1 b2 p.2.2 = (lifted b1 b2 x p.2 - x p.1) - (x p.2.1 - x p.1) := by
        rw [lifted_eq]; abel
      rw [e]
      exact (norm_sub_le _ _).trans (add_le_add hp.2 (hDij _ _))
    have h3 := (hsb p.2.2).trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (norm_nonneg _) h1 2) hK.le)
    have key : ∀ z : ℤ, (z : ℝ) ^ 2 ≤ K * (r + D) ^ 2 → z ∈ Set.Icc (-B) B := by
      intro z hz
      have h4 : |(z : ℝ)| ≤ (z : ℝ) ^ 2 := by
        rcases eq_or_ne z 0 with h | h
        · simp [h]
        have h5 : (1 : ℝ) ≤ |(z : ℝ)| := by exact_mod_cast Int.one_le_abs h
        rw [← sq_abs]; exact le_self_pow₀ h5 two_ne_zero
      have h6 := h4.trans (hz.trans (Int.le_ceil _))
      have h7 : |z| ≤ B := by exact_mod_cast h6
      exact abs_le.mp h7
    exact ⟨key _ (by linarith [sq_nonneg (p.2.2.2 : ℝ)]),
      key _ (by linarith [sq_nonneg (p.2.2.1 : ℝ)])⟩
  have hne : hfin.toFinset.Nonempty :=
    ⟨(i0, j0, 0), hfin.mem_toFinset.mpr ⟨⟨hi0, hj0⟩, le_rfl⟩⟩
  obtain ⟨p, hp, hmin⟩ := hfin.toFinset.exists_min_image f hne
  obtain ⟨⟨h1, h2⟩, h3⟩ := hfin.mem_toFinset.mp hp
  refine ⟨p.1, h1, p.2.1, h2, p.2.2, fun i' hi' j' hj' s' => ?_⟩
  change f p ≤ f (i', j', s')
  by_cases hle : f (i', j', s') ≤ r
  · exact hmin _ (hfin.mem_toFinset.mpr ⟨⟨hi', hj'⟩, hle⟩)
  · exact h3.trans (not_le.mp hle).le

lemma per_exits (hdet : b1.1 * b2.2 - b1.2 * b2.1 ≠ 0) (x : Fin N → Plane)
    (H : Finset (Fin N)) (ν : Fin N → Fin 6 → (Lab (perGrp b1 b2) ∅ : Set (Lb N)))
    (hν : ∀ i ∈ H, HexAt (1 / 50) (pts (perGrp b1 b2) ∅ x) (bL (perGrp b1 b2) ∅ i) (ν i))
    (S : Finset (Fin N)) (hS : S ⊆ H) (hne : S.Nonempty) :
    (∃ i ∈ S, ∃ k j, (ν i k).1.1 = some j ∧ j ∉ S) ∨ S = Finset.univ := by
  by_contra hcon
  rw [not_or] at hcon
  obtain ⟨hclosed, huniv⟩ := hcon
  push Not at hclosed
  obtain ⟨j0, hj0⟩ : ∃ j0, j0 ∉ S := by
    by_contra h
    push Not at h
    exact huniv (Finset.eq_univ_of_forall h)
  obtain ⟨i, hi, j, hj, s, hmin⟩ := exists_closest hdet x S hne j0 hj0
  have hij : i ≠ j := fun e => hj (e ▸ hi)
  set z := lifted b1 b2 x (j, s) with hz
  have hhex := hν i (hS hi)
  have hsep : 49 / 50 * aLJ ^ 2 ≤ ‖z - pts (perGrp b1 b2) ∅ x (bL (perGrp b1 b2) ∅ i)‖ ^ 2 := by
    rw [← pts_ePer (b1 := b1) (b2 := b2)] at hz
    rw [hz]
    refine hhex.le_dist le_rfl fun e => hij ?_
    exact (Option.some_injective _ (Prod.mk.inj (congrArg Subtype.val e)).1).symm
  obtain ⟨k, hk⟩ := hhex.closer hsep
  rw [pts_bL] at hk
  rcases (ν i k).2 with ⟨j', h1, t, h2⟩ | ⟨_, h2⟩
  · have hj' : j' ∈ S := hclosed i hi k j' h1
    have h3 := hmin j' hj' j hj (s - t)
    refine absurd h3 (not_le.mpr (lt_of_eq_of_lt ?_ hk))
    change _ = ‖z - pos x (ν i k).1‖
    have h2' : lv b1 b2 t = (ν i k).1.2 := h2
    rw [pos_of_some x h1, ← h2', hz, lifted_eq, lifted_eq, lv_sub]
    congr 1; abel
  · exact absurd h2 (Set.notMem_empty _)

/-! ### The volume lemma -/

open Classical in
/-- `VolSetup` on the torus. -/
noncomputable def perSetup (D : LocalData) (hdet : b1.1 * b2.2 - b1.2 * b2.1 ≠ 0)
    (reps : Fin N → ℤ × ℤ) : VolSetup N where
  Γ := perGrp b1 b2
  F := ∅
  shiftF v hv := absurd hv (Set.notMem_empty _)
  Λ := repDom reps
  δ x := perExcess b1 b2 x
  δ_meas := measurable_perExcess hdet
  ok x := Function.Injective (lifted b1 b2 x)
  ok_ae := volume_not_incongruent hdet
  v1 x hx _ L hL := v1_of_total (perGrp b1 b2) ∅ (wf D.toAuxData) (wf_neg' _)
    (fun z h => by rw [wf_eq]; exact D.n2 _ h) x (perExcess_nonneg D.toAuxData hdet x hx)
    (per_total D.toAuxData hdet x hx) hL
  v2 x hx _ := by
    have h5 : K1c = 4.01e7 := by unfold K1c; norm_num
    rw [h5]
    refine le_trans (Nat.cast_le.mpr (Finset.card_le_card fun i hi => ?_))
      (nonhexagonal_per_le hdet x hx)
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun hh => (Finset.mem_filter.mp hi).2 ?_⟩
    rw [← ePer_zero]
    exact hh.map (ePer b1 b2) (ePer_bijective hdet) fun j k => by rw [pts_ePer, pts_ePer]
  ex := 1
  ex_le := le_rfl
  exits x _ _ H ν hν S hS hne := by
    rcases per_exits hdet x H ν hν S hS hne with h | h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr ⟨h, le_rfl⟩)
  M := perM reps
  cell := rc
  cell_mem _ hz := mem_perM hz
  cell_meas k := measurable_rc (measurableSet_singleton k)
  cell_vol := volume_rc_le
  cell_small z z' h := by
    have h1 := norm_sq_lt_of_rc h
    have h2 : 0 < aLJ ^ 2 := pow_pos aLJ_pos 2
    linarith
  σ γ := rc γ
  cell_shift γ hγ z := by
    obtain ⟨s, rfl⟩ := hγ
    change rc (z + ev (perShift b1 b2 s)) = rc z + rc (ev (perShift b1 b2 s))
    rw [rc_add_ev, rc_ev]
  cell_near _ _ h := rc_near' h
  nF := 0
  frozen_near _ _ := ⟨∅, by simp, fun _ _ _ v hv => absurd hv (Set.notMem_empty _)⟩

/-- Lemma 9.2 on the torus. -/
theorem per_volume_le {u : ℝ} (hu : 2e10 ≤ u) (hdet : b1.1 * b2.2 - b1.2 * b2.1 ≠ 0)
    (reps : Fin N → ℤ × ℤ) :
    ∫⁻ x in Set.univ.pi (fun _ : Fin N => repDom reps),
        ENNReal.ofReal (Real.exp (-u * perExcess b1 b2 x)) ≤
      ENNReal.ofReal ((4 * N * (2 * 49 ^ 6 * (1.545 / (2 * u)))) ^ N *
        (1.5 * u ^ (3 / 2 : ℝ))) := by
  obtain ⟨D⟩ := exists_localData
  have hu0 : 0 < u := by norm_num at hu; linarith
  refine ((perSetup D hdet reps).volume_le hu).trans (ENNReal.ofReal_le_ofReal ?_)
  change (((perM reps).card : ℝ) * (2 * (49 + ((0 : ℕ) : ℝ)) ^ 6 * (1.545 / (2 * u)))) ^ N *
    (1.5 * u ^ (3 / 2 : ℝ)) ^ 1 ≤ _
  rw [Nat.cast_zero, add_zero, pow_one]
  refine mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) ?_ N) (by positivity)
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast perM_card reps) (by positivity)

end LJ.Local
