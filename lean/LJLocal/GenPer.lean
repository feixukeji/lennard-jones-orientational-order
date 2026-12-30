import LJLocal.GenUpper
import LJLocal.RegularLat
import Mathlib.Algebra.Module.ZLattice.Summable

/-!
# Periodic configurations, for all exponents

Large blocks of a periodic configuration have excess `m² n (𝓔 - e) + o(m²)`.  Hence `𝓔 ≥ e`; in the
case of equality the local theorem shows that every point is regular at all scales, so the
configuration is a lattice.
-/

open Filter Topology MeasureTheory

namespace LJ.Gen

open LJ
open OAI.SharpPlanar (hexNat)

section

variable (C : PeriodicConfig)

/-- Period vectors. -/
noncomputable def pv (s : ℤ × ℤ) : Plane := (s.1 : ℝ) • C.basis 0 + (s.2 : ℝ) • C.basis 1

lemma pv_add (s t : ℤ × ℤ) : pv C (s + t) = pv C s + pv C t := by
  unfold pv; rw [Prod.fst_add, Prod.snd_add]; push_cast; module

lemma pv_sub (s t : ℤ × ℤ) : pv C (s - t) = pv C s - pv C t := by
  unfold pv; rw [Prod.fst_sub, Prod.snd_sub]; push_cast; module

lemma pv_zero : pv C 0 = 0 := by simp [pv]

lemma pv_eq_lvec (s : ℤ × ℤ) : pv C s = lvec C.basis ![s.1, s.2] := by
  unfold pv lvec; rw [Fin.sum_univ_two]; rfl

lemma mem_lattice_pv (x : Plane) : x ∈ C.lattice ↔ ∃ s, pv C s = x := by
  rw [mem_lattice_iff]
  constructor
  · rintro ⟨n, rfl⟩
    refine ⟨(n 0, n 1), ?_⟩
    rw [pv_eq_lvec]; congr 1; funext i; fin_cases i <;> rfl
  · rintro ⟨s, rfl⟩; exact ⟨_, (pv_eq_lvec C s).symm⟩

lemma pv_injective : Function.Injective (pv C) := by
  intro s t h
  have h1 : lvec C.basis ![(s - t).1, (s - t).2] = 0 := by
    rw [← pv_eq_lvec, pv_sub, h, sub_self]
  have h2 := (lvec_eq_zero_iff C.basis _).mp h1
  have a := congrFun h2 0
  have b := congrFun h2 1
  simp at a b
  exact Prod.ext (by omega) (by omega)

/-- The points of the configuration. -/
noncomputable def pY (q : Fin C.n × (ℤ × ℤ)) : Plane := C.pts q.1 + pv C q.2

lemma pY_injective : Function.Injective (pY C) := by
  rintro ⟨i, s⟩ ⟨j, t⟩ h
  have h1 : C.pts i + pv C s = C.pts j + pv C t := h
  have h2 : C.pts i - C.pts j = pv C (t - s) := by
    rw [pv_sub, sub_eq_sub_iff_add_eq_add, h1]; abel
  have h3 : i = j := C.incongruent i j (by rw [h2]; exact (mem_lattice_pv C _).mpr ⟨_, rfl⟩)
  subst h3
  exact Prod.ext rfl (pv_injective C (add_left_cancel h1))

lemma range_pY : Set.range (pY C) = C.carrier := by
  ext x
  constructor
  · rintro ⟨⟨i, s⟩, rfl⟩
    refine ⟨i, ?_⟩
    change C.pts i + pv C s - C.pts i ∈ _
    rw [add_sub_cancel_left]; exact (mem_lattice_pv C _).mpr ⟨s, rfl⟩
  · rintro ⟨i, hi⟩
    obtain ⟨s, hs⟩ := (mem_lattice_pv C _).mp hi
    refine ⟨(i, s), ?_⟩
    change C.pts i + pv C s = x
    rw [hs]; abel

lemma pY_sub (q : Fin C.n × (ℤ × ℤ)) (i : Fin C.n) (s : ℤ × ℤ) :
    pY C q - pY C (i, s) = C.pts q.1 - C.pts i + pv C (q.2 - s) := by
  rw [pv_sub]; unfold pY; abel

lemma summable_pv {r : ℝ} (hr : 2 < r) (z : Plane) : Summable fun s => ‖z + pv C s‖ ^ (-r) := by
  haveI : DiscreteTopology C.lattice :=
    inferInstanceAs (DiscreteTopology (Submodule.span ℤ (Set.range C.basis)))
  haveI : IsZLattice ℝ C.lattice :=
    inferInstanceAs (IsZLattice ℝ (Submodule.span ℤ (Set.range C.basis)))
  have h1 : Module.finrank ℤ C.lattice = 2 := by
    rw [ZLattice.rank ℝ]; simp
  have h2 := ZLattice.summable_norm_sub_rpow (L := C.lattice) (-r) (by rw [h1]; push_cast; linarith) (-z)
  have h3 : Function.Injective fun s => (⟨pv C s, (mem_lattice_pv C _).mpr ⟨s, rfl⟩⟩ : C.lattice) :=
    fun s t h => pv_injective C (Subtype.mk.inj h)
  refine (h2.comp_injective h3).congr fun s => ?_
  rw [Function.comp_apply, sub_neg_eq_add, add_comm]

/-- Only finitely many period vectors are short. -/
lemma finite_pv (z : Plane) (R : ℝ) : {s | ‖z + pv C s‖ ≤ R}.Finite := by
  have h1 := (summable_pv C (by norm_num : (2 : ℝ) < 3) z).tendsto_cofinite_zero
  have h2 := h1.eventually_lt_const (u := (|R| + 1) ^ (-3 : ℝ)) (by positivity)
  rw [Filter.eventually_cofinite] at h2
  have h3 : {s | z + pv C s = 0}.Finite := by
    refine Set.Subsingleton.finite fun s hs t ht => pv_injective C ?_
    have a : z + pv C s = z + pv C t := (show z + pv C s = 0 from hs).trans ht.symm
    exact add_left_cancel a
  refine (h2.union h3).subset fun s hs => ?_
  by_cases h : z + pv C s = 0
  · exact Or.inr h
  · refine Or.inl (not_lt.mpr ?_)
    have h4 : 0 < ‖z + pv C s‖ := norm_pos_iff.mpr h
    refine Real.rpow_le_rpow_of_nonpos h4 ?_ (by norm_num)
    have h5 : ‖z + pv C s‖ ≤ R := hs
    linarith [le_abs_self R]

lemma finite_range_pY (r : ℝ) : (Set.range (pY C) ∩ Metric.closedBall 0 r).Finite := by
  have h : (⋃ i : Fin C.n, (fun s => pY C (i, s)) '' {s | ‖C.pts i + pv C s‖ ≤ r}).Finite :=
    Set.finite_iUnion fun i => (finite_pv C (C.pts i) r).image _
  refine h.subset ?_
  rintro _ ⟨⟨⟨i, s⟩, rfl⟩, h1⟩
  exact Set.mem_iUnion.mpr ⟨i, s, mem_closedBall_zero_iff.mp h1, rfl⟩

/-! ### Energies -/

variable {m n : ℝ} (hn : 2 < n) (hm : n < m)

/-- The potential, with value `0` at the origin. -/
noncomputable def Uz (m n : ℝ) (z : Plane) : ℝ := by
  classical exact if z = 0 then 0 else V m n ‖z‖

lemma Uz_zero (m n : ℝ) : Uz m n 0 = 0 := by unfold Uz; exact if_pos rfl
lemma Uz_ne (m n : ℝ) {z : Plane} (hz : z ≠ 0) : Uz m n z = V m n ‖z‖ := by
  unfold Uz; exact if_neg hz

lemma Uz_neg (m n : ℝ) (z : Plane) : Uz m n (-z) = Uz m n z := by
  by_cases h : z = 0
  · rw [h, neg_zero]
  · rw [Uz_ne _ _ h, Uz_ne _ _ (neg_ne_zero.mpr h), norm_neg]

/-- The size of the attractive part. -/
noncomputable def Hz (m n : ℝ) (z : Plane) : ℝ := m / (m - n) * ‖z‖ ^ (-n)

include hn hm

lemma Hz_nonneg (z : Plane) : 0 ≤ Hz m n z :=
  mul_nonneg (div_nonneg (by linarith) (by linarith)) (Real.rpow_nonneg (norm_nonneg _) _)

lemma neg_Uz_le (z : Plane) : -Uz m n z ≤ Hz m n z := by
  by_cases h : z = 0
  · rw [h, Uz_zero, neg_zero]; exact Hz_nonneg hn hm 0
  · rw [Uz_ne _ _ h]
    have h1 : 0 ≤ ‖z‖ ^ (-m) := Real.rpow_nonneg (norm_nonneg _) _
    have h2 : 0 < m - n := by linarith
    unfold V Hz
    rw [← neg_div, div_mul_eq_mul_div]
    refine div_le_div_of_nonneg_right ?_ h2.le
    nlinarith

lemma summable_Hz (z : Plane) : Summable fun s => Hz m n (z + pv C s) :=
  (summable_pv C hn z).mul_left _

lemma summable_Uz (z : Plane) : Summable fun s => Uz m n (z + pv C s) := by
  have h2 : 0 < m - n := by linarith
  refine Summable.of_norm_bounded (((summable_pv C (hn.trans hm) z).mul_left (n / (m - n))).add
    ((summable_pv C hn z).mul_left (m / (m - n)))) fun s => ?_
  set w := z + pv C s
  have h1 : 0 ≤ ‖w‖ ^ (-m) := Real.rpow_nonneg (norm_nonneg _) _
  have h3 : 0 ≤ ‖w‖ ^ (-n) := Real.rpow_nonneg (norm_nonneg _) _
  have h4 : 0 ≤ n / (m - n) * ‖w‖ ^ (-m) := mul_nonneg (div_nonneg (by linarith) h2.le) h1
  have h5 : 0 ≤ m / (m - n) * ‖w‖ ^ (-n) := mul_nonneg (div_nonneg (by linarith) h2.le) h3
  by_cases h : w = 0
  · rw [h, Uz_zero, norm_zero]; rw [h] at h4 h5; positivity
  · rw [Uz_ne _ _ h, Real.norm_eq_abs]
    have e : V m n ‖w‖ = n / (m - n) * ‖w‖ ^ (-m) - m / (m - n) * ‖w‖ ^ (-n) := by
      unfold V; ring
    rw [e, abs_le]
    constructor <;> linarith

/-- Site energies. -/
noncomputable def site (C : PeriodicConfig) (m n : ℝ) (i : Fin C.n) : ℝ :=
  ∑' q, Uz m n (pY C q - C.pts i)

lemma summable_site (i : Fin C.n) (s : ℤ × ℤ) :
    Summable fun q => Uz m n (pY C q - pY C (i, s)) := by
  have h1 : ∀ j, Summable fun t : ℤ × ℤ => Uz m n (pY C (j, t) - pY C (i, s)) := fun j => by
    have h2 := (Equiv.subRight s).summable_iff.mpr (summable_Uz C hn hm (C.pts j - C.pts i))
    refine h2.congr fun t => ?_
    rw [pY_sub]; rfl
  have h2 : Summable fun q : Fin C.n × (ℤ × ℤ) => |Uz m n (pY C q - pY C (i, s))| :=
    (summable_prod_of_nonneg (f := fun q : Fin C.n × (ℤ × ℤ) => |Uz m n (pY C q - pY C (i, s))|)
      (fun q => abs_nonneg _)).mpr ⟨fun j => (h1 j).abs, Summable.of_finite⟩
  exact h2.of_abs

lemma summable_siteH (i : Fin C.n) (s : ℤ × ℤ) :
    Summable fun q => Hz m n (pY C q - pY C (i, s)) := by
  have h1 : ∀ j, Summable fun t : ℤ × ℤ => Hz m n (pY C (j, t) - pY C (i, s)) := fun j => by
    have h2 := (Equiv.subRight s).summable_iff.mpr (summable_Hz C hn hm (C.pts j - C.pts i))
    refine h2.congr fun t => ?_
    rw [pY_sub]; rfl
  exact (summable_prod_of_nonneg (fun q => Hz_nonneg hn hm _)).mpr ⟨h1, Summable.of_finite⟩

omit hn hm in
lemma site_eq (i : Fin C.n) (s : ℤ × ℤ) :
    ∑' q, Uz m n (pY C q - pY C (i, s)) = site C m n i := by
  unfold site
  rw [← ((Equiv.refl (Fin C.n)).prodCongr (Equiv.addRight s)).tsum_eq]
  refine tsum_congr fun q => ?_
  rw [pY_sub]
  congr 1
  change C.pts q.1 - C.pts i + pv C (q.2 + s - s) = C.pts q.1 + pv C q.2 - C.pts i
  rw [add_sub_cancel_right]; abel

omit hn hm in
lemma perEnergy_eq : perEnergy m n C = (2 * (C.n : ℝ))⁻¹ * ∑ i, site C m n i := by
  unfold perEnergy
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  set F : {q : Fin C.n × (ℤ × ℤ) // q ≠ (i, 0)} → {X : Plane // X ∈ C.carrier ∧ X ≠ C.pts i} :=
    fun q => ⟨pY C q.1, by rw [← range_pY]; exact ⟨_, rfl⟩, fun h => q.2 (pY_injective C (by
      rw [h]; change C.pts i = C.pts i + pv C 0; rw [pv_zero, add_zero]))⟩ with hF
  have hb : Function.Bijective F := by
    constructor
    · intro p q h
      exact Subtype.ext (pY_injective C (Subtype.mk.inj h))
    · rintro ⟨X, hX, hne⟩
      rw [← range_pY] at hX
      obtain ⟨q, rfl⟩ := hX
      refine ⟨⟨q, fun h => hne ?_⟩, rfl⟩
      rw [h]; change C.pts i + pv C 0 = C.pts i; rw [pv_zero, add_zero]
  rw [← (Equiv.ofBijective F hb).tsum_eq]
  unfold site
  rw [← tsum_subtype_eq_of_support_subset (s := {q : Fin C.n × (ℤ × ℤ) | q ≠ (i, 0)})
    (f := fun q => Uz m n (pY C q - C.pts i)) (fun q hq h => hq (by
      rw [h]; change Uz m n (C.pts i + pv C 0 - C.pts i) = 0
      rw [pv_zero, add_zero, sub_self, Uz_zero]))]
  refine tsum_congr fun q => ?_
  have h1 : pY C q.1 - C.pts i ≠ 0 := sub_ne_zero.mpr (F q).2.2
  rw [Uz_ne _ _ h1, dist_comm, dist_eq_norm]; rfl

/-! ### Blocks -/

/-- Indices of the points in a block. -/
def blk (C : PeriodicConfig) (M : ℕ) : Finset (Fin C.n × (ℤ × ℤ)) := Finset.univ ×ˢ block M

omit hn hm in
lemma card_blk (M : ℕ) : (blk C M).card = C.n * M ^ 2 := by
  unfold blk; rw [Finset.card_product, card_block, Finset.card_univ, Fintype.card_fin]

/-- The points in a block. -/
noncomputable def blkConf (C : PeriodicConfig) (M : ℕ) : Fin (blk C M).card → Plane :=
  fun k => pY C ((blk C M).equivFin.symm k).1

omit hn hm in
lemma blkConf_injective (M : ℕ) : Function.Injective (blkConf C M) := fun k l h =>
  (blk C M).equivFin.symm.injective (Subtype.ext (pY_injective C h))

/-- The interaction across the boundary of a block. -/
noncomputable def bdT (C : PeriodicConfig) (m n : ℝ) (M : ℕ) : ℝ :=
  ∑ i, ∑ j, ∑' d, (exits (block M) (-d) : ℝ) * Hz m n (C.pts j - C.pts i + pv C d)

omit hn hm in
lemma exits_block (M : ℕ) (d : ℤ × ℤ) :
    exits (block M) d ≤ 2 * supN d * M ∧ exits (block M) d ≤ M ^ 2 := by
  classical
  refine ⟨exits_le _ ?_ ?_ d, (exits_le_card _ _).trans (card_block M).le⟩
  · have h1 : ((block M).filter fun p => p - (1, 0) ∉ block M).card ≤ (Finset.range M).card := by
      refine Finset.card_le_card_of_injOn (fun p => p.2.toNat) (fun p hp => ?_)
        (fun p hp q hq e => ?_)
      · have hp := (Finset.mem_filter.mp hp).1
        simp only [block, Finset.mem_product, Finset.mem_Ico] at hp
        refine Finset.mem_coe.mpr (Finset.mem_range.mpr ?_)
        dsimp only; omega
      · have e' : p.2.toNat = q.2.toNat := e
        have hp := Finset.mem_filter.mp hp
        have hq := Finset.mem_filter.mp hq
        simp only [block, Finset.mem_product, Finset.mem_Ico, Prod.fst_sub, Prod.snd_sub] at hp hq
        exact Prod.ext (by omega) (by omega)
    rwa [Finset.card_range] at h1
  · have h1 : ((block M).filter fun p => p - (0, 1) ∉ block M).card ≤ (Finset.range M).card := by
      refine Finset.card_le_card_of_injOn (fun p => p.1.toNat) (fun p hp => ?_)
        (fun p hp q hq e => ?_)
      · have hp := (Finset.mem_filter.mp hp).1
        simp only [block, Finset.mem_product, Finset.mem_Ico] at hp
        refine Finset.mem_coe.mpr (Finset.mem_range.mpr ?_)
        dsimp only; omega
      · have e' : p.1.toNat = q.1.toNat := e
        have hp := Finset.mem_filter.mp hp
        have hq := Finset.mem_filter.mp hq
        simp only [block, Finset.mem_product, Finset.mem_Ico, Prod.fst_sub, Prod.snd_sub] at hp hq
        exact Prod.ext (by omega) (by omega)
    rwa [Finset.card_range] at h1

lemma bdT_tendsto : Tendsto (fun M : ℕ => bdT C m n M / (M : ℝ) ^ 2) atTop (𝓝 0) := by
  have key : ∀ i j : Fin C.n, Tendsto (fun M : ℕ =>
      ∑' d, (exits (block M) (-d) : ℝ) / (M : ℝ) ^ 2 * Hz m n (C.pts j - C.pts i + pv C d))
      atTop (𝓝 0) := by
    intro i j
    have h0 : (0 : ℝ) = ∑' d : ℤ × ℤ, (0 : ℝ) := tsum_zero.symm
    rw [h0]
    refine tendsto_tsum_of_dominated_convergence (summable_Hz C hn hm (C.pts j - C.pts i))
      (fun d => ?_) (Eventually.of_forall fun M d => ?_)
    · have h1 : Tendsto (fun M : ℕ => (exits (block M) (-d) : ℝ) / (M : ℝ) ^ 2) atTop (𝓝 0) := by
        have h2 : Tendsto (fun M : ℕ => 2 * (supN (-d) : ℝ) * (1 / (M : ℝ))) atTop
            (𝓝 (2 * (supN (-d) : ℝ) * 0)) := tendsto_one_div_atTop_nhds_zero_nat.const_mul _
        rw [mul_zero] at h2
        refine squeeze_zero' (Eventually.of_forall fun M => by positivity) ?_ h2
        filter_upwards [eventually_ge_atTop 1] with M hM
        have hM0 : (0 : ℝ) < M := by exact_mod_cast hM
        have h3 : (exits (block M) (-d) : ℝ) ≤ 2 * supN (-d) * M := by
          exact_mod_cast (exits_block M (-d)).1
        rw [div_le_iff₀ (by positivity)]
        refine h3.trans (le_of_eq ?_)
        field_simp
      have := h1.mul_const (Hz m n (C.pts j - C.pts i + pv C d))
      rwa [zero_mul] at this
    · have h1 := Hz_nonneg hn hm (C.pts j - C.pts i + pv C d)
      rw [Real.norm_of_nonneg (mul_nonneg (by positivity) h1)]
      refine mul_le_of_le_one_left h1 ?_
      refine div_le_one_of_le₀ ?_ (by positivity)
      exact_mod_cast (exits_block M (-d)).2
  have h1 : Tendsto (fun M : ℕ => ∑ i : Fin C.n, ∑ j : Fin C.n,
      ∑' d, (exits (block M) (-d) : ℝ) / (M : ℝ) ^ 2 * Hz m n (C.pts j - C.pts i + pv C d))
      atTop (𝓝 (∑ i : Fin C.n, ∑ j : Fin C.n, (0 : ℝ))) :=
    tendsto_finset_sum _ fun i _ => tendsto_finset_sum _ fun j _ => key i j
  simp only [Finset.sum_const_zero] at h1
  refine h1.congr fun M => ?_
  unfold bdT
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← tsum_div_const]
  exact tsum_congr fun d => by ring

/-- The excess of a block. -/
lemma blk_excess_le (M : ℕ) : excess m n (blkConf C M) ≤
    (M : ℝ) ^ 2 * (C.n * (perEnergy m n C - e m n)) + bdT C m n M / 2 := by
  classical
  set B := blk C M with hB
  set eq := (blk C M).equivFin.symm with heq
  have h1 : 2 * energy m n (blkConf C M) = ∑ p ∈ B, ∑ q ∈ B, Uz m n (pY C q - pY C p) := by
    unfold energy
    rw [← sum_erase_eq_two (fun i j => V m n (dist (blkConf C M i) (blkConf C M j)))
      (fun i j => by rw [dist_comm])]
    rw [← Finset.sum_coe_sort B (fun p => ∑ q ∈ B, Uz m n (pY C q - pY C p)),
      ← eq.sum_comp (fun p : B => ∑ q ∈ B, Uz m n (pY C q - pY C p.1))]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_coe_sort B (fun q => Uz m n (pY C q - pY C (eq i).1)),
      ← eq.sum_comp (fun q : B => Uz m n (pY C q.1 - pY C (eq i).1))]
    refine Eq.trans ?_ (Finset.sum_erase Finset.univ (a := i)
      (f := fun j => Uz m n (pY C (eq j).1 - pY C (eq i).1)) (by rw [sub_self, Uz_zero]))
    refine Finset.sum_congr rfl fun j hj => ?_
    have hne : pY C (eq j).1 - pY C (eq i).1 ≠ 0 := sub_ne_zero.mpr fun h =>
      Finset.ne_of_mem_erase hj (blkConf_injective C M h)
    rw [Uz_ne _ _ hne, dist_comm, dist_eq_norm]; rfl
  have h2 : ∀ p ∈ B, ∑ q ∈ B, Uz m n (pY C q - pY C p) ≤ site C m n p.1 +
      ∑ j, ∑' d, if p.2 + d ∉ block M then Hz m n (C.pts j - C.pts p.1 + pv C d) else 0 := by
    rintro ⟨i, s⟩ _
    have hs := summable_site C hn hm i s
    have hsH := summable_siteH C hn hm i s
    have s2 : Summable fun q => if q ∉ B then Hz m n (pY C q - pY C (i, s)) else 0 :=
      Summable.of_norm_bounded hsH.norm fun d => by split_ifs <;> simp
    have h3 : ∑ q ∈ B, Uz m n (pY C q - pY C (i, s)) =
        ∑' q, if q ∈ B then Uz m n (pY C q - pY C (i, s)) else 0 := by
      rw [tsum_eq_sum (s := B) fun q hq => if_neg hq]
      exact Finset.sum_congr rfl fun q hq => (if_pos hq).symm
    have s1 : Summable fun q => if q ∈ B then Uz m n (pY C q - pY C (i, s)) else 0 :=
      Summable.of_norm_bounded hs.norm fun d => by split_ifs <;> simp
    have h4 : ∑ q ∈ B, Uz m n (pY C q - pY C (i, s)) ≤ site C m n i +
        ∑' q, if q ∉ B then Hz m n (pY C q - pY C (i, s)) else 0 := by
      rw [h3, ← site_eq C i s, ← hs.tsum_add s2]
      refine Summable.tsum_le_tsum (fun q => ?_) s1 (hs.add s2)
      by_cases hq : q ∈ B
      · rw [if_pos hq, if_neg (not_not.mpr hq), add_zero]
      · rw [if_neg hq, if_pos hq]
        linarith [neg_Uz_le hn hm (pY C q - pY C (i, s))]
    refine h4.trans (add_le_add le_rfl (le_of_eq ?_))
    rw [s2.tsum_prod, tsum_fintype]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← (Equiv.addLeft s).tsum_eq]
    refine tsum_congr fun d => ?_
    have h5 : ((j, Equiv.addLeft s d) ∈ B) ↔ s + d ∈ block M := by
      rw [hB, blk, Finset.mem_product]
      exact and_iff_right (Finset.mem_univ _)
    have h6 : (Equiv.addLeft s d) - s = d := by change s + d - s = d; abel
    rw [pY_sub]
    simp only [h5, h6]
  have h3 : ∑ p ∈ B, site C m n p.1 = (M : ℝ) ^ 2 * (2 * C.n * perEnergy m n C) := by
    rw [hB, blk, Finset.sum_product, perEnergy_eq]
    have : (C.n : ℝ) ≠ 0 := by exact_mod_cast C.n_pos.ne'
    simp only [Finset.sum_const, card_block, nsmul_eq_mul]
    rw [← Finset.mul_sum]; push_cast; field_simp
  have h4 : ∑ p ∈ B, ∑ j, ∑' d, (if p.2 + d ∉ block M then
      Hz m n (C.pts j - C.pts p.1 + pv C d) else 0) = bdT C m n M := by
    rw [hB, blk, Finset.sum_product]
    unfold bdT
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    dsimp only
    rw [← Summable.tsum_finsetSum fun s _ =>
      Summable.of_norm_bounded (summable_Hz C hn hm (C.pts j - C.pts i)).norm
        fun d => by split_ifs <;> simp]
    refine tsum_congr fun d => ?_
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    unfold exits
    simp only [sub_neg_eq_add]
  have h5 := Finset.sum_le_sum h2
  rw [Finset.sum_add_distrib, h3, h4, ← h1] at h5
  have h6 : ((blk C M).card : ℝ) = C.n * (M : ℝ) ^ 2 := by rw [card_blk]; push_cast; ring
  unfold excess
  rw [h6]
  linarith

theorem perEnergy_ge : e m n ≤ perEnergy m n C := by
  have hC : (0 : ℝ) < C.n := by exact_mod_cast C.n_pos
  have h1 : Tendsto (fun M : ℕ => C.n * (perEnergy m n C - e m n) + bdT C m n M / (M : ℝ) ^ 2 / 2)
      atTop (𝓝 (C.n * (perEnergy m n C - e m n) + 0 / 2)) :=
    ((bdT_tendsto C hn hm).div_const 2).const_add _
  have h2 : 0 ≤ C.n * (perEnergy m n C - e m n) + 0 / 2 := by
    refine ge_of_tendsto h1 ?_
    filter_upwards [eventually_ge_atTop 1] with M hM
    have hM0 : (0 : ℝ) < M := by exact_mod_cast hM
    have hN : 1 ≤ (blk C M).card := by
      rw [card_blk]; exact Nat.mul_pos C.n_pos (pow_pos hM 2)
    have h3 := (excess_pos hn hm hN (blkConf_injective C M)).le.trans (blk_excess_le C hn hm M)
    have e1 : C.n * (perEnergy m n C - e m n) + bdT C m n M / (M : ℝ) ^ 2 / 2 =
        ((M : ℝ) ^ 2 * (C.n * (perEnergy m n C - e m n)) + bdT C m n M / 2) / (M : ℝ) ^ 2 := by
      field_simp
    rw [e1]; positivity
  have h3 : 0 ≤ C.n * (perEnergy m n C - e m n) := by linarith
  linarith [nonneg_of_mul_nonneg_right h3 hC]

/-! ### The case of equality -/

omit hn hm in
lemma regular_shift {a R ε : ℝ} {i : Fin C.n} {s : ℤ × ℤ} (t : ℤ × ℤ)
    (h : Regular a R ε (pY C) (i, s)) : Regular a R ε (pY C) (i, t) := by
  obtain ⟨Q, σ, h1, h2⟩ := h
  refine ⟨Q, fun p => ((σ p).1, (σ p).2 + (t - s)), fun p hp => ?_, fun j hj => ?_⟩
  · have := h1 p hp
    rw [pY_sub] at this ⊢
    dsimp only
    rwa [show (σ p).2 + (t - s) - t = (σ p).2 - s by abel]
  · obtain ⟨p, hp, h3⟩ := h2 (j.1, j.2 - (t - s)) (by
      rw [pY_sub] at hj ⊢
      dsimp only
      rwa [show j.2 - (t - s) - s = j.2 - t by abel])
    refine ⟨p, hp, ?_⟩
    dsimp only
    rw [h3]; exact Prod.ext rfl (by dsimp only; abel)

theorem regular_of_eq (he : perEnergy m n C = e m n) {R ε : ℝ} (hR : 0 < R) (hε : 0 < ε)
    (i : Fin C.n × (ℤ × ℤ)) : Regular (spacing m n) R ε (pY C) i := by
  classical
  have ha := spacing_pos hn hm
  obtain ⟨i, s0⟩ := i
  by_contra hbad
  have hbad' : ∀ s, ¬ Regular (spacing m n) R ε (pY C) (i, s) := fun s h =>
    hbad (regular_shift C s0 h)
  -- near points have small index differences
  obtain ⟨k, hk⟩ : ∃ k : ℕ, ∀ (j : Fin C.n) (d : ℤ × ℤ),
      ‖C.pts j - C.pts i + pv C d‖ ≤ R → supN d ≤ k := by
    have hf : (⋃ j : Fin C.n, {d | ‖C.pts j - C.pts i + pv C d‖ ≤ R}).Finite :=
      Set.finite_iUnion fun j => finite_pv C _ R
    refine ⟨hf.toFinset.sup supN, fun j d hd => Finset.le_sup (f := supN) ?_⟩
    rw [hf.mem_toFinset]; exact Set.mem_iUnion.mpr ⟨j, hd⟩
  obtain ⟨K, hK, hloc⟩ := localOrder m n hn hm
  set ε' := min ε (spacing m n / 4) with hε'
  have hε'0 : 0 < ε' := lt_min hε (by positivity)
  set c := K * max R (spacing m n) ^ 6 * (ε' ^ 2)⁻¹ with hc
  have hc0 : 0 < c := by
    have : 0 < max R (spacing m n) := lt_max_of_lt_left hR
    positivity
  -- defective points of a block
  have hcount : ∀ M : ℕ, 2 * k ≤ M → ((M : ℝ) - 2 * k) ^ 2 ≤ c * (bdT C m n M / 2) := by
    intro M hM
    have h1 := hloc R ε' hR hε'0 (min_le_right _ _) _ (blkConf C M) (blkConf_injective C M)
    have h2 := blk_excess_le C hn hm M
    rw [he, sub_self, mul_zero, mul_zero, zero_add] at h2
    refine le_trans ?_ (h1.trans (mul_le_mul_of_nonneg_left h2 hc0.le))
    set D : Finset (ℤ × ℤ) := Finset.Ico (k : ℤ) (M - k) ×ˢ Finset.Ico (k : ℤ) (M - k) with hD
    have hDc : D.card = (M - 2 * k) ^ 2 := by
      have : ((M : ℤ) - k - k).toNat = M - 2 * k := by omega
      simp [hD, sq, this, _root_.sq]
    have hsub : ∀ s ∈ D, (i, s) ∈ blk C M := fun s hs => by
      simp only [hD, Finset.mem_product, Finset.mem_Ico] at hs
      simp only [blk, block, Finset.mem_product, Finset.mem_univ, true_and, Finset.mem_Ico]
      omega
    have h3 : D.card ≤ nDefective (spacing m n) R ε' (blkConf C M) := by
      unfold nDefective
      have h4 : ∀ s : D, ∃ l : {l // ¬ Regular (spacing m n) R ε' (blkConf C M) l},
          ((blk C M).equivFin.symm l.1).1 = (i, s.1) := by
        rintro ⟨s, hs⟩
        set l := (blk C M).equivFin ⟨(i, s), hsub s hs⟩ with hl
        have hl' : ((blk C M).equivFin.symm l).1 = (i, s) := by simp [hl]
        refine ⟨⟨l, fun hg => hbad' s ?_⟩, hl'⟩
        obtain ⟨Q, σ, g1, g2⟩ := hg
        have hxl : blkConf C M l = pY C (i, s) := by unfold blkConf; rw [hl']
        refine ⟨Q, fun p => ((blk C M).equivFin.symm (σ p)).1, fun p hp => ?_, fun q hq => ?_⟩
        · have g3 := g1 p hp
          rw [hxl] at g3
          refine g3.trans (le_min ((min_le_left _ _).trans (min_le_left _ _)) (min_le_right _ _))
        · have g4 : supN (q.2 - s) ≤ k := hk q.1 _ (by rw [← pY_sub]; exact hq)
          have g5 : q ∈ blk C M := by
            simp only [hD, Finset.mem_product, Finset.mem_Ico] at hs
            unfold supN at g4
            have g6 := (max_le_iff.mp g4).1
            have g7 := (max_le_iff.mp g4).2
            rw [Prod.fst_sub] at g6
            rw [Prod.snd_sub] at g7
            simp only [blk, block, Finset.mem_product, Finset.mem_univ, true_and, Finset.mem_Ico]
            omega
          obtain ⟨p, hp, g8⟩ := g2 ((blk C M).equivFin ⟨q, g5⟩) (by
            rw [hxl]; unfold blkConf; rw [Equiv.symm_apply_apply]; exact hq)
          exact ⟨p, hp, by dsimp only; rw [g8, Equiv.symm_apply_apply]⟩
      choose f hf using h4
      have finj : Function.Injective f := fun s t h => by
        have h5 := (hf s).symm.trans ((congrArg (fun l => ((blk C M).equivFin.symm l.1).1) h).trans
          (hf t))
        exact Subtype.ext (congrArg Prod.snd h5)
      have := Nat.card_le_card_of_injective f finj
      rwa [Nat.card_eq_fintype_card, Fintype.card_coe] at this
    have h4 : ((M : ℝ) - 2 * k) ^ 2 = D.card := by
      rw [hDc]; push_cast [Nat.cast_sub hM]; ring
    rw [h4]; exact_mod_cast h3
  -- contradiction for large blocks
  have h1 : Tendsto (fun M : ℕ => (1 - 2 * (k : ℝ) * (1 / (M : ℝ))) ^ 2) atTop
      (𝓝 ((1 - 2 * (k : ℝ) * 0) ^ 2)) :=
    ((tendsto_one_div_atTop_nhds_zero_nat.const_mul _).const_sub 1).pow 2
  have h2 : Tendsto (fun M : ℕ => c / 2 * (bdT C m n M / (M : ℝ) ^ 2)) atTop (𝓝 (c / 2 * 0)) :=
    (bdT_tendsto C hn hm).const_mul _
  have h3 := le_of_tendsto_of_tendsto h1 h2 (by
    filter_upwards [eventually_ge_atTop (2 * k + 1)] with M hM
    have hM0 : (0 : ℝ) < M := by exact_mod_cast (by omega : 0 < M)
    have h4 := hcount M (by omega)
    have e1 : (1 - 2 * (k : ℝ) * (1 / (M : ℝ))) ^ 2 = ((M : ℝ) - 2 * k) ^ 2 / (M : ℝ) ^ 2 := by
      field_simp
    rw [e1, div_le_iff₀ (by positivity)]
    refine h4.trans (le_of_eq ?_)
    field_simp)
  norm_num at h3

theorem lattice_of_eq (he : perEnergy m n C = e m n) :
    ∃ φ : Plane ≃ᵢ Plane, C.carrier = φ '' Set.range (triPoint (spacing m n)) := by
  have ha := spacing_pos hn hm
  have h0 := aLJ_pos
  set a := spacing m n with hadef
  haveI : Nonempty (Fin C.n × (ℤ × ℤ)) := ⟨(⟨0, C.n_pos⟩, 0)⟩
  set c := aLJ / a with hc
  have hc0 : 0 < c := div_pos h0 ha
  obtain ⟨θ, u, h⟩ := Local.lattice_of_regular (resc_injective ha (pY_injective C)) (fun r => by
    refine ((finite_range_pY C (r / c)).image fun z => c • z).subset ?_
    rintro _ ⟨⟨q, rfl⟩, hq⟩
    refine ⟨pY C q, ⟨⟨q, rfl⟩, ?_⟩, rfl⟩
    rw [mem_closedBall_zero_iff] at hq ⊢
    unfold resc at hq
    rw [← hc, norm_smul, Real.norm_of_nonneg hc0.le] at hq
    rw [le_div_iff₀ hc0]; linarith) (fun R ε hR hε i => by
    have h1 := regular_of_eq C hn hm he (R := R / c) (ε := ε / c) (by positivity) (by positivity) i
    have h2 := (regular_iff ha (R / c) (ε / c) (pY C) i).mp h1
    rwa [← hc, mul_div_cancel₀ _ hc0.ne', mul_div_cancel₀ _ hc0.ne'] at h2)
  have hinv : c⁻¹ * c = 1 := inv_mul_cancel₀ hc0.ne'
  refine ⟨((IsometryEquiv.addRight (c⁻¹ • u)).trans (Local.rotP θ).toIsometryEquiv), ?_⟩
  have h1 : C.carrier = (fun z => c⁻¹ • z) '' Set.range (resc a (pY C)) := by
    rw [← range_pY, ← Set.range_comp]
    congr 1; funext q
    change pY C q = c⁻¹ • (c • pY C q)
    rw [smul_smul, hinv, one_smul]
  rw [h1, h]
  change (fun z => c⁻¹ • z) '' (Set.range fun p : ℤ × ℤ => Local.rotP θ (triPoint aLJ p + u)) = _
  rw [← Set.range_comp, ← Set.range_comp]
  congr 1; funext p
  change c⁻¹ • Local.rotP θ (triPoint aLJ p + u) = Local.rotP θ (triPoint a p + c⁻¹ • u)
  rw [← map_smul, smul_add, triPoint_resc ha, ← hc, smul_smul, hinv, one_smul]

theorem eq_of_lattice (h : ∃ φ : Plane ≃ᵢ Plane, C.carrier =
    φ '' Set.range (triPoint (spacing m n))) : perEnergy m n C = e m n := by
  have ha := spacing_pos hn hm
  obtain ⟨φ, hφ⟩ := h
  have key : ∀ i, ∑' X : {X : Plane // X ∈ C.carrier ∧ X ≠ C.pts i},
      V m n (dist (C.pts i) X.1) = 2 * e m n := by
    intro i
    have hv : C.pts i ∈ C.carrier := ⟨i, by simp [PeriodicConfig.lattice]⟩
    rw [hφ] at hv
    obtain ⟨_, ⟨p0, rfl⟩, hp0⟩ := hv
    let F : NZ → {X : Plane // X ∈ C.carrier ∧ X ≠ C.pts i} := fun p =>
      ⟨φ (triPoint (spacing m n) (p0 + p.1)), by
        refine ⟨?_, ?_⟩
        · rw [hφ]; exact ⟨_, ⟨_, rfl⟩, rfl⟩
        · rw [← hp0]
          intro he
          have := triPoint_injective ha.ne' (φ.injective he)
          exact p.2 (by simpa using this)⟩
    have hF : Function.Bijective F := by
      constructor
      · intro p q hpq
        have h1 := φ.injective (congrArg Subtype.val hpq)
        exact Subtype.ext (add_left_cancel (triPoint_injective ha.ne' h1))
      · rintro ⟨X, hX, hne⟩
        rw [hφ] at hX
        obtain ⟨_, ⟨q, rfl⟩, rfl⟩ := hX
        refine ⟨⟨q - p0, ?_⟩, ?_⟩
        · intro h0
          rw [sub_eq_zero] at h0
          exact hne (by rw [h0, hp0])
        · refine Subtype.ext ?_
          change φ (triPoint _ (p0 + (q - p0))) = φ (triPoint _ q)
          rw [add_sub_cancel]
    rw [← (Equiv.ofBijective F hF).tsum_eq]
    have hterm : ∀ p : NZ, V m n (dist (C.pts i) ((Equiv.ofBijective F hF) p).1) =
        V m n ‖triPoint (spacing m n) p.1‖ := by
      intro p
      change V m n (dist (C.pts i) (φ (triPoint _ (p0 + p.1)))) = _
      rw [← hp0, φ.dist_eq, dist_comm, dist_eq_norm, triPoint_add, add_sub_cancel_left]
    rw [tsum_congr hterm]
    unfold e
    ring
  unfold perEnergy
  simp_rw [key]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have : (C.n : ℝ) ≠ 0 := by exact_mod_cast C.n_pos.ne'
  field_simp

end

/-- Theorem 1.3 (b) for all exponents. -/
theorem periodicGround : PeriodicGround := fun _ _ hn hm C =>
  ⟨perEnergy_ge C hn hm, lattice_of_eq C hn hm, eq_of_lattice C hn hm⟩

end LJ.Gen
