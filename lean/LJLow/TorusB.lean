import LJLow.TorusE
import LJLow.FrozenF

/-!
# Large blocks of a periodic configuration

The frozen energy of `K × K` blocks of a periodic configuration, divided by `K²`, tends to the energy on the torus.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace LJ.Low

open LJ LowStatement

/-! ### Sums over boxes -/

lemma mem_boxK {K : ℕ} {z : Site} : z ∈ box0 K ↔ (0 ≤ z.1 ∧ z.1 < K) ∧ 0 ≤ z.2 ∧ z.2 < K := by
  unfold box0; rw [Finset.mem_product, Finset.mem_Ico, Finset.mem_Ico]

/-- The interaction with the outside is of lower order. -/
lemma far_box {f : Site → ℝ} (hf : Summable f) :
    Tendsto (fun K : ℕ => (∑ z ∈ box0 K, ∑' w : {w : Site // w ∉ box0 K}, f (z - w.1)) / (K : ℝ) ^ 2) atTop (𝓝 0) := by
  classical
  have hg : Summable fun z => |f z| := hf.abs
  set A := ∑' z, |f z| with hA
  have hA0 : 0 ≤ A := tsum_nonneg fun _ => abs_nonneg _
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨F, hF⟩ := ((tendsto_tsum_compl_atTop_zero fun z => |f z|).eventually (gt_mem_nhds (half_pos hε))).exists
  obtain ⟨M, hM⟩ : ∃ M : ℕ, ∀ d ∈ F, |d.1| ≤ M ∧ |d.2| ≤ M := by
    refine ⟨∑ d ∈ F, (d.1.natAbs + d.2.natAbs), fun d hd => ?_⟩
    have h1 := Finset.single_le_sum (f := fun d : Site => d.1.natAbs + d.2.natAbs) (fun _ _ => Nat.zero_le _) hd
    have h2 : ((d.1.natAbs + d.2.natAbs : ℕ) : ℤ) ≤ ((∑ d ∈ F, (d.1.natAbs + d.2.natAbs) : ℕ) : ℤ) := by exact_mod_cast h1
    rw [Nat.cast_add, Nat.cast_natAbs, Nat.cast_natAbs] at h2
    have h3 := abs_nonneg d.1
    have h4 := abs_nonneg d.2
    push_cast at h2 ⊢
    constructor <;> linarith
  have hs : ∀ (K : ℕ) (z : Site), Summable fun w : {w : Site // w ∉ box0 K} => |f (z - w.1)| := fun K z =>
    (((Equiv.subLeft z).summable_iff (f := fun z => |f z|)).mpr hg).subtype _
  -- one row
  have row : ∀ (K : ℕ) (z : Site), |∑' w : {w : Site // w ∉ box0 K}, f (z - w.1)| ≤ A := fun K z => by
    refine (norm_tsum_le_tsum_norm (f := fun w : {w : Site // w ∉ box0 K} => f (z - w.1)) (hs K z)).trans ?_
    rw [hA, ← tsum_site_sub (fun z => |f z|) z]
    exact Summable.tsum_le_tsum_of_inj Subtype.val Subtype.val_injective (fun _ _ => abs_nonneg _) (fun _ => le_rfl) (hs K z)
      (((Equiv.subLeft z).summable_iff (f := fun z => |f z|)).mpr hg)
  have row' : ∀ (K : ℕ) (z : Site), (∀ d ∈ F, z - d ∈ box0 K) → |∑' w : {w : Site // w ∉ box0 K}, f (z - w.1)| ≤ ε / 2 :=
    fun K z hz => by
      refine (norm_tsum_le_tsum_norm (f := fun w : {w : Site // w ∉ box0 K} => f (z - w.1)) (hs K z)).trans ?_
      refine le_trans ?_ hF.le
      let j : {w : Site // w ∉ box0 K} → {d : Site // d ∉ F} := fun w => ⟨z - w.1, fun h => w.2 (by
        have := hz _ h; rwa [sub_sub_cancel] at this)⟩
      have hj : Function.Injective j := fun a b h => Subtype.ext (sub_right_injective (congrArg Subtype.val h))
      exact Summable.tsum_le_tsum_of_inj j hj (fun _ _ => abs_nonneg _) (fun w => le_rfl) (hs K z) (hg.subtype _)
  obtain ⟨K₀, hK₀⟩ := exists_nat_gt (4 * M * A / (ε / 2) + 2 * M)
  refine ⟨K₀ + 1, fun K hK => ?_⟩
  have hKr : (4 * M * A / (ε / 2) + 2 * M : ℝ) < K := hK₀.trans (by exact_mod_cast Nat.lt_of_succ_le hK)
  have e0 : 0 ≤ 4 * M * A / (ε / 2) := by positivity
  have hK0 : (0 : ℝ) < K := by have : (0 : ℝ) ≤ 2 * M := by positivity
                               linarith
  have hKM : 2 * M < K := by
    have : (2 * M : ℝ) < K := by linarith
    exact_mod_cast this
  set I : Finset Site := Finset.Ico (M : ℤ) (K - M) ×ˢ Finset.Ico (M : ℤ) (K - M) with hI
  have hIb : I ⊆ box0 K := fun z hz => by
    rw [hI, Finset.mem_product, Finset.mem_Ico, Finset.mem_Ico] at hz
    rw [mem_boxK]; omega
  have hIz : ∀ z ∈ I, ∀ d ∈ F, z - d ∈ box0 K := fun z hz d hd => by
    rw [hI, Finset.mem_product, Finset.mem_Ico, Finset.mem_Ico] at hz
    have h1 := hM d hd
    have h2 := abs_le.mp h1.1
    have h3 := abs_le.mp h1.2
    rw [mem_boxK, Prod.fst_sub, Prod.snd_sub]; omega
  have hIc : (I.card : ℝ) = ((K : ℝ) - 2 * M) ^ 2 := by
    rw [hI, Finset.card_product, Int.card_Ico]
    have h1 : ((K : ℤ) - M - M).toNat = K - 2 * M := by omega
    rw [h1, Nat.cast_mul, Nat.cast_sub hKM.le]; push_cast; ring
  rw [Real.dist_eq, sub_zero, abs_div, abs_of_pos (pow_pos hK0 2), div_lt_iff₀ (pow_pos hK0 2)]
  have hsum : |∑ z ∈ box0 K, ∑' w : {w : Site // w ∉ box0 K}, f (z - w.1)| ≤ ε / 2 * I.card + A * (box0 K \ I).card := by
    rw [← Finset.sum_sdiff hIb]
    refine (abs_add_le _ _).trans ?_
    rw [add_comm]
    refine add_le_add ?_ ?_
    · refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_card_nsmul _ _ _ fun z hz => row' K z (hIz z hz)).trans ?_)
      rw [nsmul_eq_mul, mul_comm]
    · refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_card_nsmul _ _ _ fun z _ => row K z).trans ?_)
      rw [nsmul_eq_mul, mul_comm]
  have hdc : ((box0 K \ I).card : ℝ) ≤ 4 * M * K := by
    have h1 : ((box0 K \ I).card : ℝ) = (K : ℝ) ^ 2 - I.card := by
      rw [Finset.card_sdiff_of_subset hIb, Nat.cast_sub (Finset.card_le_card hIb), card_box0]; push_cast; ring
    rw [h1, hIc]; nlinarith [sq_nonneg (M : ℝ)]
  have h5 : 4 * M * A < ε / 2 * K := by
    have h6 : 4 * M * A / (ε / 2) < K := by have : (0 : ℝ) ≤ 2 * M := by positivity
                                            linarith
    rw [div_lt_iff₀ (half_pos hε)] at h6
    linarith
  have h6 : (I.card : ℝ) ≤ (K : ℝ) ^ 2 := by
    have := Finset.card_le_card hIb
    rw [card_box0] at this; exact_mod_cast this
  calc _ ≤ ε / 2 * I.card + A * (box0 K \ I).card := hsum
    _ ≤ ε / 2 * (K : ℝ) ^ 2 + A * (4 * M * K) := add_le_add (mul_le_mul_of_nonneg_left h6 (by positivity))
        (mul_le_mul_of_nonneg_left hdc hA0)
    _ < ε * (K : ℝ) ^ 2 := by nlinarith

lemma near_box {f : Site → ℝ} (hf : Summable f) :
    Tendsto (fun K : ℕ => (∑ z ∈ box0 K, ∑ w ∈ box0 K, f (z - w)) / (K : ℝ) ^ 2) atTop (𝓝 (∑' z, f z)) := by
  have h1 := (far_box hf).const_sub (∑' z, f z)
  rw [sub_zero] at h1
  refine h1.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with K hK
  have hK' : (K : ℝ) ≠ 0 := by exact_mod_cast hK.ne'
  have h2 : ∀ z : Site, ∑' w : {w : Site // w ∉ box0 K}, f (z - w.1) = ∑' z, f z - ∑ w ∈ box0 K, f (z - w) := fun z => by
    have h3 := tsum_notMem (f := fun w => f (z - w)) (((Equiv.subLeft z).summable_iff (f := f)).mpr hf) (box0 K)
    rw [Finset.sum_coe_sort (box0 K) fun w => f (z - w), tsum_site_sub f z] at h3
    exact h3
  simp_rw [h2]
  rw [Finset.sum_sub_distrib, Finset.sum_const, card_box0, nsmul_eq_mul]
  push_cast
  field_simp
  ring

/-! ### Blocks -/

/-- A sublattice of finite index is isomorphic to `ℤ²`. -/
lemma exists_iso (Γ : AddSubgroup Site) (hΓ : Γ.index ≠ 0) : Nonempty (Site ≃+ Γ) := by
  obtain ⟨g, hg, h, hh, -, -, hd, -, hs⟩ := exists_reduced Γ hΓ
  let φ : Site →+ Γ :=
    { toFun := fun z => ⟨z.1 • g + z.2 • h, Γ.add_mem (Γ.zsmul_mem hg _) (Γ.zsmul_mem hh _)⟩
      map_zero' := by apply Subtype.ext; simp
      map_add' := fun z w => by
        apply Subtype.ext
        simp only [Prod.fst_add, Prod.snd_add, add_smul, AddSubgroup.coe_add]
        abel }
  refine ⟨AddEquiv.ofBijective φ ⟨(injective_iff_map_eq_zero φ).mpr fun z hz => ?_, fun p => ?_⟩⟩
  · have h0 : z.1 • g + z.2 • h = 0 := congrArg Subtype.val hz
    have h1 : z.1 * g.1 + z.2 * h.1 = 0 := by have := congrArg Prod.fst h0; simpa using this
    have h2 : z.1 * g.2 + z.2 * h.2 = 0 := by have := congrArg Prod.snd h0; simpa using this
    have e1 : z.1 * dt g h = 0 := by unfold dt; linear_combination h.2 * h1 - h.1 * h2
    have e2 : z.2 * dt g h = 0 := by unfold dt; linear_combination g.1 * h2 - g.2 * h1
    exact Prod.ext ((mul_eq_zero.mp e1).resolve_right hd) ((mul_eq_zero.mp e2).resolve_right hd)
  · obtain ⟨i, j, hij⟩ := hs p.1 p.2
    exact ⟨(i, j), Subtype.ext hij.symm⟩

section
variable {Γ : AddSubgroup Site} (φ : Site ≃+ Γ) {S : Finset Site} (hS : Reps Γ S)

/-- The sites in `K × K` periods. -/
def blkS (φ : Site ≃+ Γ) (S : Finset Site) (K : ℕ) : Finset Site := (S ×ˢ box0 K).image fun q => q.1 + (φ q.2).1

include hS in
lemma mem_blkS {K : ℕ} (s : S) (z : Site) : s.1 + (φ z).1 ∈ blkS φ S K ↔ z ∈ box0 K := by
  unfold blkS
  rw [Finset.mem_image]
  constructor
  · rintro ⟨⟨t, w⟩, hq, h⟩
    rw [Finset.mem_product] at hq
    have h1 : eS hS (⟨t, hq.1⟩, φ w) = eS hS (s, φ z) := h
    have h2 := (eS hS).injective h1
    rw [← φ.injective (congrArg Prod.snd h2)]; exact hq.2
  · exact fun h => ⟨(s.1, z), Finset.mem_product.mpr ⟨s.2, h⟩, rfl⟩

/-- The labels of the sites in a block. -/
noncomputable def blkE (K : ℕ) : S × box0 K ≃ blkS φ S K := Equiv.ofBijective
  (fun q => ⟨q.1.1 + (φ q.2.1).1, (mem_blkS φ hS q.1 q.2.1).mpr q.2.2⟩) (by
    constructor
    · rintro ⟨s, z⟩ ⟨t, w⟩ h
      have h1 : eS hS (s, φ z) = eS hS (t, φ w) := congrArg Subtype.val h
      have h2 := (eS hS).injective h1
      have h3 := Prod.ext_iff.mp h2
      exact Prod.ext h3.1 (Subtype.ext (φ.injective h3.2))
    · rintro ⟨p, hp⟩
      unfold blkS at hp
      obtain ⟨⟨s, z⟩, hq, rfl⟩ := Finset.mem_image.mp hp
      rw [Finset.mem_product] at hq
      exact ⟨(⟨s, hq.1⟩, ⟨z, hq.2⟩), rfl⟩)

include hS in
lemma card_blkS (K : ℕ) : (blkS φ S K).card = S.card * K ^ 2 := by
  have := Fintype.card_congr (blkE φ hS K)
  rw [Fintype.card_prod, Fintype.card_coe, Fintype.card_coe, Fintype.card_coe, card_box0] at this
  exact this.symm

include hS in
/-- Sums over the outside of a block. -/
lemma tsum_blkS {h : Site → ℝ} (hh : Summable h) (K : ℕ) : ∑' p : {p : Site // p ∉ blkS φ S K}, h p.1 =
    ∑ s : S, ∑' w : {w : Site // w ∉ box0 K}, h (s.1 + (φ w.1).1) := by
  have sr : ∀ s : S, Summable fun p : Γ => h (s.1 + p.1) := fun s =>
    (((Equiv.addLeft s.1).summable_iff (f := h)).mpr hh).subtype (Γ : Set Site)
  have sw : ∀ s : S, Summable fun w : Site => h (s.1 + (φ w).1) := fun s =>
    (φ.toEquiv.summable_iff (f := fun p : Γ => h (s.1 + p.1))).mpr (sr s)
  have h1 : ∑' p, h p = ∑ s : S, ∑' w : Site, h (s.1 + (φ w).1) := by
    have h2 := (sum_reps hS (G := fun s p => h (s.1 + p.1)) sr).tsum_eq
    have h3 : ∀ q : Site, ((eS hS).symm q).1.1 + ((eS hS).symm q).2.1 = q := fun q => (eS hS).apply_symm_apply q
    simp_rw [h3] at h2
    rw [h2]
    exact Finset.sum_congr rfl fun s _ => (φ.toEquiv.tsum_eq fun p : Γ => h (s.1 + p.1)).symm
  rw [tsum_notMem hh, h1]
  have h4 : ∑ p : blkS φ S K, h p.1 = ∑ s : S, ∑ w : box0 K, h (s.1 + (φ w.1).1) := by
    rw [← Fintype.sum_prod_type', ← (blkE φ hS K).sum_comp]; rfl
  rw [h4, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun s _ => (tsum_notMem (sw s) (box0 K)).symm

/-- The configuration `X`, repeated in `K × K` periods and shifted by `-τ`. -/
noncomputable def blkX (ℓ : ℝ) {κ : Type*} (X : κ → Plane) (τ : Plane) (K : ℕ) : κ × box0 K → Plane := fun q =>
  X q.1 + triPoint ℓ (φ q.2.1).1 - τ

variable {m n ℓ : ℝ} (hn : 2 < n) (hm : n < m) (hℓ : 0 < ℓ)
include hn hm hℓ hS

/-- **The energy of blocks.** -/
theorem HB_blk {κ : Type} [Fintype κ] (X : κ → Plane) (τ : Plane) :
    Tendsto (fun K : ℕ => HB m n ℓ (blkS φ S K) (blkX φ ℓ X τ K) / (K : ℝ) ^ 2) atTop (𝓝 (torusEnergy m n ℓ Γ X)) := by
  set f : κ → κ → Site → ℝ := fun i j v => pot m n (X i - X j + triPoint ℓ (φ v).1) with hf
  set g : κ → S → Site → ℝ := fun i s v => pot m n (X i - τ - triPoint ℓ s.1 + triPoint ℓ (φ v).1) with hg
  have sφ : ∀ z : Plane, Summable fun v : Site => pot m n (z + triPoint ℓ (φ v).1) := fun z =>
    (φ.toEquiv.summable_iff (f := fun p : Γ => pot m n (z + triPoint ℓ p.1))).mpr
      ((summable_V_add hn hm hℓ z).subtype (Γ : Set Site))
  have hφ : ∀ z w : Site, triPoint ℓ (φ (z - w)).1 = triPoint ℓ (φ z).1 - triPoint ℓ (φ w).1 := fun z w => by
    rw [map_sub, AddSubgroup.coe_sub, triPoint_sub']
  have e1 : ∀ K : ℕ, HB m n ℓ (blkS φ S K) (blkX φ ℓ X τ K) = 1 / 2 * ∑ i, ∑ j, ∑ z ∈ box0 K, ∑ w ∈ box0 K, f i j (z - w) +
      ∑ i, ∑ s, ∑ z ∈ box0 K, ∑' w : {w : Site // w ∉ box0 K}, g i s (z - w.1) := fun K => by
    unfold HB
    congr 1
    · congr 1
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_comm' (s := Finset.univ) (t := fun _ => box0 K) (t' := box0 K) (s' := fun _ => Finset.univ) (by simp),
        ← Finset.sum_coe_sort (box0 K)]
      refine Finset.sum_congr rfl fun z _ => ?_
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← Finset.sum_coe_sort (box0 K)]
      refine Finset.sum_congr rfl fun w _ => ?_
      simp only [hf, blkX, hφ, pot]
      congr 2; abel
    · rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_comm' (s := Finset.univ) (t := fun _ => box0 K) (t' := box0 K) (s' := fun _ => Finset.univ) (by simp),
        ← Finset.sum_coe_sort (box0 K)]
      refine Finset.sum_congr rfl fun z _ => ?_
      rw [tsum_blkS φ hS (h := fun p => Gen.V m n ‖blkX φ ℓ X τ K (i, z) - triPoint ℓ p‖) (summable_V hn hm hℓ _) K]
      refine Finset.sum_congr rfl fun s _ => tsum_congr fun w => ?_
      simp only [hg, blkX, hφ, pot, triPoint_add']
      congr 2; abel
  have l1 : ∀ i j, Tendsto (fun K : ℕ => (∑ z ∈ box0 K, ∑ w ∈ box0 K, f i j (z - w)) / (K : ℝ) ^ 2) atTop (𝓝 (∑' v, f i j v)) :=
    fun i j => near_box (sφ _)
  have l2 : ∀ i s, Tendsto (fun K : ℕ => (∑ z ∈ box0 K, ∑' w : {w : Site // w ∉ box0 K}, g i s (z - w.1)) / (K : ℝ) ^ 2) atTop (𝓝 0) :=
    fun i s => far_box (sφ _)
  have l3 := ((tendsto_finsetSum Finset.univ fun i _ => tendsto_finsetSum Finset.univ fun j _ => l1 i j).const_mul (1 / 2)).add
    (tendsto_finsetSum Finset.univ fun i _ => tendsto_finsetSum Finset.univ fun s _ => l2 i s)
  have e2 : torusEnergy m n ℓ Γ X = 1 / 2 * ∑ i, ∑ j, ∑' v, f i j v + ∑ _i : κ, ∑ _s : S, (0 : ℝ) := by
    simp only [Finset.sum_const_zero, add_zero]
    unfold torusEnergy
    congr 1
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [← (φ.toEquiv.trans (Equiv.neg Γ)).tsum_eq]
    refine tsum_congr fun v => ?_
    simp only [hf]
    congr 1
    have h1 : triPoint ℓ ((φ.toEquiv.trans (Equiv.neg Γ)) v).1 = -triPoint ℓ (φ v).1 := by
      have := triPoint_sub' ℓ 0 (φ v).1
      rw [triPoint_zero', zero_sub, zero_sub] at this
      exact this
    rw [h1]; abel
  rw [e2]
  refine l3.congr fun K => ?_
  rw [e1, add_div, mul_div_assoc, Finset.sum_div, Finset.sum_div]
  simp only [Finset.sum_div]

/-- The energy of the sites in a block. -/
lemma HB_blk_sites : Tendsto (fun K : ℕ => HB m n ℓ (blkS φ S K) (sites ℓ (blkS φ S K)) / (K : ℝ) ^ 2) atTop
    (𝓝 (torusEnergy m n ℓ Γ (sites ℓ S))) := by
  refine (HB_blk φ hS hn hm hℓ (sites ℓ S) 0).congr fun K => ?_
  rw [← HB_comp m n ℓ (blkS φ S K) (blkE φ hS K) (sites ℓ (blkS φ S K))]
  congr 2
  funext q
  simp only [blkX, sub_zero, Function.comp_apply, sites]
  exact (triPoint_add' ℓ _ _).symm

end

end LJ.Low