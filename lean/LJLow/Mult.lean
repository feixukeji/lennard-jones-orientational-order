import LJLow.Cells
import LJLow.Mf

/-!
# Several particles in a small cell (Lemma 16.4)

`n_c` is the number of particles in the cell `c` and `m_c = max(n_c² - 1, 0)`.  For weights `𝒢 ω e^{β ∑ η_c m_c}`, where `𝒢` depends only on
the occupied cells and `0 ≤ η ≤ 2 A₀`, the mean value of `m_c` is at most `β⁻¹ e^{-β}`.

The proof is an induction on the set `T` of the cells which may contain several particles.  If all particles but one are removed from the
cell `c`, the loss of attraction is at most `½ ∑ (m_c + m_{c'}) v_{cc'}`.  The part with `m_c` is compensated by the repulsion inside `c`, the
other one changes `η_{c'}` into `η_{c'} + ½ v_{cc'}`, and `T` into `T \ c`.  As every cell is removed from `T` at most once, `η` increases
by at most `½ A₀` in all steps together.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace LJ.Low

open LJ LJ.LowStatement

/-- `V` is decreasing on `(0, 1]`. -/
lemma Jn.V_anti {m n r s : ℝ} (hn : 0 < n) (hm : n < m) (hr : 0 < r) (hrs : r ≤ s) (hs : s ≤ 1) : Gen.V m n s ≤ Gen.V m n r := by
  have hs0 : 0 < s := by linarith
  set v := r ^ (-n) with hv
  set u := s ^ (-n) with hu
  have hv0 : 0 < v := Real.rpow_pos_of_pos hr _
  have hu0 : 0 < u := Real.rpow_pos_of_pos hs0 _
  have hu1 : 1 ≤ u := Real.one_le_rpow_of_pos_of_le_one_of_nonpos hs0 hs (by linarith)
  have huv : u ≤ v := Real.rpow_le_rpow_of_nonpos hr hrs (by linarith)
  have hp : 1 ≤ m / n := by rw [le_div_iff₀ hn]; linarith
  have e : ∀ t : ℝ, 0 < t → t ^ (-m) = (t ^ (-n)) ^ (m / n) := fun t ht => by
    rw [← Real.rpow_mul ht.le]; congr 1; field_simp
  have h1 := one_add_mul_self_le_rpow_one_add (s := v / u - 1) (by have := div_pos hv0 hu0; linarith) hp
  rw [add_sub_cancel, Real.div_rpow hv0.le hu0.le] at h1
  have h2 : 0 < u ^ (m / n) := Real.rpow_pos_of_pos hu0 _
  rw [le_div_iff₀ h2] at h1
  have h3 : u ≤ u ^ (m / n) := by
    calc u = u ^ (1 : ℝ) := (Real.rpow_one u).symm
      _ ≤ u ^ (m / n) := Real.rpow_le_rpow_of_exponent_le hu1 hp
  have h4 : u * (v / u - 1) ≤ u ^ (m / n) * (v / u - 1) := mul_le_mul_of_nonneg_right h3 (by rw [sub_nonneg, le_div_iff₀ hu0]; linarith)
  have h5 : u * (v / u - 1) = v - u := by field_simp
  have h7 : m * (v - u) ≤ n * (v ^ (m / n) - u ^ (m / n)) := by
    have h6 := mul_le_mul_of_nonneg_left h4 (show 0 ≤ m by linarith)
    rw [h5] at h6
    have h8 := mul_le_mul_of_nonneg_left h1 hn.le
    have h9 : n * ((1 + m / n * (v / u - 1)) * u ^ (m / n)) = n * u ^ (m / n) + m * (u ^ (m / n) * (v / u - 1)) := by field_simp
    linarith
  unfold Gen.V
  refine div_le_div_of_nonneg_right ?_ (by linarith)
  rw [e s hs0, e r hr]
  linarith

namespace Mu

variable {M : ℕ}

/-- The number of particles in a cell. -/
noncomputable def nc (M : ℕ) (X : Finset Plane) (c : ℤ × ℤ) : ℕ := (X.filter fun z => cellIx M z = c).card

/-- `m_c = max(n_c² - 1, 0)`. -/
noncomputable def mc (M : ℕ) (X : Finset Plane) (c : ℤ × ℤ) : ℝ := max ((nc M X c : ℝ) ^ 2 - 1) 0

lemma mc_nonneg (X : Finset Plane) (c : ℤ × ℤ) : 0 ≤ mc M X c := le_max_right _ _

lemma mc_eq_zero {X : Finset Plane} {c : ℤ × ℤ} (h : nc M X c ≤ 1) : mc M X c = 0 := by
  have h' : (nc M X c : ℝ) ≤ 1 := by exact_mod_cast h
  have h0 : (0 : ℝ) ≤ nc M X c := Nat.cast_nonneg _
  exact max_eq_right (by nlinarith)

lemma mc_eq {X : Finset Plane} {c : ℤ × ℤ} (h : 1 ≤ nc M X c) : mc M X c = (nc M X c : ℝ) ^ 2 - 1 := by
  have h' : (1 : ℝ) ≤ nc M X c := by exact_mod_cast h
  exact max_eq_left (by nlinarith)

lemma one_le_mc {X : Finset Plane} {c : ℤ × ℤ} (h : 2 ≤ nc M X c) : 1 ≤ mc M X c := by
  have h' : (2 : ℝ) ≤ nc M X c := by exact_mod_cast h
  rw [mc_eq (by omega)]; nlinarith

lemma nc_le (X : Finset Plane) (c : ℤ × ℤ) : (nc M X c : ℝ) ≤ 1 + mc M X c := by
  rcases Nat.lt_or_ge (nc M X c) 1 with h | h
  · have : nc M X c = 0 := by omega
    rw [this]; push_cast; linarith [mc_nonneg (M := M) X c]
  · have h' : (1 : ℝ) ≤ nc M X c := by exact_mod_cast h
    rw [mc_eq h]; nlinarith

lemma measurable_cellIx (M : ℕ) : Measurable (cellIx M) := by
  unfold cellIx
  refine Measurable.prodMk (Int.measurable_floor.comp ?_) (Int.measurable_floor.comp ?_)
  · exact measurable_const.mul (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.measurable
  · exact measurable_const.mul (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.measurable

/-- The union of a set of cells. -/
def regC (M : ℕ) (S : Set (ℤ × ℤ)) : Set Plane := {z | cellIx M z ∈ S}

lemma measurableSet_regC (S : Set (ℤ × ℤ)) : MeasurableSet (regC M S) := measurable_cellIx M (Set.to_countable S).measurableSet

lemma MF.nc (c : ℤ × ℤ) : MF fun X => (nc M X c : ℝ) := by
  classical
  have h := MF.sum (g := fun z : Plane => if cellIx M z = c then (1 : ℝ) else 0)
    (Measurable.ite (measurable_cellIx M (measurableSet_singleton c)) measurable_const measurable_const)
  have e : ∀ X : Finset Plane, (Mu.nc M X c : ℝ) = ∑ z ∈ X, if cellIx M z = c then (1 : ℝ) else 0 := fun X => by
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_one]; rfl
  simp_rw [e]; exact h

lemma MF.mc (c : ℤ × ℤ) : MF fun X => mc M X c := fun k => ((((MF.nc c) k).pow_const 2).sub_const 1).max measurable_const

section
variable {X Y R : Finset Plane} {c : ℤ × ℤ}

lemma nc_union_same (hY : ∀ z ∈ Y, cellIx M z = c) (hR : ∀ z ∈ R, cellIx M z ≠ c) : nc M (Y ∪ R) c = Y.card := by
  unfold nc; congr 1; ext z
  rw [Finset.mem_filter, Finset.mem_union]
  exact ⟨fun ⟨h, h'⟩ => h.resolve_right fun h1 => hR z h1 h', fun h => ⟨Or.inl h, hY z h⟩⟩

lemma nc_union_other (hY : ∀ z ∈ Y, cellIx M z = c) {c' : ℤ × ℤ} (hc : c' ≠ c) : nc M (Y ∪ R) c' = nc M R c' := by
  unfold nc; congr 1; ext z
  rw [Finset.mem_filter, Finset.mem_filter, Finset.mem_union]
  exact ⟨fun ⟨h, h'⟩ => ⟨h.resolve_left fun h1 => hc (h' ▸ hY z h1), h'⟩, fun h => ⟨Or.inr h.1, h.2⟩⟩

lemma image_union_same (hY : ∀ z ∈ Y, cellIx M z = c) {y : Plane} (hy : y ∈ Y) : (Y ∪ R).image (cellIx M) = ({y} ∪ R).image (cellIx M) := by
  rw [Finset.image_union, Finset.image_union]
  congr 1
  ext d
  simp only [Finset.mem_image, Finset.mem_singleton]
  exact ⟨fun ⟨z, hz, h⟩ => ⟨y, rfl, by rw [hY y hy, ← h, hY z hz]⟩, fun ⟨z, hz, h⟩ => ⟨y, hy, hz ▸ h⟩⟩

end

/-! ### The constant `A₀` -/

lemma summable_row {n : ℝ} (hn : 3 < n) (hn12 : n < 12) (hM : 2 ≤ M) :
    Summable fun w : ℤ × ℤ => if w = 0 then 0 else (1 + cellNorm M w) * attr n M 0 w := by
  have h := Cl.summable_attr (M := M) (q := 1) (by linarith) hn12 zero_le_one (by linarith) hM
  simp only [Real.rpow_one] at h
  have h0 : ∀ w, 0 ≤ (1 + cellNorm M w) * attr n M 0 w := fun w => mul_nonneg (by linarith [Cl.cellNorm_nonneg M w]) (Cl.attr_nonneg _ _ _)
  exact Summable.of_nonneg_of_le (fun w => by split_ifs; exacts [le_refl _, h0 w]) (fun w => by split_ifs; exacts [h0 w, le_refl _]) h

lemma one_le_attrSum (n : ℝ) (M : ℕ) : 1 ≤ attrSum n M := by
  unfold attrSum
  have : 0 ≤ ∑' w : ℤ × ℤ, if w = 0 then 0 else (1 + cellNorm M w) * attr n M 0 w := tsum_nonneg fun w => by
    split_ifs; exacts [le_refl _, mul_nonneg (by linarith [Cl.cellNorm_nonneg M w]) (Cl.attr_nonneg _ _ _)]
  linarith

/-- `∑_{c'} v_{cc'} ≤ A₀`. -/
lemma sum_attr_le {n : ℝ} (hn : 3 < n) (hn12 : n < 12) (hM : 2 ≤ M) (c : ℤ × ℤ) (S : Finset (ℤ × ℤ)) : ∑ c' ∈ S, attr n M c c' ≤ attrSum n M := by
  classical
  have h1 : ∑ c' ∈ S, attr n M c c' ≤ attr n M c c + ∑ c' ∈ S.erase c, attr n M c c' := by
    by_cases hc : c ∈ S
    · rw [Finset.add_sum_erase S _ hc]
    · rw [Finset.erase_eq_of_notMem hc]; linarith [Cl.attr_nonneg (M := M) n c c]
  have h2 := Cl.attr_le_one (M := M) (by linarith : 0 < n) hn12 c c
  have h3 : ∑ c' ∈ S.erase c, attr n M c c' ≤ ∑' w : ℤ × ℤ, if w = 0 then 0 else (1 + cellNorm M w) * attr n M 0 w := by
    have h4 : ∑ c' ∈ S.erase c, attr n M c c' ≤ ∑ w ∈ (S.erase c).image (· - c), if w = 0 then 0 else (1 + cellNorm M w) * attr n M 0 w := by
      rw [Finset.sum_image fun a _ b _ h => sub_left_injective h]
      refine Finset.sum_le_sum fun c' hc' => ?_
      rw [ite_eq_right (sub_ne_zero.mpr (Finset.ne_of_mem_erase hc')), Cl.attr_eq]
      have := Cl.attr_nonneg (M := M) n 0 (c' - c)
      nlinarith [Cl.cellNorm_nonneg M (c' - c)]
    refine h4.trans ((summable_row hn hn12 hM).sum_le_tsum _ fun w _ => ?_)
    split_ifs; exacts [le_refl _, mul_nonneg (by linarith [Cl.cellNorm_nonneg M w]) (Cl.attr_nonneg _ _ _)]
  unfold attrSum
  linarith

/-! ### Collapse of one cell -/

section
variable {n : ℝ} (hn : 3 < n) (hn12 : n < 12) (hM : GoodCells n M)
include hn hn12 hM

lemma EF_cell {Y : Finset Plane} {c : ℤ × ℤ} (hY : ∀ z ∈ Y, cellIx M z = c) :
    20 * attrSum n M * ((Y.card : ℝ) * (Y.card - 1)) ≤ EF 12 n Y := by
  classical
  have hM0 : 0 < M := by have := hM.1; omega
  have hMr : (4 : ℝ) ≤ M := by exact_mod_cast hM.1
  have h1 : ∀ x ∈ Y, ∀ y ∈ Y, x ≠ y → 40 * attrSum n M ≤ Gen.V 12 n ‖x - y‖ := fun x hx y hy hne => by
    refine hM.2.trans (Jn.V_anti (by linarith) hn12 (norm_pos_iff.mpr (sub_ne_zero.mpr hne)) ?_ ?_)
    · have a := (Cl.mem_cell hM0).mpr (hY x hx)
      have b := (Cl.mem_cell hM0).mpr (hY y hy)
      have e : ∀ t : ℝ, (t + 1) / M = t / M + 1 / M := fun t => add_div _ _ _
      refine Jn.norm_le_coord (a := 1 / M) (b := 1 / M) (by positivity) ?_ ?_ ?_
      · rw [PiLp.sub_apply, abs_le]; have h1 := a.1; have h2 := b.1; rw [e] at h1 h2; constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
      · rw [PiLp.sub_apply, abs_le]; have h1 := a.2; have h2 := b.2; rw [e] at h1 h2; constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
      · have e2 : (√2 / (M : ℝ)) ^ 2 = 2 / (M : ℝ) ^ 2 := by rw [div_pow, Real.sq_sqrt (by norm_num)]
        rw [e2, div_pow]; exact le_of_eq (by ring)
    · rw [div_le_one (by linarith)]
      have : √2 ≤ 2 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
      linarith
  have h2 : ∀ x ∈ Y, ((Y.card : ℝ) - 1) * (40 * attrSum n M) ≤ ∑ y ∈ Y, Gen.V 12 n ‖x - y‖ := fun x hx => by
    rw [← Finset.add_sum_erase Y _ hx, sub_self, V_zero (by linarith) hn12, zero_add]
    have h3 := Finset.card_nsmul_le_sum (Y.erase x) (fun y => Gen.V 12 n ‖x - y‖) (40 * attrSum n M)
      fun y hy => h1 x hx y (Finset.mem_of_mem_erase hy) (Finset.ne_of_mem_erase hy).symm
    rw [nsmul_eq_mul, Finset.card_erase_of_mem hx, Nat.cast_sub (Finset.card_pos.mpr ⟨x, hx⟩), Nat.cast_one] at h3
    exact h3
  have h3 := Finset.card_nsmul_le_sum Y (fun x => ∑ y ∈ Y, Gen.V 12 n ‖x - y‖) _ h2
  rw [nsmul_eq_mul] at h3
  unfold EF
  linarith

lemma cW_ge {Y' R : Finset Plane} {c : ℤ × ℤ} (hY : ∀ z ∈ Y', cellIx M z = c) {S : Finset (ℤ × ℤ)} (hR : ∀ z ∈ R, cellIx M z ∈ S) :
    -((Y'.card : ℝ) * ∑ c' ∈ S, nc M R c' * attr n M c c') ≤ Jn.cW 12 n Y' R := by
  classical
  have hM0 : 0 < M := by have := hM.1; omega
  have h1 : ∀ x ∈ Y', -(∑ c' ∈ S, nc M R c' * attr n M c c') ≤ ∑ r ∈ R, Gen.V 12 n ‖x - r‖ := fun x hx => by
    have h2 : ∑ c' ∈ S, (nc M R c' : ℝ) * attr n M c c' = ∑ r ∈ R, attr n M c (cellIx M r) := by
      rw [← Finset.sum_fiberwise_of_maps_to hR]
      refine Finset.sum_congr rfl fun c' _ => ?_
      rw [Finset.sum_congr rfl fun r hr => show attr n M c (cellIx M r) = attr n M c c' by rw [(Finset.mem_filter.mp hr).2],
        Finset.sum_const, nsmul_eq_mul]; rfl
    rw [h2, ← Finset.sum_neg_distrib]
    exact Finset.sum_le_sum fun r _ => Cl.neg_attr_le (by linarith) hn12 ((Cl.mem_cell hM0).mpr (hY x hx)) ((Cl.mem_cell hM0).mpr rfl)
  have h3 := Finset.card_nsmul_le_sum Y' (fun x => ∑ r ∈ R, Gen.V 12 n ‖x - r‖) _ h1
  rw [nsmul_eq_mul] at h3
  unfold Jn.cW
  linarith

/-- The energy of the removed particles. -/
lemma collapse {Y R : Finset Plane} {c : ℤ × ℤ} (hY : ∀ z ∈ Y, cellIx M z = c) (hRc : ∀ z ∈ R, cellIx M z ≠ c) {S : Finset (ℤ × ℤ)}
    (hR : ∀ z ∈ R, cellIx M z ∈ S) {y : Plane} (hy : y ∈ Y) (hk : 2 ≤ Y.card) :
    EF 12 n ({y} ∪ R) + 20 * attrSum n M * ((Y.card : ℝ) * (Y.card - 1)) - 1 / 2 * attrSum n M * ((Y.card : ℝ) ^ 2 - 1) -
      ∑ c' ∈ S, 1 / 2 * attr n M c c' * mc M R c' ≤ EF 12 n (Y ∪ R) := by
  classical
  have hdis : ∀ Y' ⊆ Y, Disjoint Y' R := fun Y' h => Finset.disjoint_left.mpr fun z h1 h2 => hRc z h2 (hY z (h h1))
  have hysub : ({y} : Finset Plane) ⊆ Y := Finset.singleton_subset_iff.mpr hy
  have e1 : Y = {y} ∪ Y.erase y := by rw [← Finset.insert_eq, Finset.insert_erase hy]
  have e2 : Jn.cW 12 n Y R = Jn.cW 12 n {y} R + Jn.cW 12 n (Y.erase y) R := by
    conv_lhs => rw [e1]
    exact Jn.cW_union_left _ _ (Finset.disjoint_singleton_left.mpr (Finset.notMem_erase _ _)) _
  have e3 : EF 12 n {y} = 0 := by unfold EF; simp [Gen.V, Real.zero_rpow (show -n ≠ 0 by linarith)]
  rw [Jn.EF_union_eq _ _ (hdis _ hysub), Jn.EF_union_eq _ _ (hdis _ (Finset.Subset.refl _)), e2, e3]
  have h1 := EF_cell hn hn12 hM hY
  have h2 := cW_ge hn hn12 hM (fun z hz => hY z (Finset.mem_of_mem_erase hz)) hR (Y' := Y.erase y)
  have hk' : (2 : ℝ) ≤ Y.card := by exact_mod_cast hk
  rw [Finset.card_erase_of_mem hy, Nat.cast_sub (by omega), Nat.cast_one, Finset.mul_sum] at h2
  have h3 : ∑ c' ∈ S, ((Y.card : ℝ) - 1) * (nc M R c' * attr n M c c') ≤
      ∑ c' ∈ S, (1 / 2 * ((Y.card : ℝ) ^ 2 - 1) * attr n M c c' + 1 / 2 * attr n M c c' * mc M R c') := by
    refine Finset.sum_le_sum fun c' _ => ?_
    have h4 := Cl.attr_nonneg (M := M) n c c'
    have h5 : ((Y.card : ℝ) - 1) * nc M R c' ≤ 1 / 2 * ((Y.card : ℝ) ^ 2 - 1) + 1 / 2 * mc M R c' := by
      rcases Nat.lt_or_ge (nc M R c') 1 with h | h
      · have h6 : nc M R c' = 0 := by omega
        rw [h6]; push_cast; nlinarith [mc_nonneg (M := M) R c']
      · have h' : (1 : ℝ) ≤ nc M R c' := by exact_mod_cast h
        rw [mc_eq h]; nlinarith [sq_nonneg ((Y.card : ℝ) - nc M R c')]
    have := mul_le_mul_of_nonneg_right h5 h4
    linarith
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at h3
  rw [← Finset.mul_sum] at h2
  have h4 := mul_le_mul_of_nonneg_left (sum_attr_le (M := M) hn hn12 (by have := hM.1; omega) c S) (show 0 ≤ 1 / 2 * ((Y.card : ℝ) ^ 2 - 1) by nlinarith)
  linarith

end

/-! ### Integrals over one cell -/

lemma lint_first {C : Set Plane} (hC : MeasurableSet C) {g : Plane → ℝ≥0∞} (hg : Measurable g) (j : ℕ) :
    ∫⁻ x in {x : Fin (j + 1) → Plane | ∀ i, x i ∈ C}, g (x 0) = (∫⁻ z in C, g z) * volume C ^ j := by
  have h := volume_preserving_piFinSuccAbove (fun _ : Fin (j + 1) => Plane) 0
  have h1 := h.setLIntegral_comp_preimage_emb (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (j + 1) => Plane) 0).measurableEmbedding
    (fun p => g p.1) (C ×ˢ {x : Fin j → Plane | ∀ i, x i ∈ C})
  have h2 : ∫⁻ p in C ×ˢ {x : Fin j → Plane | ∀ i, x i ∈ C}, g p.1 ∂(volume.prod volume) = (∫⁻ z in C, g z) * volume C ^ j := by
    rw [← Measure.prod_restrict]
    have h3 := lintegral_prod_mul (μ := volume.restrict C) (ν := volume.restrict {x : Fin j → Plane | ∀ i, x i ∈ C}) hg.aemeasurable
      (aemeasurable_const (b := (1 : ℝ≥0∞)))
    simp only [mul_one] at h3
    rw [h3, setLIntegral_const, one_mul, volume_pi_const, Fintype.card_fin]
  rw [← h2]
  rw [Measure.volume_eq_prod] at h1
  refine Eq.trans ?_ h1
  have e : {x : Fin (j + 1) → Plane | ∀ i, x i ∈ C} = (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (j + 1) => Plane) 0) ⁻¹'
      (C ×ˢ {x : Fin j → Plane | ∀ i, x i ∈ C}) := by
    ext x
    exact ⟨fun hx => ⟨hx 0, fun i => hx _⟩, fun hx => Fin.forall_fin_succ.mpr ⟨hx.1, fun i => by
      have := hx.2 i; exact this⟩⟩
  rw [e]
  rfl

lemma cI_cell_le {C : Set Plane} (hC : MeasurableSet C) (hv : volume C ≤ 1) {H H' : Finset Plane → ℝ≥0∞} (hH' : MF H') {a : ℕ → ℝ≥0∞}
    (h0 : ∀ Y : Finset Plane, (Y : Set Plane) ⊆ C → Y.card ≤ 1 → H Y = 0)
    (h : ∀ Y : Finset Plane, (Y : Set Plane) ⊆ C → 2 ≤ Y.card → ∀ y ∈ Y, H Y ≤ a Y.card * H' {y}) : cI C H ≤ (∑' k, a k) * cI C H' := by
  have hg : Measurable fun z : Plane => H' {z} := by
    have := (hH' 1).comp (Measurable.of_eval (f := fun z : Plane => fun _ : Fin 1 => z) fun _ => measurable_id)
    have e : ∀ z : Plane, im (fun _ : Fin 1 => z) = {z} := fun z => by ext w; rw [mem_im, Finset.mem_singleton]; exact ⟨fun ⟨_, h⟩ => h.symm, fun h => ⟨0, h.symm⟩⟩
    simpa only [Function.comp_def, e] using this
  have h1 : ∫⁻ z in C, H' {z} ≤ cI C H' := by
    have h2 := lint_first hC hg 0
    rw [pow_zero, mul_one] at h2
    rw [← h2]
    refine le_trans (le_of_eq ?_) (ENNReal.le_tsum 1)
    rw [Nat.factorial_one, Nat.cast_one, inv_one, one_mul]
    unfold cT
    refine lintegral_congr fun x => ?_
    congr 1
  unfold cI at *
  rw [← ENNReal.tsum_mul_right]
  refine ENNReal.tsum_le_tsum fun k => ?_
  refine le_trans ?_ (mul_le_mul_right h1 _)
  have hfac : ((k.factorial : ℝ≥0∞))⁻¹ ≤ 1 := ENNReal.inv_le_one.mpr (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr k.factorial_ne_zero)
  refine (mul_le_mul_left hfac _).trans ?_
  rw [one_mul]
  unfold cT
  have hsub : ∀ x : Fin k → Plane, (∀ i, x i ∈ C) → ((im x : Finset Plane) : Set Plane) ⊆ C := fun x hx z hz => by
    obtain ⟨i, rfl⟩ := mem_im.mp (Finset.mem_coe.mp hz); exact hx i
  rcases Nat.lt_or_ge k 2 with hk | hk
  · refine le_of_eq_of_le ?_ zero_le
    rw [setLIntegral_congr_fun (measurableSet_pi hC) fun x hx => h0 (im x) (hsub x hx) ((card_im_le x).trans (by rw [Fintype.card_fin]; omega))]
    simp
  · obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    have hinj : ∀ᵐ x : Fin (j + 1) → Plane, Function.Injective x := by
      rw [ae_iff]; exact volume_not_injective
    have h2 : ∫⁻ x in {x : Fin (j + 1) → Plane | ∀ i, x i ∈ C}, H (im x) ≤ ∫⁻ x in {x : Fin (j + 1) → Plane | ∀ i, x i ∈ C}, a (j + 1) * H' {x 0} := by
      refine setLIntegral_mono_ae' (measurableSet_pi hC) ?_
      filter_upwards [hinj] with x hx hxC
      have hc : (im x).card = j + 1 := by rw [card_im hx, Fintype.card_fin]
      have := h (im x) (hsub x hxC) (by omega) (x 0) (mem_im.mpr ⟨0, rfl⟩)
      rwa [hc] at this
    refine h2.trans ?_
    have hg0 : Measurable fun x : Fin (j + 1) → Plane => H' {x 0} := hg.comp (measurable_pi_apply 0)
    rw [lintegral_const_mul _ hg0, lint_first hC hg]
    refine mul_le_mul_right ?_ _
    calc (∫⁻ z in C, H' {z}) * volume C ^ j ≤ (∫⁻ z in C, H' {z}) * 1 := mul_le_mul_right (pow_le_one₀ zero_le hv) _
      _ = _ := mul_one _

/-! ### The induction -/

section
variable {n : ℝ} (hn : 3 < n) (hn12 : n < 12) (hM : GoodCells n M) (S : Finset (ℤ × ℤ)) (𝒢 : Finset (ℤ × ℤ) → ℝ≥0∞)

/-- The exponent `μ #X - E(X) + ∑ η_c m_c`. -/
noncomputable def Ue (n : ℝ) (M : ℕ) (μ : ℝ) (S : Finset (ℤ × ℤ)) (η : ℤ × ℤ → ℝ) (X : Finset Plane) : ℝ :=
  μ * X.card - EF 12 n X + ∑ c ∈ S, η c * mc M X c

open Classical in
/-- The weights, restricted to the configurations with at most one particle in each cell outside `T`. -/
noncomputable def We (n : ℝ) (M : ℕ) (β μ : ℝ) (S : Finset (ℤ × ℤ)) (𝒢 : Finset (ℤ × ℤ) → ℝ≥0∞) (η : ℤ × ℤ → ℝ) (T : Finset (ℤ × ℤ)) (X : Finset Plane) : ℝ≥0∞ :=
  if ∀ c ∈ S, c ∉ T → nc M X c ≤ 1 then 𝒢 (X.image (cellIx M)) * ENNReal.ofReal (Real.exp (β * Ue n M μ S η X)) else 0

lemma MF.Ue (μ : ℝ) (η : ℤ × ℤ → ℝ) : MF (Ue n M μ S η) := fun k => by
  unfold Mu.Ue
  exact ((measurable_const.mul (MF.card k)).sub (MF.EF 12 n k)).add (Finset.measurable_sum _ fun c _ => measurable_const.mul (MF.mc c k))

lemma MF.We (β μ : ℝ) (η : ℤ × ℤ → ℝ) (T : Finset (ℤ × ℤ)) : MF (We n M β μ S 𝒢 η T) := fun k => by
  unfold Mu.We
  refine Measurable.ite ?_ ((MF.occ M 𝒢 k).mul (ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp (measurable_const.mul (MF.Ue S μ η k))))) measurable_const
  simp only [Set.ofPred_forall]
  refine Finset.measurableSet_biInter S fun c _ => MeasurableSet.iInter fun _ => ?_
  have h := measurableSet_le (MF.nc (M := M) c k) (measurable_const (a := (1 : ℝ)))
  have e : {x : Fin k → Plane | Mu.nc M (im x) c ≤ 1} = {x | (Mu.nc M (im x) c : ℝ) ≤ 1} := by ext x; simp only [Set.mem_ofPred_eq]; exact_mod_cast Iff.rfl
  rw [e]; exact h

variable {S 𝒢}

lemma We_mono_T {β μ : ℝ} {η : ℤ × ℤ → ℝ} {T T' : Finset (ℤ × ℤ)} (h : T ⊆ T') (X : Finset Plane) : We n M β μ S 𝒢 η T X ≤ We n M β μ S 𝒢 η T' X := by
  unfold We
  by_cases h1 : ∀ c ∈ S, c ∉ T → nc M X c ≤ 1
  · rw [ite_eq_left h1, ite_eq_left fun c hc hcT => h1 c hc fun h' => hcT (h h')]
  · rw [ite_eq_right h1]; exact zero_le

include hn hn12 hM in
lemma Ue_collapse {μ : ℝ} (hμ : μ ≤ 0) {η : ℤ × ℤ → ℝ} (hη : ∀ c ∈ S, 0 ≤ η c ∧ η c ≤ 5 / 2 * attrSum n M) {Y R : Finset Plane} {c : ℤ × ℤ} (hcS : c ∈ S)
    (hY : ∀ z ∈ Y, cellIx M z = c) (hRc : ∀ z ∈ R, cellIx M z ≠ c) (hR : ∀ z ∈ R, cellIx M z ∈ S) {y : Plane} (hy : y ∈ Y) (hk : 2 ≤ Y.card) :
    Ue n M μ S η (Y ∪ R) ≤ Ue n M μ S (fun c' => η c' + 1 / 2 * attr n M c c') ({y} ∪ R) - 15 * ((Y.card : ℝ) * (Y.card - 1)) := by
  classical
  have h1 := collapse hn hn12 hM hY hRc hR hy hk
  have hk' : (2 : ℝ) ≤ Y.card := by exact_mod_cast hk
  have hA := one_le_attrSum n M
  have hys : ∀ z ∈ ({y} : Finset Plane), cellIx M z = c := fun z hz => by rw [Finset.mem_singleton.mp hz]; exact hY y hy
  have hdis : Disjoint Y R := Finset.disjoint_left.mpr fun z h1 h2 => hRc z h2 (hY z h1)
  have hdis' : Disjoint {y} R := Finset.disjoint_singleton_left.mpr fun h => hRc y h (hY y hy)
  have hmcY : mc M (Y ∪ R) c = (Y.card : ℝ) ^ 2 - 1 := by rw [mc_eq (by rw [nc_union_same hY hRc]; omega), nc_union_same hY hRc]
  have hmcy : mc M ({y} ∪ R) c = 0 := mc_eq_zero (by rw [nc_union_same hys hRc, Finset.card_singleton])
  have hmcR : mc M R c = 0 := mc_eq_zero (by unfold nc; rw [Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr fun z hz => hRc z hz)]; omega)
  have hother : ∀ c' ∈ S.erase c, mc M (Y ∪ R) c' = mc M R c' ∧ mc M ({y} ∪ R) c' = mc M R c' := fun c' hc' => by
    have hne := Finset.ne_of_mem_erase hc'
    unfold mc; rw [nc_union_other hY hne, nc_union_other hys hne]; exact ⟨rfl, rfl⟩
  have e1 : ∑ c' ∈ S, η c' * mc M (Y ∪ R) c' = η c * ((Y.card : ℝ) ^ 2 - 1) + ∑ c' ∈ S.erase c, η c' * mc M R c' := by
    rw [← Finset.add_sum_erase S _ hcS, hmcY]
    congr 1
    exact Finset.sum_congr rfl fun c' hc' => by rw [(hother c' hc').1]
  have e2 : ∑ c' ∈ S, (η c' + 1 / 2 * attr n M c c') * mc M ({y} ∪ R) c' =
      ∑ c' ∈ S.erase c, η c' * mc M R c' + ∑ c' ∈ S, 1 / 2 * attr n M c c' * mc M R c' := by
    rw [← Finset.add_sum_erase S _ hcS, ← Finset.add_sum_erase S (fun c' => 1 / 2 * attr n M c c' * mc M R c') hcS, hmcy, hmcR, mul_zero, mul_zero, zero_add, zero_add,
      ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun c' hc' => by rw [(hother c' hc').2]; ring
  unfold Ue
  rw [e1, e2, Finset.card_union_of_disjoint hdis, Finset.card_union_of_disjoint hdis', Finset.card_singleton]
  push_cast
  have h2 : μ * ((Y.card : ℝ) + R.card) ≤ μ * (1 + R.card) := mul_le_mul_of_nonpos_left (by linarith) hμ
  have h3 : η c * ((Y.card : ℝ) ^ 2 - 1) ≤ 5 / 2 * attrSum n M * ((Y.card : ℝ) ^ 2 - 1) := mul_le_mul_of_nonneg_right (hη c hcS).2 (by nlinarith)
  have h4 : attrSum n M * ((Y.card : ℝ) ^ 2 - 1) ≤ attrSum n M * (3 / 2 * ((Y.card : ℝ) * (Y.card - 1))) := mul_le_mul_of_nonneg_left (by nlinarith) (by linarith)
  have h5 : 1 * ((Y.card : ℝ) * (Y.card - 1)) ≤ attrSum n M * ((Y.card : ℝ) * (Y.card - 1)) := mul_le_mul_of_nonneg_right hA (by nlinarith)
  have h6 : 0 ≤ (Y.card : ℝ) * (Y.card - 1) := by nlinarith
  linarith

/-- The factors which come from the collapse. -/
noncomputable def ak (β : ℝ) (k : ℕ) : ℝ≥0∞ := if 2 ≤ k then ENNReal.ofReal (Real.exp (-(14 * β * ((k : ℝ) * (k - 1))))) else 0

lemma tsum_ak {β : ℝ} (hβ : 1 ≤ β) : ∑' k, ak β k ≤ ENNReal.ofReal (2 * Real.exp (-(28 * β))) := by
  have h1 : ∑' k, ak β k = ∑' k, ak β (k + 2) := by
    rw [tsum_eq_zero_add' ENNReal.summable, tsum_eq_zero_add' ENNReal.summable]
    have e0 : ak β 0 = 0 := by simp [ak]
    have e1 : ak β (0 + 1) = 0 := by simp [ak]
    rw [e0, e1, zero_add, zero_add]
  rw [h1]
  set r := Real.exp (-(28 * β)) with hr
  have hr0 : 0 < r := Real.exp_pos _
  have hr1 : r ≤ 1 / 2 := by
    have h2 : r ≤ Real.exp (-1) := Real.exp_le_exp.mpr (by linarith)
    have h3 := Real.exp_neg_one_lt_d9
    linarith
  have h2 : ∀ k : ℕ, ak β (k + 2) ≤ ENNReal.ofReal (r * r ^ k) := fun k => by
    unfold ak
    rw [ite_eq_left (by omega), ← pow_succ', hr, ← Real.exp_nat_mul]
    refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_)
    push_cast
    have : (0 : ℝ) ≤ k := Nat.cast_nonneg _
    have h3 : 2 * ((k : ℝ) + 1) ≤ ((k : ℝ) + 2) * (k + 2 - 1) := by nlinarith
    have := mul_le_mul_of_nonneg_left h3 (show 0 ≤ 14 * β by linarith)
    linarith
  refine (ENNReal.tsum_le_tsum h2).trans ?_
  have h3 := (summable_geometric_of_lt_one hr0.le (by linarith : r < 1)).mul_left r
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun k => by positivity) h3, tsum_mul_left, tsum_geometric_of_lt_one hr0.le (by linarith)]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [mul_comm]
  refine mul_le_mul_of_nonneg_right ?_ hr0.le
  rw [inv_le_comm₀ (by linarith) (by norm_num)]; linarith

lemma volume_cell_le (hM0 : 0 < M) (c : ℤ × ℤ) : volume (regC M {c}) ≤ 1 := by
  have h : regC M {c} ⊆ unitSq (cellSq M c) := fun z hz => by
    rw [mem_unitSq, ← Cl.cellSq_cellIx hM0]
    exact congrArg (cellSq M) hz
  exact (measure_mono h).trans (volume_unitSq _)

lemma regC_split {S : Finset (ℤ × ℤ)} {c : ℤ × ℤ} (hc : c ∈ S) :
    regC M (S : Set (ℤ × ℤ)) = regC M {c} ∪ regC M ((S.erase c : Finset (ℤ × ℤ)) : Set (ℤ × ℤ)) ∧
      Disjoint (regC M {c}) (regC M ((S.erase c : Finset (ℤ × ℤ)) : Set (ℤ × ℤ))) := by
  constructor
  · ext z
    simp only [regC, Set.mem_ofPred_eq, Set.mem_union, Set.mem_singleton_iff, Finset.mem_coe, Finset.mem_erase]
    by_cases h : cellIx M z = c
    · simp [h, hc]
    · simp [h]
  · refine Set.disjoint_left.mpr fun z h1 h2 => ?_
    exact Finset.ne_of_mem_erase (Finset.mem_coe.mp h2) h1

include hn hn12 hM in
/-- The basic step. -/
lemma key_step {β μ : ℝ} (hβ : 3 / 2 ≤ β) (hμ : μ ≤ 0) {η : ℤ × ℤ → ℝ} (hη : ∀ c ∈ S, 0 ≤ η c ∧ η c ≤ 5 / 2 * attrSum n M) {T : Finset (ℤ × ℤ)}
    {c : ℤ × ℤ} (hcS : c ∈ S) :
    cI (regC M (S : Set (ℤ × ℤ))) (fun X => ENNReal.ofReal (mc M X c) * We n M β μ S 𝒢 η T X) ≤ ENNReal.ofReal (2 * Real.exp (-(28 * β))) *
      cI (regC M (S : Set (ℤ × ℤ))) (We n M β μ S 𝒢 (fun c' => η c' + 1 / 2 * attr n M c c') (T.erase c)) := by
  classical
  obtain ⟨hsp, hdj⟩ := regC_split (M := M) hcS
  have hM0 : 0 < M := by have := hM.1; omega
  set D' := regC M ((S.erase c : Finset (ℤ × ℤ)) : Set (ℤ × ℤ)) with hD'
  have hmC : MeasurableSet (regC M {c}) := measurableSet_regC _
  have hmD' : MeasurableSet D' := measurableSet_regC _
  have hm1 : MF fun X => ENNReal.ofReal (mc M X c) * We n M β μ S 𝒢 η T X := fun k => (ENNReal.measurable_ofReal.comp (MF.mc c k)).mul (MF.We S 𝒢 β μ η T k)
  have hm2 := MF.We (n := n) (M := M) S 𝒢 β μ (fun c' => η c' + 1 / 2 * attr n M c c') (T.erase c)
  rw [hsp, cI_union_eq hmC hmD' hdj hm1, cI_union_eq hmC hmD' hdj hm2]
  refine (cI_cell_le hmC (volume_cell_le hM0 c) (hm2.cI_sec D') (a := ak β) ?_ ?_).trans (mul_le_mul_left (tsum_ak (by linarith)) _)
  · intro Y hY hk
    refine le_antisymm ((cI_mono hmD' (G := fun _ => 0) fun R hR => ?_).trans (le_of_eq ?_)) zero_le
    · have hYc : ∀ z ∈ Y, cellIx M z = c := fun z hz => hY (Finset.mem_coe.mpr hz)
      have hRc : ∀ z ∈ R, cellIx M z ≠ c := fun z hz => Finset.ne_of_mem_erase (Finset.mem_coe.mp (hR (Finset.mem_coe.mpr hz)))
      rw [mc_eq_zero (by rw [nc_union_same hYc hRc]; exact hk), ENNReal.ofReal_zero, zero_mul]
    · unfold cI cT; simp
  · intro Y hY hk y hy
    rw [← cI_mul_left (hm2.sec {y})]
    refine cI_mono hmD' fun R hR => ?_
    have hYc : ∀ z ∈ Y, cellIx M z = c := fun z hz => hY (Finset.mem_coe.mpr hz)
    have hyc : ∀ z ∈ ({y} : Finset Plane), cellIx M z = c := fun z hz => by rw [Finset.mem_singleton.mp hz]; exact hYc y hy
    have hRc : ∀ z ∈ R, cellIx M z ≠ c := fun z hz => Finset.ne_of_mem_erase (Finset.mem_coe.mp (hR (Finset.mem_coe.mpr hz)))
    have hRS : ∀ z ∈ R, cellIx M z ∈ S := fun z hz => Finset.mem_of_mem_erase (Finset.mem_coe.mp (hR (Finset.mem_coe.mpr hz)))
    have hk' : (2 : ℝ) ≤ Y.card := by exact_mod_cast hk
    unfold We
    by_cases h1 : ∀ c' ∈ S, c' ∉ T → nc M (Y ∪ R) c' ≤ 1
    swap
    · rw [ite_eq_right h1, mul_zero]; exact zero_le
    have h2 : ∀ c' ∈ S, c' ∉ T.erase c → nc M ({y} ∪ R) c' ≤ 1 := fun c' hc' hcT => by
      by_cases hcc : c' = c
      · rw [hcc, nc_union_same hyc hRc, Finset.card_singleton]
      · rw [nc_union_other hyc hcc, ← nc_union_other (R := R) hYc hcc]
        exact h1 c' hc' fun h => hcT (Finset.mem_erase.mpr ⟨hcc, h⟩)
    rw [ite_eq_left h1, ite_eq_left h2, image_union_same hYc hy, ak, ite_eq_left hk, mul_left_comm, mul_left_comm _ (𝒢 _)]
    refine mul_le_mul_right ?_ _
    rw [← ENNReal.ofReal_mul (mc_nonneg _ _), ← ENNReal.ofReal_mul (Real.exp_nonneg _)]
    refine ENNReal.ofReal_le_ofReal ?_
    have h3 := Ue_collapse hn hn12 hM hμ hη hcS hYc hRc hRS hy hk
    have h4 : mc M (Y ∪ R) c ≤ Real.exp (β * ((Y.card : ℝ) * (Y.card - 1))) := by
      rw [mc_eq (by rw [nc_union_same hYc hRc]; omega), nc_union_same hYc hRc]
      have h5 := Real.add_one_le_exp (β * ((Y.card : ℝ) * (Y.card - 1)))
      have h6 : 3 / 2 * ((Y.card : ℝ) * (Y.card - 1)) ≤ β * ((Y.card : ℝ) * (Y.card - 1)) := mul_le_mul_of_nonneg_right hβ (by nlinarith)
      nlinarith
    refine (mul_le_mul_of_nonneg_right h4 (Real.exp_nonneg _)).trans ?_
    rw [← Real.exp_add, ← Real.exp_add]
    refine Real.exp_le_exp.mpr ?_
    have h7 := mul_le_mul_of_nonneg_left h3 (show 0 ≤ β by linarith)
    linarith

end

/-! ### The bound for the mean value of `m_c` -/

/-- `β⁻¹ e^{-β}`. -/
noncomputable def dl (β : ℝ) : ℝ := β⁻¹ * Real.exp (-β)

section
variable {n : ℝ} (hn : 3 < n) (hn12 : n < 12) (hM : GoodCells n M) {S : Finset (ℤ × ℤ)} {𝒢 : Finset (ℤ × ℤ) → ℝ≥0∞} {β μ : ℝ}

lemma We_shift {η ζ : ℤ × ℤ → ℝ} {T : Finset (ℤ × ℤ)} (hT : T ⊆ S) (X : Finset Plane) :
    We n M β μ S 𝒢 η T X = We n M β μ S 𝒢 (fun c => η c + ζ c) T X * ENNReal.ofReal (Real.exp (-(β * ∑ c ∈ T, ζ c * mc M X c))) := by
  unfold We
  by_cases h : ∀ c ∈ S, c ∉ T → nc M X c ≤ 1
  · rw [ite_eq_left h, ite_eq_left h, mul_assoc, ← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_add]
    congr 3
    have h1 : ∑ c ∈ S, ζ c * mc M X c = ∑ c ∈ T, ζ c * mc M X c :=
      (Finset.sum_subset hT fun c hc hcT => by rw [mc_eq_zero (h c hc hcT), mul_zero]).symm
    unfold Ue
    rw [← h1]
    simp_rw [add_mul]
    rw [Finset.sum_add_distrib]
    ring
  · rw [ite_eq_right h, ite_eq_right h, zero_mul]

/-- The effect of a change of `η`, if the mean values of the `m_c` are small. -/
lemma We_change (hβ : 0 < β) {η ζ : ℤ × ℤ → ℝ} (hζ : ∀ c, 0 ≤ ζ c) {T : Finset (ℤ × ℤ)} (hT : T ⊆ S)
    (hfin : cI (regC M (S : Set (ℤ × ℤ))) (We n M β μ S 𝒢 (fun c => η c + ζ c) T) ≠ ∞)
    (h : ∀ c ∈ T, cI (regC M (S : Set (ℤ × ℤ))) (fun X => ENNReal.ofReal (mc M X c) * We n M β μ S 𝒢 (fun c => η c + ζ c) T X) ≤
      ENNReal.ofReal (dl β) * cI (regC M (S : Set (ℤ × ℤ))) (We n M β μ S 𝒢 (fun c => η c + ζ c) T)) :
    cI (regC M (S : Set (ℤ × ℤ))) (We n M β μ S 𝒢 (fun c => η c + ζ c) T) ≤
      ENNReal.ofReal (Real.exp (Real.exp (-β) * ∑ c ∈ T, ζ c)) * cI (regC M (S : Set (ℤ × ℤ))) (We n M β μ S 𝒢 η T) := by
  set w := We n M β μ S 𝒢 (fun c => η c + ζ c) T with hw
  set D := regC M (S : Set (ℤ × ℤ)) with hD
  have hwm : MF w := MF.We S 𝒢 β μ _ T
  have hdl : 0 ≤ dl β := by unfold dl; positivity
  have hsum : 0 ≤ ∑ c ∈ T, ζ c := Finset.sum_nonneg fun c _ => hζ c
  have h1 : cI D (fun X => w X * ENNReal.ofReal (β * ∑ c ∈ T, ζ c * mc M X c)) ≤ ENNReal.ofReal (Real.exp (-β) * ∑ c ∈ T, ζ c) * cI D w := by
    have e : ∀ X, w X * ENNReal.ofReal (β * ∑ c ∈ T, ζ c * mc M X c) = ∑ c ∈ T, ENNReal.ofReal (β * ζ c) * (ENNReal.ofReal (mc M X c) * w X) := fun X => by
      rw [Finset.mul_sum, ENNReal.ofReal_sum_of_nonneg fun c _ => mul_nonneg hβ.le (mul_nonneg (hζ c) (mc_nonneg _ _)), Finset.mul_sum]
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [← mul_assoc β, ENNReal.ofReal_mul (mul_nonneg hβ.le (hζ c))]; ring
    have hm : ∀ c, MF fun X => ENNReal.ofReal (mc M X c) * w X := fun c k => (ENNReal.measurable_ofReal.comp (MF.mc c k)).mul (hwm k)
    simp_rw [e]
    rw [cI_finsum fun c _ k => measurable_const.mul (hm c k)]
    calc ∑ c ∈ T, cI D (fun X => ENNReal.ofReal (β * ζ c) * (ENNReal.ofReal (mc M X c) * w X))
        ≤ ∑ c ∈ T, ENNReal.ofReal (β * ζ c) * (ENNReal.ofReal (dl β) * cI D w) :=
          Finset.sum_le_sum fun c hc => by rw [cI_mul_left (hm c)]; exact mul_le_mul_right (h c hc) _
      _ = ENNReal.ofReal (Real.exp (-β) * ∑ c ∈ T, ζ c) * cI D w := by
          simp_rw [← mul_assoc, ← ENNReal.ofReal_mul' hdl]
          rw [← Finset.sum_mul, ← ENNReal.ofReal_sum_of_nonneg fun c _ => mul_nonneg (mul_nonneg hβ.le (hζ c)) hdl, Finset.mul_sum]
          congr 2
          refine Finset.sum_congr rfl fun c _ => ?_
          unfold dl; field_simp
  have h2 := cI_jensen (D := D) (w := w) (L := fun X => β * ∑ c ∈ T, ζ c * mc M X c) hwm
    (fun k => measurable_const.mul (Finset.measurable_sum _ fun c _ => measurable_const.mul (MF.mc c k)))
    (a := Real.exp (-β) * ∑ c ∈ T, ζ c) (by positivity) hfin (fun X => mul_nonneg hβ.le (Finset.sum_nonneg fun c _ => mul_nonneg (hζ c) (mc_nonneg _ _))) h1
  have h3 : (fun X => w X * ENNReal.ofReal (Real.exp (-(β * ∑ c ∈ T, ζ c * mc M X c)))) = We n M β μ S 𝒢 η T := by
    funext X; exact (We_shift hT X).symm
  rw [h3] at h2
  calc cI D w = ENNReal.ofReal (Real.exp (Real.exp (-β) * ∑ c ∈ T, ζ c)) * (ENNReal.ofReal (Real.exp (-(Real.exp (-β) * ∑ c ∈ T, ζ c))) * cI D w) := by
        rw [← mul_assoc, ← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_add, add_neg_cancel, Real.exp_zero, ENNReal.ofReal_one, one_mul]
    _ ≤ _ := mul_le_mul_right h2 _

include hn hn12 hM in
lemma mult_ind (hβ : 3 / 2 ≤ β) (hβA : attrSum n M ≤ β) (hμ : μ ≤ 0) (hfin : cI (regC M (S : Set (ℤ × ℤ))) (We n M β μ S 𝒢 0 ∅) ≠ ∞) :
    ∀ (k : ℕ) (T : Finset (ℤ × ℤ)), T ⊆ S → T.card = k → ∀ η : ℤ × ℤ → ℝ,
      (∀ c ∈ S, 0 ≤ η c ∧ η c ≤ 2 * attrSum n M + 1 / 2 * ∑ d ∈ S \ T, attr n M d c) →
        cI (regC M (S : Set (ℤ × ℤ))) (We n M β μ S 𝒢 η T) ≠ ∞ ∧
          ∀ c ∈ T, cI (regC M (S : Set (ℤ × ℤ))) (fun X => ENNReal.ofReal (mc M X c) * We n M β μ S 𝒢 η T X) ≤
            ENNReal.ofReal (dl β) * cI (regC M (S : Set (ℤ × ℤ))) (We n M β μ S 𝒢 η T) := by
  classical
  have hM2 : 2 ≤ M := by have := hM.1; omega
  have hβ0 : 0 < β := by linarith
  set D := regC M (S : Set (ℤ × ℤ)) with hD
  have hmD : MeasurableSet D := measurableSet_regC _
  intro k
  induction k with
  | zero =>
    intro T _ hk η _
    have hT0 := Finset.card_eq_zero.mp hk
    subst hT0
    refine ⟨?_, fun c hc => absurd hc (Finset.notMem_empty c)⟩
    have e : We n M β μ S 𝒢 η ∅ = We n M β μ S 𝒢 0 ∅ := by
      funext X
      have := We_shift (n := n) (M := M) (β := β) (μ := μ) (𝒢 := 𝒢) (η := 0) (ζ := η) (T := ∅) (Finset.empty_subset S) X
      rw [Finset.sum_empty, mul_zero, neg_zero, Real.exp_zero, ENNReal.ofReal_one, mul_one] at this
      rw [this]
      congr 1; funext c; simp
    rw [e]; exact hfin
  | succ k ih =>
    intro T hTS hk η hη
    have hrange : ∀ c ∈ T, ∀ c' ∈ S, (0 ≤ η c' ∧ η c' ≤ 2 * attrSum n M + 1 / 2 * ∑ d ∈ S \ T.erase c, attr n M d c') ∧
        0 ≤ η c' + 1 / 2 * attr n M c c' ∧ η c' + 1 / 2 * attr n M c c' ≤ 2 * attrSum n M + 1 / 2 * ∑ d ∈ S \ T.erase c, attr n M d c' := fun c hc c' hc' => by
      obtain ⟨h1, h2⟩ := hη c' hc'
      have h3 : S \ T.erase c = insert c (S \ T) := by
        ext d
        simp only [Finset.mem_sdiff, Finset.mem_erase, Finset.mem_insert]
        constructor
        · rintro ⟨a, b⟩
          by_cases hdc : d = c
          · exact Or.inl hdc
          · exact Or.inr ⟨a, fun h => b ⟨hdc, h⟩⟩
        · rintro (rfl | ⟨a, b⟩)
          · exact ⟨hTS hc, fun h => h.1 rfl⟩
          · exact ⟨a, fun h => b h.2⟩
      rw [h3, Finset.sum_insert fun h => (Finset.mem_sdiff.mp h).2 hc]
      have h4 := Cl.attr_nonneg (M := M) n c c'
      exact ⟨⟨h1, by linarith⟩, by linarith, by linarith⟩
    have h52 : ∀ c' ∈ S, 0 ≤ η c' ∧ η c' ≤ 5 / 2 * attrSum n M := fun c' hc' => by
      obtain ⟨h1, h2⟩ := hη c' hc'
      have h3 : ∑ d ∈ S \ T, attr n M d c' ≤ attrSum n M := by
        simp_rw [Cl.attr_comm n _ c']; exact sum_attr_le hn hn12 hM2 c' _
      exact ⟨h1, by linarith⟩
    have hcard : ∀ c ∈ T, (T.erase c).card = k := fun c hc => by rw [Finset.card_erase_of_mem hc, hk]; rfl
    have hsub : ∀ c, T.erase c ⊆ S := fun c => (Finset.erase_subset _ _).trans hTS
    have hstep : ∀ c ∈ T, cI D (fun X => ENNReal.ofReal (mc M X c) * We n M β μ S 𝒢 η T X) ≤ ENNReal.ofReal (2 * Real.exp (-(28 * β))) *
        cI D (We n M β μ S 𝒢 (fun c' => η c' + 1 / 2 * attr n M c c') (T.erase c)) := fun c hc =>
      key_step hn hn12 hM hβ hμ h52 (hTS hc)
    have hm1 : ∀ c, MF fun X => ENNReal.ofReal (mc M X c) * We n M β μ S 𝒢 η T X := fun c k =>
      (ENNReal.measurable_ofReal.comp (MF.mc c k)).mul (MF.We S 𝒢 β μ η T k)
    constructor
    · -- finiteness
      obtain ⟨c, hc⟩ : T.Nonempty := Finset.card_pos.mp (by omega)
      have h1 := (ih (T.erase c) (hsub c) (hcard c hc) η fun c' hc' => (hrange c hc c' hc').1).1
      have h2 := (ih (T.erase c) (hsub c) (hcard c hc) _ fun c' hc' => (hrange c hc c' hc').2).1
      have h3 : cI D (We n M β μ S 𝒢 η T) ≤ cI D (We n M β μ S 𝒢 η (T.erase c)) + cI D fun X => ENNReal.ofReal (mc M X c) * We n M β μ S 𝒢 η T X := by
        rw [← cI_add (MF.We S 𝒢 β μ η _) (hm1 c)]
        refine cI_mono hmD fun X _ => ?_
        by_cases h4 : nc M X c ≤ 1
        · refine le_trans (le_of_eq ?_) le_self_add
          unfold We
          congr 1
          refine propext ⟨fun h c' hc' hcT => ?_, fun h c' hc' hcT => h c' hc' fun h' => hcT (Finset.mem_of_mem_erase h')⟩
          by_cases hcc : c' = c
          · rw [hcc]; exact h4
          · exact h c' hc' fun h' => hcT (Finset.mem_erase.mpr ⟨hcc, h'⟩)
        · refine le_trans ?_ le_add_self
          refine le_mul_of_one_le_left zero_le ?_
          rw [ENNReal.one_le_ofReal]; exact one_le_mc (by omega)
      refine ne_top_of_le_ne_top (ENNReal.add_ne_top.mpr ⟨h1, ?_⟩) h3
      exact ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top h2) (hstep c hc)
    · intro c hc
      obtain ⟨h1, h2⟩ := ih (T.erase c) (hsub c) (hcard c hc) _ fun c' hc' => (hrange c hc c' hc').2
      have h3 := We_change (n := n) (M := M) (S := S) (𝒢 := 𝒢) (μ := μ) hβ0 (η := η) (ζ := fun c' => 1 / 2 * attr n M c c')
        (fun c' => mul_nonneg (by norm_num) (Cl.attr_nonneg _ _ _)) (hsub c) h1 h2
      refine (hstep c hc).trans ((mul_le_mul_right (h3.trans (mul_le_mul_right (cI_mono hmD fun X _ => We_mono_T (Finset.erase_subset c T) X) _)) _).trans ?_)
      rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
      refine mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _
      -- the numbers
      have h4 : Real.exp (-β) * ∑ c' ∈ T.erase c, 1 / 2 * attr n M c c' ≤ β := by
        rw [← Finset.mul_sum]
        have h5 := sum_attr_le (M := M) hn hn12 hM2 c (T.erase c)
        have h6 : 0 ≤ ∑ c' ∈ T.erase c, attr n M c c' := Finset.sum_nonneg fun c' _ => Cl.attr_nonneg _ _ _
        have h7 : Real.exp (-β) ≤ 1 := by rw [Real.exp_le_one_iff]; linarith
        calc Real.exp (-β) * (1 / 2 * ∑ c' ∈ T.erase c, attr n M c c') ≤ 1 * (1 / 2 * ∑ c' ∈ T.erase c, attr n M c c') :=
              mul_le_mul_of_nonneg_right h7 (by positivity)
          _ ≤ β := by linarith
      calc 2 * Real.exp (-(28 * β)) * Real.exp (Real.exp (-β) * ∑ c' ∈ T.erase c, 1 / 2 * attr n M c c')
          ≤ 2 * Real.exp (-(28 * β)) * Real.exp β := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr h4) (by positivity)
        _ = 2 * Real.exp (-(26 * β)) * Real.exp (-β) := by rw [mul_assoc, mul_assoc, ← Real.exp_add, ← Real.exp_add]; congr 2; ring
        _ ≤ dl β := by
            unfold dl
            refine mul_le_mul_of_nonneg_right ?_ (Real.exp_nonneg _)
            rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _), inv_mul_eq_div, le_div_iff₀ hβ0]
            have := Real.add_one_le_exp (26 * β)
            linarith

end

section
variable {n : ℝ} (hn : 3 < n) (hn12 : n < 12) (hM : GoodCells n M) {S : Finset (ℤ × ℤ)} {𝒢 : Finset (ℤ × ℤ) → ℝ≥0∞} {β μ : ℝ}

/-- The weights `𝒢 ω e^{β ∑ η_c m_c}`. -/
noncomputable def wm (n : ℝ) (M : ℕ) (β μ : ℝ) (S : Finset (ℤ × ℤ)) (𝒢 : Finset (ℤ × ℤ) → ℝ≥0∞) (η : ℤ × ℤ → ℝ) (X : Finset Plane) : ℝ≥0∞ :=
  𝒢 (X.image (cellIx M)) * gW 12 n β μ X * ENNReal.ofReal (Real.exp (β * ∑ c ∈ S, η c * mc M X c))

lemma wm_eq (η : ℤ × ℤ → ℝ) : wm n M β μ S 𝒢 η = We n M β μ S 𝒢 η S := by
  funext X
  unfold wm We gW Ue
  rw [ite_eq_left fun c hc h => absurd hc h, mul_assoc, ← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_add, mul_add]

lemma MF.wm (η : ℤ × ℤ → ℝ) : MF (wm n M β μ S 𝒢 η) := by rw [wm_eq]; exact MF.We S 𝒢 β μ η S

include hn hn12 hM in
/-- **Lemma 16.4** (several particles in a small cell). -/
theorem mult (hβ : 3 / 2 ≤ β) (hβA : attrSum n M ≤ β) (hμ : μ ≤ 0)
    (hfin : cI (regC M (S : Set (ℤ × ℤ))) (fun X => 𝒢 (X.image (cellIx M)) * gW 12 n β μ X) ≠ ∞) {η : ℤ × ℤ → ℝ}
    (hη : ∀ c, 0 ≤ η c ∧ η c ≤ 2 * attrSum n M) :
    cI (regC M (S : Set (ℤ × ℤ))) (wm n M β μ S 𝒢 η) ≠ ∞ ∧
      (∀ c ∈ S, cI (regC M (S : Set (ℤ × ℤ))) (fun X => ENNReal.ofReal (mc M X c) * wm n M β μ S 𝒢 η X) ≤
        ENNReal.ofReal (dl β) * cI (regC M (S : Set (ℤ × ℤ))) (wm n M β μ S 𝒢 η)) ∧
      cI (regC M (S : Set (ℤ × ℤ))) (wm n M β μ S 𝒢 η) ≤ ENNReal.ofReal (Real.exp (Real.exp (-β) * ∑ c ∈ S, η c)) *
        cI (regC M (S : Set (ℤ × ℤ))) fun X => 𝒢 (X.image (cellIx M)) * gW 12 n β μ X := by
  have hmD : MeasurableSet (regC M (S : Set (ℤ × ℤ))) := measurableSet_regC _
  have e0 : (fun X => 𝒢 (X.image (cellIx M)) * gW 12 n β μ X) = We n M β μ S 𝒢 0 S := by
    rw [← wm_eq]; funext X; simp [wm]
  have hfin' : cI (regC M (S : Set (ℤ × ℤ))) (We n M β μ S 𝒢 0 ∅) ≠ ∞ := by
    rw [e0] at hfin
    exact ne_top_of_le_ne_top hfin (cI_mono hmD fun X _ => We_mono_T (Finset.empty_subset S) X)
  have h := mult_ind hn hn12 hM hβ hβA hμ hfin' S.card S (Finset.Subset.refl S) rfl η fun c _ => by
    rw [Finset.sdiff_self, Finset.sum_empty, mul_zero, add_zero]; exact hη c
  rw [wm_eq, e0]
  refine ⟨h.1, h.2, ?_⟩
  have e1 : (fun c => (0 : ℤ × ℤ → ℝ) c + η c) = η := by funext c; simp
  have h3 := We_change (n := n) (M := M) (S := S) (𝒢 := 𝒢) (β := β) (μ := μ) (by linarith) (η := 0) (ζ := η) (fun c => (hη c).1) (Finset.Subset.refl S)
  rw [e1] at h3
  exact h3 h.1 h.2

end

end Mu

end LJ.Low