import LJLow.Piece
import LJLow.Joint

/-!
# The gas of the admissible islands

An island `Λ` is admissible if the integral `F(Λ)` over the configurations with the only outer island `Λ` is at most `e^{-γβ b(Λ)/2}` times
the partition function of the gas of admissible islands in `Λ`.  (The recursion is over the number of sites.)  This replaces the truncation at
the diameter `l` in Proposition 16.6.

* `Prm.peel`: an outer island is split off;
* `Prm.isl_prob`: (P), for one island;
* `Prm.ZZ_super`: superadditivity;
* `set_upper`: upper bounds for superadditive set functions, by tilings.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace LJ.Low

open LJ LJ.LowStatement

lemma card_lt_of_intr {Λ W : Finset Site} (hne : Λ.Nonempty) (h : Λ ⊆ intr W) : Λ.card < W.card := by
  refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨h.trans (intr_subset W), fun he => ?_⟩)
  subst he
  -- the last site in the first direction
  obtain ⟨x, hx, hmax⟩ := Finset.exists_max_image Λ (fun x : Site => x.1) hne
  have h1 := (mem_intr.mp (h hx)).2 (x + (1, 0)) ((show IsDir (1, 0) by simp [IsDir]).nbr x)
  have h2 := hmax _ h1
  simp at h2

lemma intr_mono' {W W' : Finset Site} (h : W ⊆ W') : intr W ⊆ intr W' := fun x hx =>
  mem_intr.mpr ⟨h (mem_intr.mp hx).1, fun y hy => h ((mem_intr.mp hx).2 y hy)⟩

namespace Prm

variable (P : Prm)

/-- The function `1{Λ is the only outer island} e^{β u_Λ}`. -/
noncomputable def oneI (Λ : Finset Site) (O : Finset Site) : ℝ≥0∞ :=
  if isC P.M P.K O = {Λ} then ENNReal.ofReal (Real.exp (P.β * P.uu Λ O)) else 0

/-- `F(Λ)`. -/
noncomputable def FF (Λ : Finset Site) : ℝ≥0∞ := P.Int Λ (P.oneI Λ)

/-- `e^{-γβ b(Λ)/2}`. -/
noncomputable def wt (Λ : Finset Site) : ℝ≥0∞ := ENNReal.ofReal (Real.exp (-(P.γ / 2 * P.β * bd (Λ : Set Site))))

open Classical in
/-- The recursion for the admissible islands. -/
def admF (Λ : Finset Site) (ih : ∀ Λ' : Finset Site, Λ'.card < Λ.card → Prop) : Prop :=
  P.FF Λ ≤ P.wt Λ * P.Int Λ fun O => if ∀ Λ' ∈ isC P.M P.K O, ∃ hc : Λ'.card < Λ.card, ih Λ' hc ∧ Λ' ⊆ intr Λ then 1 else 0

/-- Admissible islands. -/
def Adm : Finset Site → Prop := (measure (Finset.card (α := Site))).wf.fix P.admF

open Classical in
/-- The gas with the islands in `𝒜` in the set `W`, with the factor `e^{s β u_W}`. -/
noncomputable def gs (𝒜 : Finset Site → Prop) (s : ℝ) (W : Finset Site) (O : Finset Site) : ℝ≥0∞ :=
  if ∀ Λ ∈ isC P.M P.K O, 𝒜 Λ ∧ Λ ⊆ intr W then ENNReal.ofReal (Real.exp (s * P.β * P.uu W O)) else 0

/-- The partition function `Z^s(W)`. -/
noncomputable def ZZ (𝒜 : Finset Site → Prop) (s : ℝ) (W : Finset Site) : ℝ≥0∞ := P.Int W (P.gs 𝒜 s W)

variable {P} (h : P.Ok)

lemma isC_inC {O : Finset Site} {Λ : Finset Site} (hΛ : Λ ∈ isC P.M P.K O) : InC Λ := (isl_spec _).inC Λ hΛ

lemma isC_far {O : Finset Site} {Λ Λ' : Finset Site} (hΛ : Λ ∈ isC P.M P.K O) (hΛ' : Λ' ∈ isC P.M P.K O) (hne : Λ ≠ Λ') : Far Λ Λ' :=
  (isl_spec _).far Λ hΛ Λ' hΛ' hne

lemma adm_iff (Λ : Finset Site) : P.Adm Λ ↔ P.FF Λ ≤ P.wt Λ * P.ZZ P.Adm 0 Λ := by
  classical
  have h0 : P.Adm Λ = P.admF Λ fun Λ' _ => P.Adm Λ' := WellFounded.fix_eq _ _ _
  rw [h0, admF]
  have e : (fun O => if ∀ Λ' ∈ isC P.M P.K O, ∃ _ : Λ'.card < Λ.card, P.Adm Λ' ∧ Λ' ⊆ intr Λ then (1 : ℝ≥0∞) else 0) = P.gs P.Adm 0 Λ := by
    funext O
    unfold gs
    rw [zero_mul, zero_mul, Real.exp_zero, ENNReal.ofReal_one]
    refine if_congr (forall₂_congr fun Λ' hΛ' => ⟨fun ⟨_, h1⟩ => h1, fun h1 => ⟨card_lt_of_intr (isC_inC hΛ').1 h1.2, h1⟩⟩) rfl rfl
  unfold ZZ
  rw [← e]

lemma gs_pos_iff {𝒜 : Finset Site → Prop} {s : ℝ} {W O : Finset Site} : P.gs 𝒜 s W O ≠ 0 ↔ ∀ Λ ∈ isC P.M P.K O, 𝒜 Λ ∧ Λ ⊆ intr W := by
  classical
  unfold gs
  split_ifs with h1
  · exact ⟨fun _ => h1, fun _ => (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne'⟩
  · exact ⟨fun h2 => absurd rfl h2, fun h2 => absurd h2 h1⟩

lemma gs_eq {𝒜 : Finset Site → Prop} {s : ℝ} {W O : Finset Site} (h1 : ∀ Λ ∈ isC P.M P.K O, 𝒜 Λ ∧ Λ ⊆ intr W) :
    P.gs 𝒜 s W O = ENNReal.ofReal (Real.exp (s * P.β * P.uu W O)) := by
  classical
  unfold gs; exact ite_eq_left h1

lemma gs_ne_top (𝒜 : Finset Site → Prop) (s : ℝ) (W O : Finset Site) : P.gs 𝒜 s W O ≠ ∞ := by
  unfold gs; split_ifs; exacts [ENNReal.ofReal_ne_top, ENNReal.zero_ne_top]

lemma oneI_ne_top (Λ O : Finset Site) : P.oneI Λ O ≠ ∞ := by
  unfold oneI; split_ifs; exacts [ENNReal.ofReal_ne_top, ENNReal.zero_ne_top]

include h in
lemma ZZ_ne_top (𝒜 : Finset Site → Prop) (s : ℝ) (W : Finset Site) : P.ZZ 𝒜 s W ≠ ∞ := Int_ne_top h fun O _ => gs_ne_top 𝒜 s W O

lemma isC_empty : isC P.M P.K ∅ = ∅ := by unfold isC nbC; simp [isl_empty]

lemma one_le_ZZ (𝒜 : Finset Site → Prop) (s : ℝ) (W : Finset Site) : 1 ≤ P.ZZ 𝒜 s W := by
  refine le_trans (le_of_eq ?_) (le_cI _ _)
  rw [Finset.image_empty, g, gW_empty, mul_one, gs_eq (by rw [isC_empty]; simp)]
  unfold uu; simp

lemma ZZ_pos (𝒜 : Finset Site → Prop) (s : ℝ) (W : Finset Site) : 0 < P.ZZ 𝒜 s W := lt_of_lt_of_le one_pos (one_le_ZZ 𝒜 s W)

/-! ### Two pieces -/

include h in
/-- The islands of the two parts. -/
lemma split_isl {Y Z : Finset Plane} {Λ : Finset Site} (hY : ∀ y ∈ Y, sqIx y ∉ Λ) (hZ : ∀ z ∈ Z, sqIx z ∈ Λ)
    (hΛ : Λ ∈ isC P.M P.K ((Y ∪ Z).image (cellIx P.M))) :
    isC P.M P.K (Z.image (cellIx P.M)) = {Λ} ∧ isC P.M P.K (Y.image (cellIx P.M)) = (isC P.M P.K ((Y ∪ Z).image (cellIx P.M))).erase Λ := by
  classical
  have hs := isl_spec (nbC P.M P.K ((Y ∪ Z).image (cellIx P.M)))
  have e1 : res (({Λ} : Finset (Finset Site)).biUnion id) (Y ∪ Z) = Z := by
    ext x
    rw [mem_res, Finset.singleton_biUnion, Finset.mem_union]
    exact ⟨fun ⟨a, b⟩ => a.resolve_left fun hy => hY x hy b, fun hz => ⟨Or.inr hz, hZ x hz⟩⟩
  have e2 : res (((isC P.M P.K ((Y ∪ Z).image (cellIx P.M))).erase Λ).biUnion id) (Y ∪ Z) = Y := by
    ext x
    rw [mem_res, Finset.mem_union, Finset.mem_biUnion]
    constructor
    · rintro ⟨a, Λ', b, c⟩
      refine a.resolve_right fun hz => ?_
      obtain ⟨d, e⟩ := Finset.mem_erase.mp b
      exact d (hs.eq_of_mem e hΛ c (hZ x hz))
    · intro hy
      obtain ⟨Λ', a, b⟩ := exists_island (K := P.K) h.M0 (Finset.mem_union_left Z hy)
      exact ⟨Or.inl hy, Λ', Finset.mem_erase.mpr ⟨fun he => hY x hy (he ▸ b), a⟩, b⟩
  have f1 := IX_part (K := P.K) h.M0 (X := Y ∪ Z) (L := {Λ}) (Finset.singleton_subset_iff.mpr hΛ)
  have f2 := IX_part (K := P.K) h.M0 (X := Y ∪ Z) (L := (isC P.M P.K ((Y ∪ Z).image (cellIx P.M))).erase Λ) (Finset.erase_subset _ _)
  rw [e1] at f1
  rw [e2] at f2
  exact ⟨f1, f2⟩

include h in
/-- Islands far from each other. -/
lemma isC_glue {Y Z : Finset Plane} (hf : ∀ Λ ∈ isC P.M P.K (Y.image (cellIx P.M)), ∀ Λ' ∈ isC P.M P.K (Z.image (cellIx P.M)), Far Λ Λ') :
    isC P.M P.K ((Y ∪ Z).image (cellIx P.M)) = isC P.M P.K (Y.image (cellIx P.M)) ∪ isC P.M P.K (Z.image (cellIx P.M)) := IX_union h.M0 hf

lemma mem_reg {W : Finset Site} {X : Finset Plane} (hX : (X : Set Plane) ⊆ region (W : Set Site)) {x : Plane} (hx : x ∈ X) : sqIx x ∈ W :=
  Finset.mem_coe.mp (mem_region.mp (hX (Finset.mem_coe.mpr hx)))

include h in
/-- One outer island is split off.  The attraction by the rest is estimated by `u_Λ`. -/
theorem peel {Λ W : Finset Site} (hΛ : Λ ⊆ W) {s : ℝ} (hs : s ≤ 1) {𝒢 𝒢₁ h₂ : Finset Site → ℝ≥0∞}
    (h𝒢₁ : ∀ O ⊆ Cl.cells P.M (W \ Λ), 𝒢₁ O ≠ ∞) (hh₂ : ∀ O ⊆ Cl.cells P.M Λ, h₂ O ≠ ∞)
    (hle : ∀ Y Z : Finset Plane, (Y : Set Plane) ⊆ region ((W \ Λ : Finset Site) : Set Site) → (Z : Set Plane) ⊆ region (Λ : Set Site) →
      Λ ∈ isC P.M P.K ((Y ∪ Z).image (cellIx P.M)) → isC P.M P.K (Z.image (cellIx P.M)) = {Λ} →
      isC P.M P.K (Y.image (cellIx P.M)) = (isC P.M P.K ((Y ∪ Z).image (cellIx P.M))).erase Λ →
      𝒢 ((Y ∪ Z).image (cellIx P.M)) ≤ 𝒢₁ (Y.image (cellIx P.M)) *
        (ENNReal.ofReal (Real.exp (s * P.β * P.uu W (Z.image (cellIx P.M)))) * h₂ (Z.image (cellIx P.M)))) :
    P.Int W (fun O => if Λ ∈ isC P.M P.K O then 𝒢 O else 0) ≤
      ENNReal.ofReal (Real.exp (bd (Λ : Set Site))) * (P.Int (W \ Λ) 𝒢₁ * P.Int Λ fun O => P.oneI Λ O * h₂ O) := by
  classical
  have h1 := two_piece h hΛ (𝒢 := fun O => if Λ ∈ isC P.M P.K O then 𝒢 O else 0) (𝒢₁ := 𝒢₁)
    (𝒢₂ := fun O => if isC P.M P.K O = {Λ} then ENNReal.ofReal (Real.exp (s * P.β * P.uu W O)) * h₂ O else 0) h𝒢₁
    (fun O hO => by
      split_ifs
      · exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hh₂ O hO)
      · exact ENNReal.zero_ne_top) fun Y Z hY hZ => ?_
  · refine h1.trans (mul_le_mul_right (mul_le_mul_right (Int_mono h fun O _ => ?_) _) _)
    unfold oneI
    split_ifs with h2
    · rw [mul_right_comm, ← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_add]
      refine mul_le_mul_left (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_)) _
      have e : P.uu Λ O = P.uu W O + ∑ c ∈ O, ∑ c' ∈ Cl.cells P.M (W \ Λ), attr P.n P.M c c' := by
        unfold uu; rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun c _ => (out_split h hΛ c).symm
      rw [e, mul_add]
      have h3 := mul_nonneg h.β0.le (uu_nonneg (P := P) W O)
      have h4 := mul_le_mul_of_nonneg_right hs h3
      linarith
    · rw [zero_mul, zero_mul]
  · by_cases h2 : Λ ∈ isC P.M P.K ((Y ∪ Z).image (cellIx P.M))
    · obtain ⟨a, b⟩ := split_isl h (fun y hy => (Finset.mem_sdiff.mp (mem_reg hY hy)).2) (fun z hz => mem_reg hZ hz) h2
      rw [ite_eq_left h2, ite_eq_left a]
      exact hle Y Z hY hZ h2 a b
    · rw [ite_eq_right h2]; exact zero_le

include h in
/-- (P), for one island. -/
theorem isl_prob {𝒜 : Finset Site → Prop} {s : ℝ} (hs0 : 0 ≤ s) (hs : s ≤ 1) {W Λ : Finset Site} (hA : P.FF Λ ≤ P.wt Λ * P.ZZ 𝒜 0 Λ) :
    P.Int W (fun O => if Λ ∈ isC P.M P.K O then P.gs 𝒜 s W O else 0) ≤
      ENNReal.ofReal (Real.exp (-(P.γ / 2 * P.β - 1) * bd (Λ : Set Site))) * P.ZZ 𝒜 s W := by
  classical
  by_cases hΛ' : Λ ⊆ intr W
  swap
  · refine le_trans (le_of_eq ?_) zero_le
    unfold Int
    rw [show (fun X : Finset Plane => (if Λ ∈ isC P.M P.K (X.image (cellIx P.M)) then P.gs 𝒜 s W (X.image (cellIx P.M)) else 0) * P.g X) = fun _ => 0 from
      funext fun X => ?_]
    · have := cI_mul_left (D := region (W : Set Site)) (MF.g (P := P)) 0
      simpa using this
    · split_ifs with h1
      · have : P.gs 𝒜 s W (X.image (cellIx P.M)) = 0 := by
          by_contra hc; exact hΛ' (gs_pos_iff.mp hc Λ h1).2
        rw [this, zero_mul]
      · rw [zero_mul]
  have hΛ : Λ ⊆ W := hΛ'.trans (intr_subset W)
  set 𝒢₁ : Finset Site → ℝ≥0∞ := fun O => if ∀ Λ' ∈ isC P.M P.K O, (𝒜 Λ' ∧ Λ' ⊆ intr W) ∧ Disjoint Λ' Λ then
    ENNReal.ofReal (Real.exp (s * P.β * P.uu W O)) else 0 with h𝒢₁
  have h𝒢₁top : ∀ O, 𝒢₁ O ≠ ∞ := fun O => by rw [h𝒢₁]; dsimp only; split_ifs; exacts [ENNReal.ofReal_ne_top, ENNReal.zero_ne_top]
  have h1 := peel h hΛ hs (𝒢 := P.gs 𝒜 s W) (𝒢₁ := 𝒢₁) (h₂ := fun _ => 1) (fun O _ => h𝒢₁top O) (fun _ _ => ENNReal.one_ne_top) fun Y Z hY hZ hΛX hZi hYi => ?_
  · simp only [mul_one] at h1
    have h2 : P.Int (W \ Λ) 𝒢₁ * P.ZZ 𝒜 0 Λ ≤ P.ZZ 𝒜 s W := by
      refine two_piece_ge h hΛ fun Y Z hY hZ h0 => ?_
      have h3 : ∀ Λ' ∈ isC P.M P.K (Y.image (cellIx P.M)), (𝒜 Λ' ∧ Λ' ⊆ intr W) ∧ Disjoint Λ' Λ := by
        by_contra hc; exact left_ne_zero_of_mul h0 (by rw [h𝒢₁]; exact ite_eq_right hc)
      have h4 := gs_pos_iff.mp (right_ne_zero_of_mul h0)
      have hf : ∀ A ∈ isC P.M P.K (Y.image (cellIx P.M)), ∀ B ∈ isC P.M P.K (Z.image (cellIx P.M)), Far A B := fun A hA B hB =>
        ⟨(h3 A hA).2.mono_right ((h4 B hB).2.trans (intr_subset _)), fun x hx y hy hxy =>
          Finset.disjoint_left.mp (h3 A hA).2 hx ((mem_intr.mp ((h4 B hB).2 hy)).2 x hxy.symm)⟩
      refine ⟨?_, fun y hy z hz => one_le_dist_isl h.M0 h.hK (fun A hA B hB => (hf A hA B hB).1) hy hz⟩
      rw [gs_eq h4, zero_mul, zero_mul, Real.exp_zero, ENNReal.ofReal_one, mul_one, gs_eq]
      · rw [h𝒢₁]; dsimp only; rw [ite_eq_left h3]
        exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
          (uu_mono W (Finset.image_subset_image Finset.subset_union_left)) (mul_nonneg hs0 h.β0.le)))
      · intro Λ' hΛ''
        rw [isC_glue h hf] at hΛ''
        rcases Finset.mem_union.mp hΛ'' with h5 | h5
        · exact (h3 Λ' h5).1
        · exact ⟨(h4 Λ' h5).1, (h4 Λ' h5).2.trans (intr_mono' hΛ)⟩
    refine h1.trans ?_
    calc _ ≤ ENNReal.ofReal (Real.exp (bd (Λ : Set Site))) * (P.Int (W \ Λ) 𝒢₁ * (P.wt Λ * P.ZZ 𝒜 0 Λ)) :=
          mul_le_mul_right (mul_le_mul_right hA _) _
      _ = ENNReal.ofReal (Real.exp (bd (Λ : Set Site))) * P.wt Λ * (P.Int (W \ Λ) 𝒢₁ * P.ZZ 𝒜 0 Λ) := by ring
      _ ≤ ENNReal.ofReal (Real.exp (bd (Λ : Set Site))) * P.wt Λ * P.ZZ 𝒜 s W := mul_le_mul_right h2 _
      _ = _ := by
          unfold wt
          rw [← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_add]
          congr 3; ring
  · rw [mul_one]
    by_cases h0 : P.gs 𝒜 s W ((Y ∪ Z).image (cellIx P.M)) = 0
    · rw [h0]; exact zero_le
    have h3 := gs_pos_iff.mp h0
    rw [gs_eq h3, h𝒢₁]
    dsimp only
    rw [ite_eq_left, ← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_add, ← mul_add, Finset.image_union]
    · exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (uu_union_le _ _ _) (mul_nonneg hs0 h.β0.le)))
    · intro Λ' hΛ''
      rw [hYi] at hΛ''
      obtain ⟨a, b⟩ := Finset.mem_erase.mp hΛ''
      exact ⟨h3 Λ' b, (isC_far b hΛX a).1⟩

include h in
/-- Superadditivity. -/
theorem ZZ_super {A B : Finset Site} (hd : Disjoint A B) (𝒜 : Finset Site → Prop) : P.ZZ 𝒜 0 A * P.ZZ 𝒜 0 B ≤ P.ZZ 𝒜 0 (A ∪ B) := by
  classical
  have e : (A ∪ B) \ B = A := by rw [Finset.union_sdiff_right]; exact Finset.sdiff_eq_self_of_disjoint hd
  have h1 := two_piece_ge h (Λ := B) (W := A ∪ B) Finset.subset_union_right (𝒢 := P.gs 𝒜 0 (A ∪ B)) (𝒢₁ := P.gs 𝒜 0 A) (𝒢₂ := P.gs 𝒜 0 B)
    fun Y Z hY hZ h0 => ?_
  · rw [e] at h1; exact h1
  · have h3 := gs_pos_iff.mp (left_ne_zero_of_mul h0)
    have h4 := gs_pos_iff.mp (right_ne_zero_of_mul h0)
    have hf : ∀ a ∈ isC P.M P.K (Y.image (cellIx P.M)), ∀ b ∈ isC P.M P.K (Z.image (cellIx P.M)), Far a b := fun a ha b hb =>
      far_of_intr hd (h3 a ha).2 (h4 b hb).2
    refine ⟨?_, fun y hy z hz => one_le_dist_isl h.M0 h.hK (fun A hA B hB => (hf A hA B hB).1) hy hz⟩
    rw [gs_eq h3, gs_eq h4, gs_eq]
    · simp
    · intro Λ' hΛ'
      rw [isC_glue h hf] at hΛ'
      rcases Finset.mem_union.mp hΛ' with h5 | h5
      · exact ⟨(h3 Λ' h5).1, (h3 Λ' h5).2.trans (intr_mono' Finset.subset_union_left)⟩
      · exact ⟨(h4 Λ' h5).1, (h4 Λ' h5).2.trans (intr_mono' Finset.subset_union_right)⟩

end Prm

/-! ### Superadditive set functions -/

/-- Upper bounds from lower bounds, by tilings. -/
theorem set_upper {f : Finset Site → ℝ} {p δ : ℝ} (hf : ∀ x G, f (tr x G) = f G) (hs : ∀ A B, Disjoint A B → f A + f B ≤ f (A ∪ B))
    (hl : ∀ G : Finset Site, p * G.card - δ * bd (G : Set Site) ≤ f G) (hδ : 0 ≤ δ) (hu : ∀ M, f (box M) ≤ p * (M : ℝ) ^ 2) (G : Finset Site) :
    f G ≤ p * G.card + δ * bd (G : Set Site) := by
  classical
  obtain ⟨m, hm, htile⟩ := exists_tiling G
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  have key : ∀ k : ℕ, 1 ≤ k → f G ≤ p * G.card + δ * bd (G : Set Site) + δ * (4 * m) / k := by
    intro k hk1
    have hk0 : (0 : ℝ) < k := by exact_mod_cast hk1
    obtain ⟨X, hX, hX1, hX2⟩ := htile k
    set T := X.biUnion fun x => tr x G with hT
    have hdis : ∀ x ∈ X, ∀ x' ∈ X, x ≠ x' → Disjoint (tr x G) (tr x' G) := fun x hx x' hx' hne =>
      Finset.disjoint_left.mpr fun u hu hu' => (hX2 x hx x' hx' hne u hu u hu').1 rfl
    have hTQ : T ⊆ box (k * m) := Finset.biUnion_subset.mpr fun x hx u hu => (hX1 x hx u hu).1
    have h1 : ∀ Y ⊆ X, (Y.card : ℝ) * f G ≤ f (Y.biUnion fun x => tr x G) ∧ bd ((Y.biUnion fun x => tr x G : Finset Site) : Set Site) ≤ Y.card * bd (G : Set Site) := by
      intro Y
      induction Y using Finset.induction_on with
      | empty =>
        intro _
        rw [Finset.biUnion_empty, Finset.card_empty, Nat.cast_zero, zero_mul, zero_mul]
        have := hs ∅ ∅ (Finset.disjoint_empty_left _)
        have h2 := hl ∅
        rw [Finset.card_empty, bd_empty] at h2
        exact ⟨by simpa using h2, by rw [bd_empty]⟩
      | insert x Y hx ih =>
        intro hY
        obtain ⟨h2, h3⟩ := ih fun y hy => hY (Finset.mem_insert_of_mem hy)
        have h4 : Disjoint (tr x G) (Y.biUnion fun x => tr x G) := (Finset.disjoint_biUnion_right _ _ _).mpr fun y hy =>
          hdis x (hY (Finset.mem_insert_self _ _)) y (hY (Finset.mem_insert_of_mem hy)) fun he => hx (he ▸ hy)
        rw [Finset.biUnion_insert, Finset.card_insert_of_notMem hx]
        have h5 := hs _ _ h4
        rw [hf] at h5
        have h6 := bd_union h4
        rw [bd_tr] at h6
        refine ⟨by push_cast; linarith, ?_⟩
        rw [add_mul, one_mul]; omega
    obtain ⟨h2, h3⟩ := h1 X (Finset.Subset.refl X)
    rw [← hT, hX] at h2 h3
    have h4 := hs T (box (k * m) \ T) Finset.disjoint_sdiff
    rw [Finset.union_sdiff_of_subset hTQ] at h4
    have h5 := hl (box (k * m) \ T)
    have h6 := hu (k * m)
    have h7 : ((box (k * m) \ T).card : ℝ) = ((k * m : ℕ) : ℝ) ^ 2 - (k : ℝ) ^ 2 * G.card := by
      have a := Finset.card_sdiff_add_card_eq_card hTQ
      have b : T.card = k ^ 2 * G.card := by
        rw [hT, Finset.card_biUnion hdis, Finset.sum_congr rfl fun x _ => card_tr x G, Finset.sum_const, hX, smul_eq_mul]
      rw [b, card_box] at a
      have : ((box (k * m) \ T).card : ℝ) + (k : ℝ) ^ 2 * G.card = ((k * m : ℕ) : ℝ) ^ 2 := by exact_mod_cast a
      linarith
    have h8 : (bd ((box (k * m) \ T : Finset Site) : Set Site) : ℝ) ≤ 4 * (k * m) + (k : ℝ) ^ 2 * bd (G : Set Site) := by
      have a := bd_sdiff_le' (W := box (k * m)) (T := T) hTQ
      have b := bd_box_le (k * m)
      have c : bd ((box (k * m) \ T : Finset Site) : Set Site) ≤ 4 * (k * m) + k ^ 2 * bd (G : Set Site) := by omega
      exact_mod_cast c
    rw [h7] at h5
    have h9 := mul_le_mul_of_nonneg_left h8 hδ
    push_cast at h2 h5 h6 h9
    have h10 : (k : ℝ) ^ 2 * f G ≤ (k : ℝ) ^ 2 * (p * G.card + δ * bd (G : Set Site) + δ * (4 * m) / k) := by
      have h11 : (k : ℝ) ^ 2 * (δ * (4 * m) / k) = δ * (4 * m) * k := by field_simp
      rw [mul_add, h11]
      linarith
    exact le_of_mul_le_mul_left h10 (by positivity)
  refine le_of_forall_pos_le_add fun η hη => ?_
  obtain ⟨N, hN⟩ := exists_nat_gt (δ * (4 * m) / η)
  have hk0 : (0 : ℝ) < (N + 1 : ℕ) := by positivity
  refine (key (N + 1) (by omega)).trans ?_
  have : δ * (4 * m) / (N + 1 : ℕ) ≤ η := by
    rw [div_le_iff₀ hk0]
    have := (div_lt_iff₀ hη).mp hN
    push_cast; linarith
  linarith

end LJ.Low