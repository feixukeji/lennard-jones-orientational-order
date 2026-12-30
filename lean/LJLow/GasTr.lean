import LJLow.GasLoss

/-! # Translations of the gas -/

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace LJ.Low

open LJ LJ.LowStatement

lemma IsIsl.tr {N : Finset Site} {L : Finset (Finset Site)} (h : IsIsl N L) (x : Site) : IsIsl (Low.tr x N) (L.image (Low.tr x)) := by
  refine ⟨fun Λ hΛ => ?_, fun Λ hΛ => ?_, fun Λ hΛ Λ' hΛ' hne => ?_, fun q hq => ?_⟩
  · obtain ⟨Λ₀, h1, rfl⟩ := Finset.mem_image.mp hΛ; exact (h.inC Λ₀ h1).tr x
  · obtain ⟨Λ₀, h1, rfl⟩ := Finset.mem_image.mp hΛ
    obtain ⟨C, a, b, c⟩ := h.core Λ₀ h1
    exact ⟨Low.tr x C, tr_subset.mpr a, ⟨tr_nonempty.mpr b.1, b.2.tr x⟩, c.tr x⟩
  · obtain ⟨Λ₀, h1, rfl⟩ := Finset.mem_image.mp hΛ
    obtain ⟨Λ₁, h2, rfl⟩ := Finset.mem_image.mp hΛ'
    exact far_tr.mpr (h.far Λ₀ h1 Λ₁ h2 fun he => hne (he ▸ rfl))
  · obtain ⟨Λ, h1, h2⟩ := h.cov _ (mem_tr.mp hq)
    exact ⟨Low.tr x Λ, Finset.mem_image_of_mem _ h1, mem_tr.mpr h2⟩

lemma isl_tr (x : Site) (N : Finset Site) : isl (tr x N) = (isl N).image (tr x) := isl_eq ((isl_spec N).tr x)

/-- `M x`. -/
def mx (M : ℕ) (x : Site) : Site := (M * x.1, M * x.2)

lemma cellSq_mx {M : ℕ} (hM : 0 < M) (c x : Site) : cellSq M (c + mx M x) = cellSq M c + x := by
  have hM' : (M : ℤ) ≠ 0 := by exact_mod_cast hM.ne'
  unfold cellSq mx
  ext
  · simp [Int.add_mul_ediv_left _ _ hM']
  · simp [Int.add_mul_ediv_left _ _ hM']

lemma nbC_tr {M : ℕ} (hM : 0 < M) (K : ℕ) (x : Site) (O : Finset Site) : nbC M K (tr (mx M x) O) = tr x (nbC M K O) := by
  ext q
  unfold nbC
  simp only [Finset.mem_biUnion, mem_tr, Finset.mem_Icc, Prod.le_def]
  constructor
  · rintro ⟨c, hc, h⟩
    refine ⟨c - mx M x, hc, ?_⟩
    have h1 := cellSq_mx hM (c - mx M x) x
    rw [sub_add_cancel] at h1
    rw [h1] at h
    simp only [Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub] at h ⊢
    omega
  · rintro ⟨c, hc, h⟩
    refine ⟨c + mx M x, by rwa [add_sub_cancel_right], ?_⟩
    rw [cellSq_mx hM]
    simp only [Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub] at h ⊢
    omega

lemma isC_tr {M : ℕ} (hM : 0 < M) (K : ℕ) (x : Site) (O : Finset Site) : isC M K (tr (mx M x) O) = (isC M K O).image (tr x) := by
  unfold isC; rw [nbC_tr hM, isl_tr]

/-- A vector with integer coordinates. -/
noncomputable def dgv (x : Site) : Plane := !₂[(x.1 : ℝ), (x.2 : ℝ)]

lemma cellIx_dgv (M : ℕ) (z : Plane) (x : Site) : cellIx M (z + dgv x) = cellIx M z + mx M x := by
  unfold cellIx mx dgv
  ext
  · simp only [PiLp.add_apply, Prod.fst_add]
    have : (M : ℝ) * (z 0 + x.1) = M * z 0 + ((M * x.1 : ℤ) : ℝ) := by push_cast; ring
    change ⌊(M : ℝ) * (z 0 + x.1)⌋ = _
    rw [this, Int.floor_add_intCast]
  · simp only [PiLp.add_apply, Prod.snd_add]
    have : (M : ℝ) * (z 1 + x.2) = M * z 1 + ((M * x.2 : ℤ) : ℝ) := by push_cast; ring
    change ⌊(M : ℝ) * (z 1 + x.2)⌋ = _
    rw [this, Int.floor_add_intCast]

lemma sqIx_dgv (z : Plane) (x : Site) : sqIx (z + dgv x) = sqIx z + x := by
  unfold sqIx dgv
  ext
  · simp [Int.floor_add_intCast]
  · simp [Int.floor_add_intCast]

lemma cI_shift (D : Set Plane) (t : Plane) (F : Finset Plane → ℝ≥0∞) : cI ((· + t) ⁻¹' D) (fun X => F (X.image (· + t))) = cI D F := by
  unfold cI
  refine tsum_congr fun k => ?_
  congr 1
  unfold cT
  have h := (measurePreserving_add_right (volume : Measure (Fin k → Plane)) fun _ => t).setLIntegral_comp_preimage_emb
    (MeasurableEquiv.addRight (fun _ : Fin k => t)).measurableEmbedding (fun x => F (im x)) {x : Fin k → Plane | ∀ i, x i ∈ D}
  rw [← h]
  refine lintegral_congr fun x => ?_
  congr 1
  unfold im
  dsimp only
  rw [Finset.image_image]; rfl

lemma region_tr (x : Site) (W : Finset Site) : (· + dgv x) ⁻¹' region ((tr x W : Finset Site) : Set Site) = region (W : Set Site) := by
  ext z
  rw [mem_preimage, mem_region, mem_region, sqIx_dgv, Finset.mem_coe, Finset.mem_coe, mem_tr, add_sub_cancel_right]

namespace Prm

variable {P : Prm} (h : P.Ok)

lemma g_shift (t : Plane) (X : Finset Plane) : P.g (X.image (· + t)) = P.g X := by
  have hinj : Function.Injective (· + t) := add_left_injective _
  unfold g gW
  rw [Finset.card_image_of_injective _ hinj]
  unfold EF
  rw [Finset.sum_image fun a _ b _ h => hinj h]
  simp_rw [Finset.sum_image fun a _ b _ h => hinj h, add_sub_add_right_eq_sub]

lemma image_cellIx (X : Finset Plane) (x : Site) : (X.image (· + dgv x)).image (cellIx P.M) = tr (mx P.M x) (X.image (cellIx P.M)) := by
  ext c
  rw [mem_tr]
  simp only [Finset.mem_image, exists_exists_and_eq_and]
  refine exists_congr fun z => and_congr_right fun _ => ?_
  rw [cellIx_dgv]
  exact ⟨fun h => by rw [← h, add_sub_cancel_right], fun h => by rw [h, sub_add_cancel]⟩

lemma Int_tr (x : Site) (W : Finset Site) (𝒢 : Finset Site → ℝ≥0∞) : P.Int (tr x W) 𝒢 = P.Int W fun O => 𝒢 (tr (mx P.M x) O) := by
  unfold Int
  rw [← cI_shift _ (dgv x), region_tr]
  congr 1
  funext X
  rw [image_cellIx, g_shift]

include h in
lemma out_tr (x : Site) (G : Finset Site) (c : Site) : P.out (tr x G) (c + mx P.M x) = P.out G c := by
  unfold out
  rw [← (Equiv.addRight (mx P.M x)).tsum_eq]
  refine tsum_congr fun c' => ?_
  rw [Equiv.coe_addRight, cellSq_mx h.M0, Cl.attr_eq P.n c c', Cl.attr_eq, add_sub_add_right_eq_sub]
  exact if_congr add_mem_tr rfl rfl

include h in
lemma uu_tr (x : Site) (G O : Finset Site) : P.uu (tr x G) (tr (mx P.M x) O) = P.uu G O := by
  unfold uu
  rw [show tr (mx P.M x) O = O.map (Equiv.addRight (mx P.M x)).toEmbedding from rfl, Finset.sum_map]
  exact Finset.sum_congr rfl fun c _ => out_tr h x G c

include h in
lemma gs_tr {𝒜 : Finset Site → Prop} (h𝒜 : ∀ x Λ, 𝒜 (tr x Λ) ↔ 𝒜 Λ) (s : ℝ) (x : Site) (W O : Finset Site) :
    P.gs 𝒜 s (tr x W) (tr (mx P.M x) O) = P.gs 𝒜 s W O := by
  classical
  unfold gs
  rw [uu_tr h, isC_tr h.M0]
  refine if_congr ?_ rfl rfl
  simp only [Finset.forall_mem_image, h𝒜, intr_tr, tr_subset]

include h in
lemma ZZ_tr {𝒜 : Finset Site → Prop} (h𝒜 : ∀ x Λ, 𝒜 (tr x Λ) ↔ 𝒜 Λ) (s : ℝ) (x : Site) (W : Finset Site) : P.ZZ 𝒜 s (tr x W) = P.ZZ 𝒜 s W := by
  unfold ZZ
  rw [Int_tr]
  congr 1
  funext O
  exact gs_tr h h𝒜 s x W O

include h in
lemma FF_tr (x : Site) (Λ : Finset Site) : P.FF (tr x Λ) = P.FF Λ := by
  unfold FF
  rw [Int_tr]
  congr 1
  funext O
  unfold oneI
  rw [uu_tr h, isC_tr h.M0]
  refine if_congr ⟨fun h1 => ?_, fun h1 => by rw [h1, Finset.image_singleton]⟩ rfl rfl
  exact Finset.image_injective (tr_injective x) (by rw [h1, Finset.image_singleton])

include h in
/-- The gas with a general class which depends on the islands with fewer sites only. -/
lemma adm_tr (x : Site) (Λ : Finset Site) : P.Adm (tr x Λ) ↔ P.Adm Λ := by
  classical
  induction hk : Λ.card using Nat.strong_induction_on generalizing Λ with
  | _ k ih =>
    subst hk
    rw [adm_iff, adm_iff, FF_tr h]
    have h1 : P.wt (tr x Λ) = P.wt Λ := by unfold wt; rw [bd_tr]
    have h2 : P.ZZ P.Adm 0 (tr x Λ) = P.ZZ P.Adm 0 Λ := by
      unfold ZZ
      rw [Int_tr]
      congr 1
      funext O
      unfold gs
      rw [uu_tr h, isC_tr h.M0]
      refine if_congr ?_ rfl rfl
      simp only [Finset.forall_mem_image, intr_tr, tr_subset]
      refine forall₂_congr fun Λ' hΛ' => ?_
      constructor
      · rintro ⟨a, b⟩; exact ⟨(ih _ (card_lt_of_intr (isC_inC hΛ').1 b) Λ' rfl).mp a, b⟩
      · rintro ⟨a, b⟩; exact ⟨(ih _ (card_lt_of_intr (isC_inC hΛ').1 b) Λ' rfl).mpr a, b⟩
    rw [h1, h2]

end Prm

end LJ.Low