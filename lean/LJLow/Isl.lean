import LJLow.Mult
import LJLow.GasPhase

/-!
# Islands

For a finite set `N ⊆ ℤ²` let `isl N` be the family of the maximal hulls of the components of `N`.  It is the only family `L` of finite
connected sets without holes with the following properties: different members of `L` are disjoint and not adjacent, `N ⊆ ⋃ L`, and each
`Λ ∈ L` is the hull of a connected set `C ⊆ N`.

The outer islands of a configuration `X` are the members of `isl 𝒩(X)`.
-/

open MeasureTheory Set Filter Topology SimpleGraph
open scoped ENNReal

namespace LJ.Low

open LJ LJ.LowStatement

structure IsIsl (N : Finset Site) (L : Finset (Finset Site)) : Prop where
  inC : ∀ Λ ∈ L, InC Λ
  core : ∀ Λ ∈ L, ∃ C ⊆ N, Cl C ∧ IsSol Λ C
  far : ∀ Λ ∈ L, ∀ Λ' ∈ L, Λ ≠ Λ' → Far Λ Λ'
  cov : ∀ q ∈ N, ∃ Λ ∈ L, q ∈ Λ

lemma nbr_closed_reachable {A H : Set Site} (hc : ∀ x ∈ H, ∀ y ∈ A, Nbr x y → y ∈ H) {x y : Site} (hx : x ∈ H) (h : (gr A).Reachable x y) : y ∈ H := by
  rw [reachable_iff_reflTransGen] at h
  induction h with
  | refl => exact hx
  | tail _ h ih => exact hc _ ih _ h.2.1 h.2.2

/-- A connected set which is covered by a family of sets without contact is contained in one of them. -/
lemma conn_in {L : Finset (Finset Site)} (hfar : ∀ Λ ∈ L, ∀ Λ' ∈ L, Λ ≠ Λ' → Far Λ Λ') {C : Finset Site} (hC : PConn (C : Set Site))
    (hcov : ∀ q ∈ C, ∃ Λ ∈ L, q ∈ Λ) {Λ : Finset Site} (hΛ : Λ ∈ L) {x : Site} (hx : x ∈ C) (hxΛ : x ∈ Λ) : C ⊆ Λ := fun y hy => by
  refine Finset.mem_coe.mp (nbr_closed_reachable (A := (C : Set Site)) (H := (Λ : Set Site)) (fun u hu v hv huv => ?_) (Finset.mem_coe.mpr hxΛ)
    (hC x (Finset.mem_coe.mpr hx) y (Finset.mem_coe.mpr hy)))
  obtain ⟨Λ', hΛ', hv'⟩ := hcov v (Finset.mem_coe.mp hv)
  by_cases h : Λ = Λ'
  · rw [h]; exact Finset.mem_coe.mpr hv'
  · exact absurd huv ((hfar Λ hΛ Λ' hΛ' h).2 u (Finset.mem_coe.mp hu) v hv')

lemma IsIsl.eq_of_mem {N : Finset Site} {L : Finset (Finset Site)} (h : IsIsl N L) {Λ Λ' : Finset Site} (hΛ : Λ ∈ L) (hΛ' : Λ' ∈ L) {x : Site} (hx : x ∈ Λ)
    (hx' : x ∈ Λ') : Λ = Λ' := by
  by_contra hne
  exact Finset.disjoint_left.mp (h.far Λ hΛ Λ' hΛ' hne).1 hx hx'

lemma IsIsl.le {N : Finset Site} {L L' : Finset (Finset Site)} (h : IsIsl N L) (h' : IsIsl N L') {Λ : Finset Site} (hΛ : Λ ∈ L) : ∃ Λ' ∈ L', Λ ⊆ Λ' := by
  obtain ⟨C, hCN, hC, hs⟩ := h.core Λ hΛ
  obtain ⟨x, hx⟩ := hC.1
  obtain ⟨Λ', hΛ', hx'⟩ := h'.cov x (hCN hx)
  exact ⟨Λ', hΛ', subset_of_rim (h'.inC Λ' hΛ').2.2 (conn_in h'.far hC.2 (fun q hq => h'.cov q (hCN hq)) hΛ' hx hx') hs.rim⟩

lemma IsIsl.sub {N : Finset Site} {L L' : Finset (Finset Site)} (h : IsIsl N L) (h' : IsIsl N L') : L ⊆ L' := fun Λ hΛ => by
  obtain ⟨Λ', hΛ', h1⟩ := h.le h' hΛ
  obtain ⟨Λ'', hΛ'', h2⟩ := h'.le h hΛ'
  obtain ⟨x, hx⟩ := (h.inC Λ hΛ).1
  have h3 := h.eq_of_mem hΛ hΛ'' hx (h2 (h1 hx))
  have h4 : Λ = Λ' := Finset.Subset.antisymm h1 (h3 ▸ h2)
  rw [h4]; exact hΛ'

lemma IsIsl.unique {N : Finset Site} {L L' : Finset (Finset Site)} (h : IsIsl N L) (h' : IsIsl N L') : L = L' :=
  Finset.Subset.antisymm (h.sub h') (h'.sub h)

theorem exists_isIsl (N : Finset Site) : ∃ L, IsIsl N L := by
  classical
  -- the components
  set cp : Site → Finset Site := fun q => N.filter fun x => x ∈ pcomp (N : Set Site) q with hcp
  have hcpe : ∀ q, (cp q : Set Site) = pcomp (N : Set Site) q := fun q => by
    ext y; simp only [hcp, Finset.coe_filter, Set.mem_ofPred_eq]
    exact ⟨fun h => h.2, fun h => ⟨Finset.mem_coe.mp h.1, h⟩⟩
  have hself : ∀ q ∈ N, q ∈ cp q := fun q hq => by
    rw [← Finset.mem_coe, hcpe]; exact self_mem_compOf (Finset.mem_coe.mpr hq)
  have hCl : ∀ q ∈ N, Cl (cp q) := fun q hq => ⟨⟨q, hself q hq⟩, by rw [hcpe]; exact fun x hx y hy => compOf_conn hx hy⟩
  have hclosed : ∀ q x y, x ∈ cp q → y ∈ N → Nbr x y → y ∈ cp q := fun q x y hx hy hxy => by
    rw [← Finset.mem_coe, hcpe] at hx ⊢
    exact compOf_adj hx (Finset.mem_coe.mpr hy) hxy
  have hsubN : ∀ q, cp q ⊆ N := fun q => Finset.filter_subset _ _
  have hfarc : ∀ q ∈ N, ∀ q' ∈ N, cp q ≠ cp q' → Far (cp q) (cp q') := fun q hq q' hq' hne => by
    have key : ∀ a ∈ N, ∀ b ∈ N, ∀ x, x ∈ cp a → x ∈ cp b → cp a ⊆ cp b := fun a ha b hb x hxa hxb y hy =>
      Finset.mem_coe.mp (nbr_closed_reachable (A := (cp a : Set Site)) (H := (cp b : Set Site))
        (fun u hu v hv huv => Finset.mem_coe.mpr (hclosed b u v (Finset.mem_coe.mp hu) (hsubN a (Finset.mem_coe.mp hv)) huv)) (Finset.mem_coe.mpr hxb)
        ((hCl a ha).2 x (Finset.mem_coe.mpr hxa) y (Finset.mem_coe.mpr hy)))
    have key2 : ∀ x, x ∈ cp q → x ∈ cp q' → False := fun x h1 h2 => hne (Finset.Subset.antisymm (key q hq q' hq' x h1 h2) (key q' hq' q hq x h2 h1))
    exact ⟨Finset.disjoint_left.mpr fun x h1 h2 => key2 x h1 h2, fun x hx y hy hxy => key2 y (hclosed q x y hx (hsubN q' hy) hxy) hy⟩
  have hhull : ∀ q ∈ N, ∃ Λ, InC Λ ∧ IsSol Λ (cp q) := fun q hq => exists_hull (hCl q hq)
  choose! hl hl1 hl2 using hhull
  set L := (N.image hl).filter fun Λ => ∀ Λ' ∈ N.image hl, Λ ⊆ Λ' → Λ' = Λ with hL
  have hmemL : ∀ Λ ∈ L, ∃ q ∈ N, hl q = Λ := fun Λ hΛ => Finset.mem_image.mp (Finset.mem_filter.mp hΛ).1
  refine ⟨L, fun Λ hΛ => ?_, fun Λ hΛ => ?_, fun Λ hΛ Λ' hΛ' hne => ?_, fun q hq => ?_⟩
  · obtain ⟨q, hq, rfl⟩ := hmemL Λ hΛ; exact hl1 q hq
  · obtain ⟨q, hq, rfl⟩ := hmemL Λ hΛ; exact ⟨cp q, hsubN q, hCl q hq, hl2 q hq⟩
  · obtain ⟨q, hq, rfl⟩ := hmemL Λ hΛ
    obtain ⟨q', hq', rfl⟩ := hmemL Λ' hΛ'
    have hc : cp q ≠ cp q' := fun h => hne (hull_unique (hl1 q hq) (hl1 q' hq') (hl2 q hq) (h ▸ hl2 q' hq'))
    have hin : ∀ a ∈ N, ∀ b ∈ N, hl b ∈ L → hl b ≠ hl a → ¬ ∃ H ∈ scs (hl a \ cp a), cp b ⊆ intr H := fun a ha b hb hbL hba ⟨H, hH, hsub⟩ => by
      have h1 : hl b ⊆ H := subset_of_rim ((hl2 a ha).inH (hl1 a ha).2.1 (hCl a ha).1 hH).2.2.sconn (hsub.trans (intr_subset H)) (hl2 b hb).rim
      exact hba ((Finset.mem_filter.mp hbL).2 _ (Finset.mem_image_of_mem hl ha) (h1.trans ((scs_subset hH).trans Finset.sdiff_subset))).symm
    rcases dichotomy (hl2 q hq) (hl1 q hq) (hCl q' hq') (hl2 q' hq') (hfarc q hq q' hq' hc) with h | h | h
    · exact absurd h (hin q hq q' hq' hΛ' hne.symm)
    · exact h
    · rcases dichotomy (hl2 q' hq') (hl1 q' hq') (hCl q hq) (hl2 q hq) (hfarc q' hq' q hq hc.symm) with h' | h' | h'
      · exact absurd h' (hin q' hq' q hq hΛ hne)
      · exact h'.symm
      · omega
  · -- a maximal hull
    have hne : ((N.image hl).filter fun Λ => hl q ⊆ Λ).Nonempty := ⟨hl q, Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem hl hq, Finset.Subset.refl _⟩⟩
    obtain ⟨Λ, hΛ, hmax⟩ := Finset.exists_max_image _ Finset.card hne
    obtain ⟨h1, h2⟩ := Finset.mem_filter.mp hΛ
    refine ⟨Λ, Finset.mem_filter.mpr ⟨h1, fun Λ' hΛ' hsub => ?_⟩, h2 ((hl2 q hq).sub (hself q hq))⟩
    exact (Finset.eq_of_subset_of_card_le hsub (hmax Λ' (Finset.mem_filter.mpr ⟨hΛ', h2.trans hsub⟩))).symm

/-- The family of the outer hulls of `N`. -/
noncomputable def isl (N : Finset Site) : Finset (Finset Site) := (exists_isIsl N).choose

lemma isl_spec (N : Finset Site) : IsIsl N (isl N) := (exists_isIsl N).choose_spec

lemma isl_eq {N : Finset Site} {L : Finset (Finset Site)} (h : IsIsl N L) : isl N = L := (isl_spec N).unique h

lemma isl_empty : isl ∅ = ∅ := isl_eq ⟨by simp, by simp, by simp, by simp⟩

lemma isl_union {N₁ N₂ : Finset Site} (h : ∀ Λ ∈ isl N₁, ∀ Λ' ∈ isl N₂, Far Λ Λ') : isl (N₁ ∪ N₂) = isl N₁ ∪ isl N₂ := by
  have h1 := isl_spec N₁
  have h2 := isl_spec N₂
  refine isl_eq ⟨fun Λ hΛ => ?_, fun Λ hΛ => ?_, fun Λ hΛ Λ' hΛ' hne => ?_, fun q hq => ?_⟩
  · exact (Finset.mem_union.mp hΛ).elim (h1.inC Λ) (h2.inC Λ)
  · rcases Finset.mem_union.mp hΛ with h' | h'
    · obtain ⟨C, a, b⟩ := h1.core Λ h'; exact ⟨C, a.trans Finset.subset_union_left, b⟩
    · obtain ⟨C, a, b⟩ := h2.core Λ h'; exact ⟨C, a.trans Finset.subset_union_right, b⟩
  · rcases Finset.mem_union.mp hΛ with a | a <;> rcases Finset.mem_union.mp hΛ' with b | b
    · exact h1.far Λ a Λ' b hne
    · exact h Λ a Λ' b
    · exact (h Λ' b Λ a).symm
    · exact h2.far Λ a Λ' b hne
  · rcases Finset.mem_union.mp hq with a | a
    · obtain ⟨Λ, b, c⟩ := h1.cov q a; exact ⟨Λ, Finset.mem_union_left _ b, c⟩
    · obtain ⟨Λ, b, c⟩ := h2.cov q a; exact ⟨Λ, Finset.mem_union_right _ b, c⟩

/-- Some of the islands. -/
lemma isl_part {N : Finset Site} {L : Finset (Finset Site)} (hL : L ⊆ isl N) : isl (N.filter fun q => q ∈ L.biUnion id) = L := by
  have h := isl_spec N
  refine isl_eq ⟨fun Λ hΛ => h.inC Λ (hL hΛ), fun Λ hΛ => ?_, fun Λ hΛ Λ' hΛ' => h.far Λ (hL hΛ) Λ' (hL hΛ'), fun q hq => ?_⟩
  · obtain ⟨C, a, b, c⟩ := h.core Λ (hL hΛ)
    exact ⟨C, fun q hq => Finset.mem_filter.mpr ⟨a hq, Finset.mem_biUnion.mpr ⟨Λ, hΛ, c.sub hq⟩⟩, b, c⟩
  · obtain ⟨Λ, hΛ, hq'⟩ := Finset.mem_biUnion.mp (Finset.mem_filter.mp hq).2
    exact ⟨Λ, hΛ, hq'⟩

lemma isl_rim {N Λ : Finset Site} (h : Λ ∈ isl N) : rim Λ ⊆ N := by
  obtain ⟨C, a, _, c⟩ := (isl_spec N).core Λ h
  exact c.rim.trans a

/-! ### Configurations -/

/-- `𝒩(X)` as a function of the occupied cells. -/
def nbC (M K : ℕ) (O : Finset (ℤ × ℤ)) : Finset Site :=
  O.biUnion fun c => Finset.Icc ((cellSq M c).1 - K, (cellSq M c).2 - K) ((cellSq M c).1 + K, (cellSq M c).2 + K)

/-- The outer islands as a function of the occupied cells. -/
noncomputable def isC (M K : ℕ) (O : Finset (ℤ × ℤ)) : Finset (Finset Site) := isl (nbC M K O)

/-- The outer islands of a configuration. -/
noncomputable def IX (M K : ℕ) (X : Finset Plane) : Finset (Finset Site) := isC M K (X.image (cellIx M))

section
variable {M K : ℕ} (hM : 0 < M)
include hM

lemma mem_nbC {X : Finset Plane} {q : Site} : q ∈ nbC M K (X.image (cellIx M)) ↔ ∃ x ∈ X, |q.1 - (sqIx x).1| ≤ K ∧ |q.2 - (sqIx x).2| ≤ K := by
  unfold nbC
  simp only [Finset.mem_biUnion, Finset.mem_image, exists_exists_and_eq_and, Cl.cellSq_cellIx hM, Finset.mem_Icc, Prod.le_def, abs_le]
  refine exists_congr fun x => and_congr_right fun _ => ?_
  constructor
  · rintro ⟨⟨a, b⟩, c, d⟩; exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩
  · rintro ⟨⟨a, b⟩, c, d⟩; exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩

lemma coe_nbC (X : Finset Plane) : (nbC M K (X.image (cellIx M)) : Set Site) = occNbhd K (X : Set Plane) := by
  ext q; rw [Finset.mem_coe, mem_nbC hM, mem_occNbhd]; simp

lemma nbC_union (X Y : Finset Plane) : nbC M K ((X ∪ Y).image (cellIx M)) = nbC M K (X.image (cellIx M)) ∪ nbC M K (Y.image (cellIx M)) := by
  ext q; simp only [mem_nbC hM, Finset.mem_union]
  exact ⟨fun ⟨x, h, h'⟩ => h.imp (fun h => ⟨x, h, h'⟩) fun h => ⟨x, h, h'⟩, fun h => h.elim (fun ⟨x, a, b⟩ => ⟨x, Or.inl a, b⟩) fun ⟨x, a, b⟩ => ⟨x, Or.inr a, b⟩⟩

omit hM in
/-- The blocks are connected. -/
lemma block_pconn (q : Site) : PConn ((Finset.Icc (q.1 - K, q.2 - K) (q.1 + K, q.2 + K) : Finset Site) : Set Site) := by
  have h := (box_pconn (2 * K + 1)).tr (q.1 - K - 1, q.2 - K - 1)
  have e : tr (q.1 - K - 1, q.2 - K - 1) (box (2 * K + 1)) = Finset.Icc (q.1 - K, q.2 - K) (q.1 + K, q.2 + K) := by
    ext x
    rw [mem_tr, mem_box, Finset.mem_Icc, Prod.le_def, Prod.le_def, Prod.fst_sub, Prod.snd_sub]
    push_cast
    constructor
    · rintro ⟨⟨a, b⟩, c, d⟩; exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩
    · rintro ⟨⟨a, b⟩, c, d⟩; exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩
  rwa [e] at h

/-- The block of a particle is contained in its island. -/
lemma block_sub {X : Finset Plane} {x : Plane} (hx : x ∈ X) {Λ : Finset Site} (hΛ : Λ ∈ IX M K X) {q : Site} (hq : q ∈ Λ)
    (hqx : |q.1 - (sqIx x).1| ≤ K ∧ |q.2 - (sqIx x).2| ≤ K) :
    ∀ q' : Site, |q'.1 - (sqIx x).1| ≤ K ∧ |q'.2 - (sqIx x).2| ≤ K → q' ∈ Λ := fun q' hq' => by
  have hm : ∀ p : Site, p ∈ Finset.Icc ((sqIx x).1 - (K : ℤ), (sqIx x).2 - (K : ℤ)) ((sqIx x).1 + (K : ℤ), (sqIx x).2 + (K : ℤ)) ↔
      |p.1 - (sqIx x).1| ≤ K ∧ |p.2 - (sqIx x).2| ≤ K := fun p => by
    rw [Finset.mem_Icc, Prod.le_def, Prod.le_def, abs_le, abs_le]
    constructor
    · rintro ⟨⟨a, b⟩, c, d⟩; exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩
    · rintro ⟨⟨a, b⟩, c, d⟩; exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩
  refine conn_in (isl_spec _).far (block_pconn (K := K) (sqIx x)) (fun p hp => ?_) hΛ ((hm q).mpr hqx) hq ((hm q').mpr hq')
  exact (isl_spec _).cov p ((mem_nbC hM).mpr ⟨x, hx, (hm p).mp hp⟩)

lemma sq_mem_nbC {X : Finset Plane} {x : Plane} (hx : x ∈ X) : sqIx x ∈ nbC M K (X.image (cellIx M)) :=
  (mem_nbC hM).mpr ⟨x, hx, by simp, by simp⟩

lemma exists_island {X : Finset Plane} {x : Plane} (hx : x ∈ X) : ∃ Λ ∈ IX M K X, sqIx x ∈ Λ := (isl_spec _).cov _ (sq_mem_nbC hM hx)

lemma IX_union {X Y : Finset Plane} (h : ∀ Λ ∈ IX M K X, ∀ Λ' ∈ IX M K Y, Far Λ Λ') : IX M K (X ∪ Y) = IX M K X ∪ IX M K Y := by
  unfold IX isC; rw [nbC_union hM]; exact isl_union h

/-- The particles in some of the islands. -/
lemma IX_part {X : Finset Plane} {L : Finset (Finset Site)} (hL : L ⊆ IX M K X) : IX M K (res (L.biUnion id) X) = L := by
  have h : nbC M K ((res (L.biUnion id) X).image (cellIx M)) = (nbC M K (X.image (cellIx M))).filter fun q => q ∈ L.biUnion id := by
    ext q
    rw [mem_nbC hM, Finset.mem_filter, mem_nbC hM]
    constructor
    · rintro ⟨x, hx, hq⟩
      obtain ⟨hxX, hxL⟩ := mem_res.mp hx
      obtain ⟨Λ, hΛ, hxΛ⟩ := Finset.mem_biUnion.mp hxL
      exact ⟨⟨x, hxX, hq⟩, Finset.mem_biUnion.mpr ⟨Λ, hΛ, block_sub hM hxX (hL hΛ) hxΛ (by simp) q hq⟩⟩
    · rintro ⟨⟨x, hxX, hq⟩, hqL⟩
      obtain ⟨Λ, hΛ, hqΛ⟩ := Finset.mem_biUnion.mp hqL
      exact ⟨x, mem_res.mpr ⟨hxX, Finset.mem_biUnion.mpr ⟨Λ, hΛ, block_sub hM hxX (hL hΛ) hqΛ hq _ (by simp)⟩⟩, hq⟩
  unfold IX isC
  rw [h]
  exact isl_part hL

lemma IX_empty : IX M K ∅ = ∅ := by unfold IX isC nbC; simp [isl_empty]

/-- Particles in different islands have distance at least `1`. -/
lemma one_le_dist_isl (hK : 1 ≤ K) {X Y : Finset Plane} (h : ∀ Λ ∈ IX M K X, ∀ Λ' ∈ IX M K Y, Disjoint Λ Λ') {x y : Plane} (hx : x ∈ X) (hy : y ∈ Y) :
    1 ≤ ‖x - y‖ := by
  obtain ⟨Λ, hΛ, hxΛ⟩ := exists_island (K := K) hM hx
  obtain ⟨Λ', hΛ', hyΛ⟩ := exists_island (K := K) hM hy
  have h1 := block_sub hM hx hΛ hxΛ (by simp)
  have hK' : (1 : ℤ) ≤ K := by exact_mod_cast hK
  have h2 : ¬ (|(sqIx y).1 - (sqIx x).1| ≤ 1 ∧ |(sqIx y).2 - (sqIx x).2| ≤ 1) := fun ⟨a, b⟩ =>
    Finset.disjoint_left.mp (h Λ hΛ Λ' hΛ') (h1 (sqIx y) ⟨a.trans hK', b.trans hK'⟩) hyΛ
  have key : ∀ s t : ℝ, ¬ |⌊t⌋ - ⌊s⌋| ≤ 1 → 1 ≤ |s - t| := fun s t hst => by
    by_contra hlt
    push Not at hlt
    rw [abs_lt] at hlt
    refine hst ?_
    have a1 := Int.floor_le s; have a2 := Int.lt_floor_add_one s
    have b1 := Int.floor_le t; have b2 := Int.lt_floor_add_one t
    have c1 : (⌊t⌋ : ℝ) < ⌊s⌋ + 2 := by linarith
    have c2 : (⌊s⌋ : ℝ) < ⌊t⌋ + 2 := by linarith
    have d1 : ⌊t⌋ < ⌊s⌋ + 2 := by exact_mod_cast c1
    have d2 : ⌊s⌋ < ⌊t⌋ + 2 := by exact_mod_cast c2
    rw [abs_le]; constructor <;> omega
  rw [not_and_or] at h2
  rcases h2 with h2 | h2
  · exact (key (x 0) (y 0) h2).trans (PiLp.norm_apply_le (x - y) 0)
  · exact (key (x 1) (y 1) h2).trans (PiLp.norm_apply_le (x - y) 1)

end

lemma far_of_intr {W W' A B : Finset Site} (h : Disjoint W W') (hA : A ⊆ intr W) (hB : B ⊆ intr W') : Far A B := by
  refine ⟨Finset.disjoint_left.mpr fun x hx hx' => Finset.disjoint_left.mp h (intr_subset _ (hA hx)) (intr_subset _ (hB hx')), fun x hx y hy hxy => ?_⟩
  exact Finset.disjoint_left.mp h ((mem_intr.mp (hA hx)).2 y hxy) (intr_subset _ (hB hy))

end LJ.Low