import LJLocal.VolElim
import LJLocal.VolInt
import LJLocal.HexExact

/-!
# The volume lemma: setting, sectors and their number

`VolSetup` collects what Lemma 9.2 uses: labels with offsets in a group `Γ` of periods and frozen
points `F`, the bounds (V1), (V2), and a partition of the plane into cells.  The free, frozen and
periodic ensembles are instances.
-/

open MeasureTheory Set
open scoped Real ENNReal

namespace LJ.Local

open LJ

variable {N : ℕ}

/-- The position of a label in the configuration `x`. -/
noncomputable def pos (x : Fin N → Plane) (q : Lb N) : Plane := q.1.elim 0 x + q.2

lemma pos_bs (x : Fin N → Plane) (i : Fin N) : pos x (bs i) = x i := by simp [pos, bs]

lemma pos_some (x : Fin N → Plane) (j : Fin N) (v : Plane) : pos x (some j, v) = x j + v := rfl

lemma pos_none (x : Fin N → Plane) (v : Plane) : pos x (none, v) = v := by simp [pos]

lemma pos_rel (x : Fin N → Plane) (r q : Lb N) : pos x (rel r q) = pos x q - r.2 := by
  unfold pos rel; rw [add_sub_assoc]

/-- The labels of all points: movable particles with offsets in `Γ`, and frozen points in `F`. -/
def Lab (Γ : AddSubgroup Plane) (F : Set Plane) : Set (Lb N) :=
  {q | (∃ j, q.1 = some j ∧ q.2 ∈ Γ) ∨ (q.1 = none ∧ q.2 ∈ F)}

lemma bs_mem_Lab (Γ : AddSubgroup Plane) (F : Set Plane) (i : Fin N) : bs i ∈ Lab Γ F :=
  Or.inl ⟨i, rfl, Γ.zero_mem⟩

/-- The configuration as a family over all labels. -/
noncomputable def pts (Γ : AddSubgroup Plane) (F : Set Plane) (x : Fin N → Plane) :
    ↥(Lab Γ F : Set (Lb N)) → Plane := fun q => pos x q.1

/-- `κ₁ = 4.70`. -/
noncomputable def kap1 : ℝ := 47 / 10

/-- `K₁ = 4.01e7`. -/
noncomputable def K1c : ℝ := 401e5

/-- The label of a particle, as an element of `Lab`. -/
def bL (Γ : AddSubgroup Plane) (F : Set Plane) (i : Fin N) : (Lab Γ F : Set (Lb N)) :=
  ⟨bs i, bs_mem_Lab Γ F i⟩

open Classical in
/-- Setting of the volume lemma, at spacing `a`. -/
structure VolSetup (N : ℕ) where
  /-- periods -/
  Γ : AddSubgroup Plane
  /-- frozen points -/
  F : Set Plane
  shiftF : ∀ v ∈ F, ∀ γ ∈ Γ, v - γ ∈ F
  /-- the region of the movable particles -/
  Λ : Set Plane
  /-- the excess -/
  δ : (Fin N → Plane) → ℝ
  δ_meas : Measurable δ
  /-- configurations in general position -/
  ok : (Fin N → Plane) → Prop
  ok_ae : volume {x | ¬ ok x} = 0
  /-- (V1) -/
  v1 : ∀ x, ok x → (∀ i, x i ∈ Λ) → ∀ L : OL N,
    Vd (fun p q => q ∈ Lab Γ F ∧ |sq (x p) (pos x q) - 1| ≤ 1 / 50) (fun _ _ => True) L →
      kap1 * (L.map fun e => (e.2.map fun q => (sq (x e.1) (pos x q) - 1) ^ 2).sum).sum ≤ δ x
  /-- (V2) -/
  v2 : ∀ x, ok x → (∀ i, x i ∈ Λ) →
    ((Finset.univ.filter fun i => ¬ Hexagonal (1 / 50) (pts Γ F x) (bL Γ F i)).card : ℝ) ≤
      K1c * δ x
  /-- `1` if a component without exit is possible (periodic case), `0` otherwise -/
  ex : ℕ
  ex_le : ex ≤ 1
  exits : ∀ x, ok x → (∀ i, x i ∈ Λ) → ∀ (H : Finset (Fin N))
    (ν : Fin N → Fin 6 → (Lab Γ F : Set (Lb N))),
    (∀ i ∈ H, HexAt (1 / 50) (pts Γ F x) (bL Γ F i) (ν i)) → ∀ S ⊆ H, S.Nonempty →
      (∃ i ∈ S, ∃ k, (ν i k).1.1 = none ∧ (ν i (k + 1)).1.1 = none) ∨
      (∃ i ∈ S, ∃ k j, (ν i k).1.1 = some j ∧ j ∉ S) ∨ (S = Finset.univ ∧ 1 ≤ ex)
  /-- the cells meeting `Λ` -/
  M : Finset (ℤ × ℤ)
  cell : Plane → ℤ × ℤ
  cell_mem : ∀ z ∈ Λ, cell z ∈ M
  cell_meas : ∀ k, MeasurableSet {z | cell z = k}
  cell_vol : ∀ k, volume {z | cell z = k} ≤ ENNReal.ofReal (aLJ ^ 2 / 4)
  cell_small : ∀ z z', cell z = cell z' → ‖z - z'‖ ^ 2 < 49 / 50 * aLJ ^ 2
  σ : Plane → ℤ × ℤ
  cell_shift : ∀ γ ∈ Γ, ∀ z, cell (z + γ) = cell z + σ γ
  cell_near : ∀ z z', ‖z - z'‖ ^ 2 ≤ 51 / 50 * aLJ ^ 2 →
    cell z - cell z' ∈ Finset.Icc (-3 : ℤ) 3 ×ˢ Finset.Icc (-3 : ℤ) 3
  /-- number of frozen points close to a cell -/
  nF : ℕ
  frozen_near : ∀ k ∈ M, ∃ T : Finset Plane, T.card ≤ nF ∧ ∀ z ∈ Λ, cell z = k → ∀ v ∈ F,
    ‖v - z‖ ^ 2 ≤ 51 / 50 * aLJ ^ 2 → v ∈ T

/-! ### Geometry of hexagonal particles in terms of labels -/

section Hex

variable {Γ : AddSubgroup Plane} {F : Set Plane} {x : Fin N → Plane} {i : Fin N}
  {ν : Fin 6 → (Lab Γ F : Set (Lb N))}

lemma sq_sub_one (u v : Plane) (h : |‖u - v‖ ^ 2 - aLJ ^ 2| ≤ 1 / 50 * aLJ ^ 2) :
    |sq u v - 1| ≤ 1 / 50 := by
  have ha : 0 < aLJ ^ 2 := pow_pos aLJ_pos 2
  have e : sq u v - 1 = (‖u - v‖ ^ 2 - aLJ ^ 2) / aLJ ^ 2 := by
    unfold sq; rw [sub_div, div_self ha.ne']
  rw [e, abs_div, abs_of_pos ha, div_le_iff₀ ha]; exact h

lemma pts_bL : pts Γ F x (bL Γ F i) = x i := pos_bs x i

/-- Two different labels, one of them of a hexagonal particle seen with a period, are far apart. -/
lemma hex_sep (h : HexAt (1 / 50) (pts Γ F x) (bL Γ F i) ν) {j : Fin N} {γ γ' : Plane}
    (hγ : γ ∈ Γ) (hγ' : γ' ∈ Γ) (hne : (i, γ) ≠ (j, γ')) :
    49 / 50 * aLJ ^ 2 ≤ ‖(x j - γ') - (x i - γ)‖ ^ 2 := by
  have hm : ((some j, γ - γ') : Lb N) ∈ Lab Γ F := Or.inl ⟨j, rfl, Γ.sub_mem hγ hγ'⟩
  have h1 := h.le_dist le_rfl (j := ⟨_, hm⟩) (by
    intro e
    have e1 := congrArg (fun q : (Lab Γ F : Set (Lb N)) => q.1) e
    have e2 : (some j : Option (Fin N)) = some i := congrArg Prod.fst e1
    have e3 : γ - γ' = 0 := congrArg Prod.snd e1
    exact hne (Prod.ext (Option.some_injective _ e2).symm (sub_eq_zero.mp e3)))
  rw [pts_bL] at h1
  have e : pts Γ F x ⟨_, hm⟩ - x i = (x j - γ') - (x i - γ) := by
    change x j + (γ - γ') - x i = _; abel
  rwa [e] at h1

end Hex

/-! ### Candidates for the neighbours -/

namespace VolSetup

variable (s : VolSetup N)

/-- The labels of the setting. -/
abbrev La : Type := (Lab s.Γ s.F : Set (Lb N))

lemma sig_neg {γ : Plane} (hγ : γ ∈ s.Γ) : s.σ (-γ) = -s.σ γ := by
  have h1 := s.cell_shift γ hγ 0
  have h2 := s.cell_shift (-γ) (s.Γ.neg_mem hγ) (0 + γ)
  rw [add_neg_cancel_right, h1] at h2
  have h3 : s.cell 0 + (s.σ γ + s.σ (-γ)) = s.cell 0 + 0 := by rw [← add_assoc, ← h2, add_zero]
  exact (neg_eq_of_add_eq_zero_right (add_left_cancel h3)).symm

/-- The movable labels whose cell is in the `7 × 7` block around the cell of `i`. -/
def mob (c : Fin N → ℤ × ℤ) (i : Fin N) : Set s.La :=
  {q | ∃ j, q.1.1 = some j ∧
    c j + s.σ q.1.2 - c i ∈ Finset.Icc (-3 : ℤ) 3 ×ˢ Finset.Icc (-3 : ℤ) 3}

open Classical in
/-- The frozen labels close to the cell `k`. -/
noncomputable def frz (k : ℤ × ℤ) : Finset Plane :=
  if h : k ∈ s.M then (s.frozen_near k h).choose else ∅

lemma frz_card (k : ℤ × ℤ) : (s.frz k).card ≤ s.nF := by
  unfold frz
  split
  · rename_i h; exact (s.frozen_near k h).choose_spec.1
  · simp

lemma mem_frz {z : Plane} (hz : z ∈ s.Λ) {v : Plane} (hv : v ∈ s.F)
    (h : ‖v - z‖ ^ 2 ≤ 51 / 50 * aLJ ^ 2) : v ∈ s.frz (s.cell z) := by
  have hk := s.cell_mem z hz
  unfold frz
  rw [dif_pos hk]
  exact (s.frozen_near _ hk).choose_spec.2 z hz rfl v hv h

/-- The frozen labels that may be neighbours of a particle in the cell `k`. -/
def frl (k : ℤ × ℤ) : Set s.La := {q | q.1.1 = none ∧ q.1.2 ∈ s.frz k}

/-- The particle and the relative cell of a movable label. -/
def key (c : Fin N → ℤ × ℤ) (i : Fin N) (q : s.La) : Option (Fin N) × (ℤ × ℤ) :=
  (q.1.1, (q.1.1.elim 0 c) + s.σ q.1.2 - c i)

/-- A particle configuration with the cells `c` in which the particles of `H` are hexagonal. -/
def Real1 (c : Fin N → ℤ × ℤ) (H : Finset (Fin N)) (x : Fin N → Plane) : Prop :=
  (∀ i, x i ∈ s.Λ) ∧ (∀ i, s.cell (x i) = c i) ∧
    ∀ i ∈ H, Hexagonal (1 / 50) (pts s.Γ s.F x) (bL s.Γ s.F i)

lemma key_inj {c : Fin N → ℤ × ℤ} {H : Finset (Fin N)} {x : Fin N → Plane} (hx : s.Real1 c H x)
    {i i' : Fin N} (hi : i ∈ H) {q q' : s.La} (hq : q ∈ s.mob c i) (hq' : q' ∈ s.mob c i')
    (h : s.key c i q = s.key c i' q') : i = i' ∧ q = q' := by
  obtain ⟨hxΛ, hc, hH⟩ := hx
  obtain ⟨j, hj, _⟩ := hq
  obtain ⟨j', hj', _⟩ := hq'
  have mem : ∀ {q : s.La} {j : Fin N}, q.1.1 = some j → q.1.2 ∈ s.Γ := by
    intro q j hj
    rcases q.2 with ⟨_, _, h⟩ | ⟨h, _⟩
    · exact h
    · rw [hj] at h; exact absurd h (by simp)
  have hγ := mem hj
  have hγ' := mem hj'
  have h1 : q.1.1 = q'.1.1 := (Prod.mk.inj h).1
  have h2 := congrArg Prod.snd h
  simp only [key] at h2
  rw [h1] at h2
  have h3 : c i + s.σ (-q.1.2) = c i' + s.σ (-q'.1.2) := by
    rw [s.sig_neg hγ, s.sig_neg hγ']
    have h4 : s.σ q.1.2 - c i = s.σ q'.1.2 - c i' := by
      rw [add_sub_assoc, add_sub_assoc] at h2; exact add_left_cancel h2
    have h5 := congrArg Neg.neg h4
    rw [neg_sub, neg_sub] at h5
    simpa [sub_eq_add_neg] using h5
  rw [← hc i, ← hc i', ← s.cell_shift _ (s.Γ.neg_mem hγ), ← s.cell_shift _ (s.Γ.neg_mem hγ')] at h3
  have h6 := s.cell_small _ _ h3
  by_contra hne
  obtain ⟨ν, hν⟩ := hH i hi
  have h7 := hex_sep hν hγ hγ' (j := i') (fun e => hne ⟨(Prod.mk.inj e).1,
    Subtype.ext (Prod.ext h1 (Prod.mk.inj e).2)⟩)
  rw [← sub_eq_add_neg, ← sub_eq_add_neg, norm_sub_rev] at h6
  linarith

lemma block_card : (Finset.Icc (-3 : ℤ) 3 ×ˢ Finset.Icc (-3 : ℤ) 3).card = 49 := by
  rw [Finset.card_product, Int.card_Icc]; norm_num

lemma key_mem {c : Fin N → ℤ × ℤ} {i : Fin N} {q : s.La} (hq : q ∈ s.mob c i) :
    s.key c i q ∈ (Finset.univ.image (some : Fin N → Option (Fin N))) ×ˢ
      (Finset.Icc (-3 : ℤ) 3 ×ˢ Finset.Icc (-3 : ℤ) 3) := by
  obtain ⟨j, hj, h⟩ := hq
  refine Finset.mem_product.mpr ⟨Finset.mem_image.mpr ⟨j, Finset.mem_univ _, hj.symm⟩, ?_⟩
  unfold key
  rw [hj]; exact h

lemma mob_finite {c : Fin N → ℤ × ℤ} {H : Finset (Fin N)} {x : Fin N → Plane}
    (hx : s.Real1 c H x) {i : Fin N} (hi : i ∈ H) : (s.mob c i).Finite :=
  Set.Finite.of_injOn (f := s.key c i) (t := ↑((Finset.univ.image
    (some : Fin N → Option (Fin N))) ×ˢ (Finset.Icc (-3 : ℤ) 3 ×ˢ Finset.Icc (-3 : ℤ) 3)))
    (fun _ hq => s.key_mem hq) (fun _ hq _ hq' h => (s.key_inj hx hi hq hq' h).2)
    (Finset.finite_toSet _)

lemma frl_inj (k : ℤ × ℤ) : InjOn (fun q : s.La => q.1.2) (s.frl k) := fun q hq q' hq' h =>
  Subtype.ext (Prod.ext (hq.1.trans hq'.1.symm) h)

lemma frl_finite (k : ℤ × ℤ) : (s.frl k).Finite :=
  Set.Finite.of_injOn (f := fun q : s.La => q.1.2) (t := ↑(s.frz k)) (fun _ hq => hq.2)
    (s.frl_inj k) (Finset.finite_toSet _)

open Classical in
/-- Candidates for the neighbours of a hexagonal particle. -/
noncomputable def cands (c : Fin N → ℤ × ℤ) (i : Fin N) : Finset s.La :=
  (if h : (s.mob c i).Finite then h.toFinset else ∅) ∪ (s.frl_finite (c i)).toFinset

/-- Each particle is counted at most `49` times, and there are at most `n_F` frozen candidates. -/
lemma sum_cands_le {c : Fin N → ℤ × ℤ} {H : Finset (Fin N)} {x : Fin N → Plane}
    (hx : s.Real1 c H x) : ∑ i ∈ H, (s.cands c i).card ≤ (49 + s.nF) * N := by
  classical
  set m : Fin N → Finset s.La := fun i =>
    if h : (s.mob c i).Finite then h.toFinset else ∅ with hm
  have hmem : ∀ i, ∀ q ∈ m i, q ∈ s.mob c i := by
    intro i q hq
    simp only [hm] at hq
    split at hq
    · rename_i h; exact h.mem_toFinset.mp hq
    · exact absurd hq (Finset.notMem_empty _)
  have h1 : ∑ i ∈ H, (m i).card ≤ 49 * N := by
    rw [← Finset.card_sigma]
    refine (Finset.card_le_card_of_injOn (fun p => s.key c p.1 p.2) (t := (Finset.univ.image
      (some : Fin N → Option (Fin N))) ×ˢ (Finset.Icc (-3 : ℤ) 3 ×ˢ Finset.Icc (-3 : ℤ) 3))
      (fun p hp => ?_) (fun p hp p' hp' h => ?_)).trans ?_
    · exact s.key_mem (hmem _ _ (Finset.mem_sigma.mp hp).2)
    · obtain ⟨p1, p2⟩ := Finset.mem_sigma.mp hp
      obtain ⟨p1', p2'⟩ := Finset.mem_sigma.mp hp'
      obtain ⟨e1, e2⟩ := s.key_inj hx p1 (hmem _ _ p2) (hmem _ _ p2') h
      obtain ⟨a, b⟩ := p
      obtain ⟨a', b'⟩ := p'
      subst e1; subst e2; rfl
    · rw [Finset.card_product, block_card, mul_comm]
      refine Nat.mul_le_mul_left _ (Finset.card_image_le.trans ?_)
      rw [Finset.card_univ, Fintype.card_fin]
  have h2 : ∀ k, ((s.frl_finite k).toFinset).card ≤ s.nF := by
    intro k
    refine (Finset.card_le_card_of_injOn (fun q : s.La => q.1.2) (t := s.frz k) (fun q hq => ?_)
      (fun q hq q' hq' h => ?_)).trans (s.frz_card k)
    · exact ((s.frl_finite k).mem_toFinset.mp hq).2
    · exact s.frl_inj k ((s.frl_finite k).mem_toFinset.mp hq)
        ((s.frl_finite k).mem_toFinset.mp hq') h
  have h3 : ∑ i ∈ H, (s.cands c i).card ≤ ∑ i ∈ H, ((m i).card + s.nF) :=
    Finset.sum_le_sum fun i _ => (Finset.card_union_le _ _).trans (Nat.add_le_add_left (h2 _) _)
  refine h3.trans ?_
  rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, add_mul]
  refine Nat.add_le_add h1 ?_
  rw [mul_comm]
  exact Nat.mul_le_mul_left _ ((Finset.card_le_univ H).trans (by rw [Fintype.card_fin]))

lemma mem_cands {c : Fin N → ℤ × ℤ} {H : Finset (Fin N)} {x : Fin N → Plane}
    (hx : s.Real1 c H x) {i : Fin N} (hi : i ∈ H) {ν : Fin 6 → s.La}
    (hν : HexAt (1 / 50) (pts s.Γ s.F x) (bL s.Γ s.F i) ν) (k : Fin 6) : ν k ∈ s.cands c i := by
  classical
  have ha : 0 < aLJ ^ 2 := pow_pos aLJ_pos 2
  have h1 : ‖pos x (ν k).1 - x i‖ ^ 2 ≤ 51 / 50 * aLJ ^ 2 := by
    have := (abs_le.mp (hν.len k)).2
    rw [pts_bL] at this
    change ‖pos x (ν k).1 - x i‖ ^ 2 - aLJ ^ 2 ≤ _ at this
    linarith
  obtain ⟨hxΛ, hc, hH⟩ := hx
  unfold cands
  rw [Finset.mem_union]
  rcases (ν k).2 with ⟨j, hj, hγ⟩ | ⟨hn, hv⟩
  · left
    rw [dif_pos (s.mob_finite ⟨hxΛ, hc, hH⟩ hi), Set.Finite.mem_toFinset]
    refine ⟨j, hj, ?_⟩
    have e : pos x (ν k).1 = x j + (ν k).1.2 := by unfold pos; rw [hj]; rfl
    have h2 := s.cell_near _ _ h1
    rwa [e, s.cell_shift _ hγ, hc, hc] at h2
  · right
    rw [Set.Finite.mem_toFinset]
    refine ⟨hn, ?_⟩
    have e : pos x (ν k).1 = (ν k).1.2 := by unfold pos; rw [hn]; simp
    rw [e] at h1
    have := s.mem_frz (hxΛ i) hv h1
    rwa [hc] at this

end VolSetup

/-! ### The number of choices -/

/-- `∏ mᵢ ≤ ν^N` if `∑ mᵢ ≤ ν N`, for at most `N` factors and `ν ≥ e`. -/
lemma prod_le_pow {ι : Type*} (H : Finset ι) (m : ι → ℕ) {ν : ℝ} (hν : 3 ≤ ν) {N : ℕ}
    (hH : H.card ≤ N) (hs : (∑ i ∈ H, (m i : ℝ)) ≤ ν * N) : ∏ i ∈ H, (m i : ℝ) ≤ ν ^ N := by
  have hν0 : 0 < ν := by linarith
  have h1 : ∀ i ∈ H, (m i : ℝ) ≤ ν * Real.exp ((m i : ℝ) / ν - 1) := by
    intro i _
    have := Real.add_one_le_exp ((m i : ℝ) / ν - 1)
    rw [sub_add_cancel, div_le_iff₀ hν0] at this
    linarith
  refine (Finset.prod_le_prod₀ (fun _ _ => Nat.cast_nonneg _) h1).trans ?_
  rw [Finset.prod_mul_distrib, Finset.prod_const, ← Real.exp_sum, Finset.sum_sub_distrib,
    ← Finset.sum_div, Finset.sum_const, nsmul_eq_mul, mul_one]
  have h2 : (∑ i ∈ H, (m i : ℝ)) / ν - H.card ≤ ((N - H.card : ℕ) : ℝ) := by
    rw [Nat.cast_sub hH]
    have : (∑ i ∈ H, (m i : ℝ)) / ν ≤ N := by rw [div_le_iff₀ hν0]; linarith
    linarith
  have h3 : Real.exp ((N - H.card : ℕ) : ℝ) ≤ ν ^ (N - H.card) := by
    have h4 : Real.exp ((N - H.card : ℕ) : ℝ) = Real.exp 1 ^ (N - H.card) := by
      rw [← Real.exp_nat_mul, mul_one]
    rw [h4]
    exact pow_le_pow_left₀ (Real.exp_pos _).le (by linarith [Real.exp_one_lt_d9]) _
  calc ν ^ H.card * Real.exp ((∑ i ∈ H, (m i : ℝ)) / ν - H.card)
      ≤ ν ^ H.card * ν ^ (N - H.card) :=
        mul_le_mul_of_nonneg_left ((Real.exp_le_exp.mpr h2).trans h3) (by positivity)
    _ = ν ^ N := by rw [← pow_add, Nat.add_sub_cancel' hH]

end LJ.Local
