import LJLocal.Conf
import LJLocal.Const
import LJLocal.HexExact

/-!
# The field at a point which is not hexagonal

The argument is made once, for all three types of configurations of Section 2.3.  What it needs
from the energy is collected in `ExcessSys`: summability of the field, the identity (excess
identity) and the large sieve.
-/

open Filter Topology
open scoped Real ENNReal

namespace LJ.Local

open LJ

/-- `w = V - h`. -/
noncomputable def wf (D : AuxData) (z : Plane) : ℝ := V ‖z‖ - hf D z

lemma wf_nonneg (D : AuxData) {z : Plane} (hz : z ≠ 0) : 0 ≤ wf D z := sub_nonneg.mpr (hf_le D hz)

lemma wf_eq (D : AuxData) (z : Plane) :
    wf D z = W (‖z‖ ^ 2 / aLJ ^ 2) - D.main.f (‖z‖ ^ 2 / aLJ ^ 2) := by
  have ha := aLJ_pos.ne'
  rw [wf, hf, V_eq_W (r := ‖z‖) (s := ‖z‖ ^ 2 / aLJ ^ 2) (by field_simp)]

section

variable {G κ : Type} [Group G] [MulAction G κ]

open Classical in
/-- `φ(i) = ∑_{k ≠ i} w(y i - y k)`. -/
noncomputable def phiE (D : AuxData) (C : Conf G κ) (i : κ) : ℝ≥0∞ :=
  ∑' k, if k = i then 0 else ENNReal.ofReal (wf D (C.y i - C.y k))

/-- `G(i) = ∑_k h(y i - y k)`. -/
noncomputable def GE (D : AuxData) (C : Conf G κ) (i : κ) : ℝ := ∑' k, hf D (C.y i - C.y k)

/-- The analytic input: the excess identity and the large sieve, for excess `δ`. -/
structure ExcessSys (D : AuxData) (C : Conf G κ) (δ : ℝ) where
  Psi : ℝ
  Psi_nonneg : 0 ≤ Psi
  excess_nonneg : 0 ≤ δ
  summ : ∀ i, Summable fun k => hf D (C.y i - C.y k)
  ident : ∑' i : C.rep, phiE D C i.1 + ENNReal.ofReal Psi ≤ ENNReal.ofReal (2 * δ)
  sieve : ∀ (S : Finset C.rep) (Λ : ℝ), 0 ≤ Λ →
    (∀ i ∈ S, ∀ T : Finset κ, (∀ k ∈ T, ∃ g : G, ∃ j ∈ S, k = g • j.1) →
      ∑ k ∈ T, |hf D (C.y i.1 - C.y k)| ≤ Λ) →
    ∑ i ∈ S, GE D C i.1 ^ 2 ≤ Λ * Psi

lemma phiE_smul (D : AuxData) (C : Conf G κ) (g : G) (i : κ) :
    phiE D C (g • i) = phiE D C i := by
  classical
  unfold phiE
  rw [← (MulAction.toPerm g).tsum_eq]
  refine tsum_congr fun k => ?_
  simp only [MulAction.toPerm_apply, C.sub_smul, smul_left_cancel_iff]

lemma GE_smul (D : AuxData) (C : Conf G κ) (g : G) (i : κ) : GE D C (g • i) = GE D C i := by
  unfold GE
  rw [← (MulAction.toPerm g).tsum_eq]
  exact tsum_congr fun k => by rw [MulAction.toPerm_apply, C.sub_smul]

lemma term_le_phiE (D : AuxData) (C : Conf G κ) {i k : κ} (h : k ≠ i) :
    ENNReal.ofReal (wf D (C.y i - C.y k)) ≤ phiE D C i := by
  classical
  refine le_trans (le_of_eq ?_) (ENNReal.le_tsum k)
  rw [if_neg h]

/-- `A_η`. -/
def Aset (D : AuxData) (C : Conf G κ) (η : ℝ) : Set κ := {i | ENNReal.ofReal η ≤ phiE D C i}

lemma mem_Aset_smul (D : AuxData) (C : Conf G κ) (η : ℝ) (g : G) (i : κ) :
    g • i ∈ Aset D C η ↔ i ∈ Aset D C η := by
  unfold Aset; rw [Set.mem_setOf_eq, Set.mem_setOf_eq, phiE_smul]

lemma wf_lt {D : AuxData} {C : Conf G κ} {η : ℝ} (hη : 0 < η) {i k : κ} (hi : i ∉ Aset D C η)
    (h : k ≠ i) : wf D (C.y i - C.y k) < η :=
  (ENNReal.ofReal_lt_ofReal_iff hη).mp (lt_of_le_of_lt (term_le_phiE D C h) (not_le.mp hi))

lemma mem_Aset_of_wf {D : AuxData} {C : Conf G κ} {η : ℝ} {i k : κ} (h : k ≠ i)
    (hw : η ≤ wf D (C.y i - C.y k)) : i ∈ Aset D C η :=
  (ENNReal.ofReal_le_ofReal hw).trans (term_le_phiE D C h)

lemma Conf.sub_ne (C : Conf G κ) {i k : κ} (h : k ≠ i) : C.y i - C.y k ≠ 0 :=
  sub_ne_zero.mpr fun e => h (C.inj e).symm

/-! ### Invariance of the geometric notions -/

lemma HexAt.smul {C : Conf G κ} {τ : ℝ} {i : κ} {ν : Fin 6 → κ} (h : HexAt τ C.y i ν) (g : G) :
    HexAt τ C.y (g • i) fun k => g • ν k where
  ne k e := h.ne k (MulAction.injective g e)
  cover j hj hd := by
    obtain ⟨k, hk⟩ := h.cover (g⁻¹ • j) (fun e => hj (by rw [← e, smul_inv_smul])) (by
      rw [← C.sub_smul g, smul_inv_smul]; exact hd)
    exact ⟨k, by rw [hk, smul_inv_smul]⟩
  len k := by rw [C.sub_smul]; exact h.len k
  side k := by rw [C.sub_smul]; exact h.side k
  ccw k := by rw [C.sub_smul, C.sub_smul]; exact h.ccw k

lemma hexagonal_smul (C : Conf G κ) (τ : ℝ) (g : G) (i : κ) :
    Hexagonal τ C.y (g • i) ↔ Hexagonal τ C.y i := by
  constructor
  · rintro ⟨ν, h⟩
    have := h.smul g⁻¹
    rw [inv_smul_smul] at this
    exact ⟨_, this⟩
  · rintro ⟨ν, h⟩; exact ⟨_, h.smul g⟩

lemma good_smul_aux {C : Conf G κ} {R ε : ℝ} {i : κ} (h : Good R ε C.y i) (g : G) :
    Good R ε C.y (g • i) := by
  obtain ⟨Q, f, h1, h2⟩ := h
  refine ⟨Q, fun p => g • f p, fun p hp => ?_, fun j hj => ?_⟩
  · rw [C.sub_smul]; exact h1 p hp
  · obtain ⟨p, hp, e⟩ := h2 (g⁻¹ • j) (by rw [← C.sub_smul g, smul_inv_smul]; exact hj)
    exact ⟨p, hp, (congrArg (g • ·) e).trans (smul_inv_smul g j)⟩

lemma good_smul (C : Conf G κ) (R ε : ℝ) (g : G) (i : κ) :
    Good R ε C.y (g • i) ↔ Good R ε C.y i :=
  ⟨fun h => by simpa using good_smul_aux h g⁻¹, fun h => good_smul_aux h g⟩

end

/-! ### Points outside `A` -/

/-- `η = 3.497e-6`. -/
noncomputable def eta0 : ℝ := 3497 / 1000000000

lemma eta0_pos : 0 < eta0 := by unfold eta0; norm_num

section

variable {G κ : Type} [Group G] [MulAction G κ] {D : LocalData} {C : Conf G κ}

/-- The three ranges of distances from a point outside `A`. -/
lemma shells {i k : κ} (hi : i ∉ Aset D.toAuxData C eta0) (h : k ≠ i) :
    (49 / 50 * aLJ ^ 2 ≤ ‖C.y k - C.y i‖ ^ 2 ∧ ‖C.y k - C.y i‖ ^ 2 ≤ 51 / 50 * aLJ ^ 2) ∨
    (298 / 100 * aLJ ^ 2 ≤ ‖C.y k - C.y i‖ ^ 2 ∧
      ‖C.y k - C.y i‖ ^ 2 ≤ 302 / 100 * aLJ ^ 2) ∨
    63 / 16 * aLJ ^ 2 ≤ ‖C.y k - C.y i‖ ^ 2 := by
  have ha : 0 < aLJ ^ 2 := pow_pos aLJ_pos 2
  have h1 := wf_lt eta0_pos hi h
  rw [wf_eq, norm_sub_rev] at h1
  have hpos : 0 < ‖C.y k - C.y i‖ := norm_pos_iff.mpr (C.sub_ne h.symm)
  set r := ‖C.y k - C.y i‖ ^ 2 with hr
  have hs0 : 0 < r / aLJ ^ 2 := by positivity
  by_contra hcon
  push Not at hcon
  obtain ⟨c1, c2, c3⟩ := hcon
  have h4 : r / aLJ ^ 2 ≤ 4 - 1 / 16 := by rw [div_le_iff₀ ha]; linarith
  refine absurd (D.n1 _ hs0 h4 ?_ ?_) (not_le.mpr h1)
  · by_contra hn
    obtain ⟨a1, a2⟩ := abs_lt.mp (not_le.mp hn)
    rw [lt_sub_iff_add_lt, lt_div_iff₀ ha] at a1
    rw [sub_lt_iff_lt_add, div_lt_iff₀ ha] at a2
    exact absurd (c1 (by linarith)) (not_lt.mpr (by linarith))
  · by_contra hn
    obtain ⟨a1, a2⟩ := abs_lt.mp (not_le.mp hn)
    rw [lt_sub_iff_add_lt, lt_div_iff₀ ha] at a1
    rw [sub_lt_iff_lt_add, div_lt_iff₀ ha] at a2
    exact absurd (c2 (by linarith)) (not_lt.mpr (by linarith))

lemma sep_of_notMem {i k : κ} (hi : i ∉ Aset D.toAuxData C eta0) (h : k ≠ i) :
    d0 ≤ ‖C.y k - C.y i‖ := by
  have ha : 0 < aLJ ^ 2 := pow_pos aLJ_pos 2
  rw [d0_le_iff]
  rcases shells hi h with h | h | h
  · exact h.1
  · linarith [h.1]
  · linarith

lemma sep_finset {T : Finset κ} (hT : ∀ i ∈ T, i ∉ Aset D.toAuxData C eta0) : Sep d0 C.y T :=
  fun _ _ j hj hij => sep_of_notMem (hT j hj) hij

/-- Points outside `A` with no point of `A` within `a√(1+τ₀)`. -/
def Y1 (D : LocalData) (C : Conf G κ) : Set κ :=
  {i | i ∉ Aset D.toAuxData C eta0 ∧
    ∀ k ∈ Aset D.toAuxData C eta0, 51 / 50 * aLJ ^ 2 < ‖C.y k - C.y i‖ ^ 2}

lemma mem_Y1_smul (g : G) (i : κ) : g • i ∈ Y1 D C ↔ i ∈ Y1 D C := by
  unfold Y1
  rw [Set.mem_setOf_eq, Set.mem_setOf_eq, mem_Aset_smul]
  refine and_congr_right fun _ => ⟨fun h k hk => ?_, fun h k hk => ?_⟩
  · have := h (g • k) ((mem_Aset_smul _ _ _ _ _).mpr hk)
    rwa [C.sub_smul] at this
  · have := h (g⁻¹ • k) ((mem_Aset_smul _ _ _ _ _).mpr hk)
    rwa [← C.sub_smul g, smul_inv_smul] at this

/-! ### Six neighbours -/

lemma cross_eq_sin (v w : Plane) : cross v w = ‖v‖ * ‖w‖ * Real.sin (ag w - ag v) := by
  have e : ∀ (r r' s t : ℝ), cross (r • uv s) (r' • uv t) = r * r' * Real.sin (t - s) := by
    intro r r' s t
    unfold cross
    simp only [PiLp.smul_apply, smul_eq_mul, uv_apply0, uv_apply1, Real.sin_sub]
    ring
  conv_lhs => rw [eq_norm_smul_uv v, eq_norm_smul_uv w]
  exact e _ _ _ _

lemma hexagonal_of_six {i : κ} (hi : i ∈ Y1 D C) {T : Finset κ} (hT : T.card = 6)
    (h1 : ∀ k ∈ T, k ≠ i ∧ k ∉ Aset D.toAuxData C eta0 ∧
      ‖C.y k - C.y i‖ ^ 2 ≤ 51 / 50 * aLJ ^ 2) : Hexagonal (1 / 50) C.y i := by
  classical
  have ha := aLJ_pos
  have ha2 : 0 < aLJ ^ 2 := pow_pos ha 2
  have hpi := Real.pi_pos
  have hlow : ∀ k ∈ T, 49 / 50 * aLJ ^ 2 ≤ ‖C.y k - C.y i‖ ^ 2 := by
    intro k hk
    rcases shells hi.1 (h1 k hk).1 with h | h | h
    · exact h.1
    · linarith [h.1]
    · linarith
  have hsep : Sep d0 C.y T := sep_finset fun k hk => (h1 k hk).2.1
  have hne0 : ∀ k ∈ T, C.y k - C.y i ≠ 0 := fun k hk => C.sub_ne (h1 k hk).1.symm
  obtain ⟨ν, hν, hsurj, hang⟩ := exists_sorted T (fun k => C.y k - C.y i) (α := 3 * π / 10)
    (by positivity) (by linarith) hne0 (fun k hk l hl hkl => by
      refine angle_first (hlow k hk) (h1 k hk).2.2 (hlow l hl) (h1 l hl).2.2 ?_
      rw [sub_sub_sub_cancel_right]; exact hsep k hk l hl hkl) (n := 5) hT
  -- consecutive oriented angles are in `[3π/10, π/2]`
  have hcons : ∀ k : Fin 6, ∃ θ : ℝ, 3 * π / 10 ≤ θ ∧ θ ≤ π / 2 ∧
      Real.cos (ag (C.y (ν k) - C.y i) - ag (C.y (ν (k + 1)) - C.y i)) = Real.cos θ ∧
      Real.sin (ag (C.y (ν (k + 1)) - C.y i) - ag (C.y (ν k) - C.y i)) = Real.sin θ := by
    intro k
    by_cases hk : (k : ℕ) < 5
    · have hk1 : ((k + 1 : Fin 6) : ℕ) = k + 1 := by
        rw [Fin.val_add_one_of_lt' (by omega)]
      have hlt : k < k + 1 := by rw [Fin.lt_def, hk1]; omega
      have h2 := hang k (k + 1) hlt
      rw [hk1] at h2
      push_cast at h2
      refine ⟨_, ?_, ?_, ?_, rfl⟩
      · linarith [h2.1]
      · linarith [h2.2]
      · rw [← Real.cos_neg, neg_sub]
    · have hk5 : k = 5 := Fin.ext (by have := k.isLt; change (k : ℕ) = 5; omega)
      subst hk5
      have h2 := hang 0 5 (by decide)
      have e0 : ((0 : Fin (5 + 1)) : ℕ) = 0 := rfl
      have e5 : ((5 : Fin (5 + 1)) : ℕ) = 5 := rfl
      rw [e0, e5] at h2
      push_cast at h2
      have e1 : (5 + 1 : Fin 6) = 0 := rfl
      rw [e1]
      refine ⟨2 * π - (ag (C.y (ν 5) - C.y i) - ag (C.y (ν 0) - C.y i)), ?_, ?_, ?_, ?_⟩
      · linarith [h2.2]
      · linarith [h2.1]
      · rw [Real.cos_two_pi_sub]
      · rw [Real.sin_two_pi_sub, ← Real.sin_neg, neg_sub]
  have hinj : Function.Injective ν := by
    intro k l e
    by_contra hkl
    rcases lt_or_gt_of_ne hkl with h | h
    · have h2 := (hang k l h).1
      rw [e, sub_self] at h2
      have h3 : (k : ℕ) < l := h
      have h4 : ((k : ℕ) : ℝ) + 1 ≤ (l : ℕ) := by exact_mod_cast h3
      nlinarith
    · have h2 := (hang l k h).1
      rw [e, sub_self] at h2
      have h3 : (l : ℕ) < k := h
      have h4 : ((l : ℕ) : ℝ) + 1 ≤ (k : ℕ) := by exact_mod_cast h3
      nlinarith
  refine ⟨ν, fun k => (h1 _ (hν k)).1, fun j hj hd => ?_, fun k => ?_, fun k => ?_, fun k => ?_⟩
  · -- a seventh point is impossible
    have hd2 := pow_le_pow_left₀ (norm_nonneg _) hd 2
    rw [mul_pow] at hd2
    norm_num at hd2
    have hjs : 49 / 50 * aLJ ^ 2 ≤ ‖C.y j - C.y i‖ ^ 2 ∧
        ‖C.y j - C.y i‖ ^ 2 ≤ 51 / 50 * aLJ ^ 2 := by
      rcases shells hi.1 hj with h | h | h
      · exact h
      · linarith [h.1]
      · linarith
    have hjA : j ∉ Aset D.toAuxData C eta0 := fun h => absurd hjs.2 (not_le.mpr (hi.2 j h))
    by_contra hcon
    have hjT : j ∉ T := fun h => hcon (hsurj j h)
    have hc := card_first (insert j T) C.y (sep_finset fun k hk => by
      rcases Finset.mem_insert.mp hk with rfl | hk
      · exact hjA
      · exact (h1 k hk).2.1) (C.y i)
      (fun k hk => by
        rcases Finset.mem_insert.mp hk with rfl | hk
        · exact hjs.1
        · exact hlow k hk)
      (fun k hk => by
        rcases Finset.mem_insert.mp hk with rfl | hk
        · exact hjs.2
        · exact (h1 k hk).2.2)
    rw [Finset.card_insert_of_notMem hjT, hT] at hc
    omega
  · rw [abs_le]
    constructor <;> linarith [hlow _ (hν k), (h1 _ (hν k)).2.2]
  · -- consecutive neighbours are neighbours of each other
    obtain ⟨θ, t1, t2, hcos, _⟩ := hcons k
    have hc0 : 0 ≤ Real.cos θ := Real.cos_nonneg_of_neg_pi_div_two_le_of_le (by linarith) t2
    have hin : 0 ≤ inner ℝ (C.y (ν k) - C.y i) (C.y (ν (k + 1)) - C.y i) := by
      rw [inner_eq_cos, hcos]; positivity
    have hn := norm_sub_sq_real (C.y (ν k) - C.y i) (C.y (ν (k + 1)) - C.y i)
    rw [sub_sub_sub_cancel_right, norm_sub_rev] at hn
    have b1 := (h1 _ (hν k)).2.2
    have b2 := (h1 _ (hν (k + 1))).2.2
    have h6 : ∀ k : Fin 6, k + 1 ≠ k := by decide
    have hne : ν (k + 1) ≠ ν k := fun e => h6 k (hinj e)
    rcases shells (h1 _ (hν k)).2.1 hne with h | h | h
    · rw [abs_le]; constructor <;> linarith [h.1, h.2]
    · linarith [h.1]
    · linarith
  · obtain ⟨θ, t1, t2, _, hsin⟩ := hcons k
    rw [cross_eq_sin, hsin]
    have a1 := norm_pos_iff.mpr (hne0 _ (hν k))
    have a2 := norm_pos_iff.mpr (hne0 _ (hν (k + 1)))
    have a3 := Real.sin_pos_of_pos_of_lt_pi (x := θ) (by linarith) (by linarith)
    positivity

/-! ### The field at a non-hexagonal point -/

open Classical in
/-- `B(i)`: energy of the interaction with the points of `A`. -/
noncomputable def Bf (D : LocalData) (C : Conf G κ) (i : κ) : ℝ≥0∞ :=
  ∑' k, if k ∈ Aset D.toAuxData C eta0 ∧ 298 / 100 * aLJ ^ 2 ≤ ‖C.y k - C.y i‖ ^ 2 then
    ENNReal.ofReal |V ‖C.y k - C.y i‖| else 0

lemma field_large {δ : ℝ} (E : ExcessSys D.toAuxData C δ) {i : κ} (hi : i ∈ Y1 D C)
    (hhex : ¬ Hexagonal (1 / 50) C.y i) (hB : Bf D C i < ENNReal.ofReal (3 / 100)) :
    6 / 100 ≤ GE D.toAuxData C i := by
  classical
  have ha : 0 < aLJ ^ 2 := pow_pos aLJ_pos 2
  set A := Aset D.toAuxData C eta0 with hA
  have hfin : ∀ F : Finset κ, i ∈ F → 6 / 100 ≤ ∑ k ∈ F, hf D.toAuxData (C.y i - C.y k) := by
    intro F hF
    rw [← Finset.add_sum_erase _ _ hF, sub_self, hf_zero]
    set F' := F.erase i with hF'
    have hne : ∀ k ∈ F', k ≠ i := fun k hk => Finset.ne_of_mem_erase hk
    have e1 : ∑ k ∈ F', hf D.toAuxData (C.y i - C.y k) =
        ∑ k ∈ F', V ‖C.y k - C.y i‖ - ∑ k ∈ F', wf D.toAuxData (C.y i - C.y k) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [wf, norm_sub_rev (C.y k)]; ring
    -- the `w` part
    have hw : ∑ k ∈ F', wf D.toAuxData (C.y i - C.y k) ≤ eta0 := by
      have h1 : ENNReal.ofReal (∑ k ∈ F', wf D.toAuxData (C.y i - C.y k)) ≤
          phiE D.toAuxData C i := by
        rw [ENNReal.ofReal_sum_of_nonneg fun k hk => wf_nonneg _ (C.sub_ne (hne k hk))]
        refine le_trans (le_of_eq (Finset.sum_congr rfl fun k hk => ?_)) (ENNReal.sum_le_tsum F')
        rw [if_neg (hne k hk)]
      exact ((ENNReal.ofReal_lt_ofReal_iff eta0_pos).mp
        (lt_of_le_of_lt h1 (not_le.mp hi.1))).le
    -- split of the `V` part
    have s1 := Finset.sum_filter_add_sum_filter_not F' (fun k => k ∈ A)
      (fun k => V ‖C.y k - C.y i‖)
    set FA := F'.filter fun k => k ∈ A with hFA
    set FN := F'.filter fun k => ¬ k ∈ A with hFN
    have hNmem : ∀ k ∈ FN, k ≠ i ∧ k ∉ A := fun k hk =>
      ⟨hne k (Finset.mem_filter.mp hk).1, (Finset.mem_filter.mp hk).2⟩
    have hVA : -(3 / 100) ≤ ∑ k ∈ FA, V ‖C.y k - C.y i‖ := by
      have h1 : ENNReal.ofReal (∑ k ∈ FA, |V ‖C.y k - C.y i‖|) ≤ Bf D C i := by
        rw [ENNReal.ofReal_sum_of_nonneg fun k _ => abs_nonneg _]
        refine le_trans (le_of_eq (Finset.sum_congr rfl fun k hk => ?_)) (ENNReal.sum_le_tsum FA)
        have hkA := (Finset.mem_filter.mp hk).2
        have hki := hne k (Finset.mem_filter.mp hk).1
        have h2 := hi.2 k hkA
        have h3 : 298 / 100 * aLJ ^ 2 ≤ ‖C.y k - C.y i‖ ^ 2 := by
          rcases shells hi.1 hki with h | h | h
          · linarith [h.2]
          · exact h.1
          · linarith
        rw [if_pos ⟨hkA, h3⟩]
      have h2 := (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).mp (lt_of_le_of_lt h1 hB)
      have h3 : -∑ k ∈ FA, |V ‖C.y k - C.y i‖| ≤ ∑ k ∈ FA, V ‖C.y k - C.y i‖ := by
        rw [← Finset.sum_neg_distrib]
        exact Finset.sum_le_sum fun k _ => neg_abs_le _
      linarith
    set q : κ → ℝ := fun k => ‖C.y k - C.y i‖ ^ 2 with hq
    have s2 := Finset.sum_filter_add_sum_filter_not FN (fun k => q k ≤ 51 / 50 * aLJ ^ 2)
      (fun k => V ‖C.y k - C.y i‖)
    set F1 := FN.filter fun k => q k ≤ 51 / 50 * aLJ ^ 2 with hF1
    set F2 := FN.filter fun k => ¬ q k ≤ 51 / 50 * aLJ ^ 2 with hF2
    have s3 := Finset.sum_filter_add_sum_filter_not F2 (fun k => q k ≤ 302 / 100 * aLJ ^ 2)
      (fun k => V ‖C.y k - C.y i‖)
    set F3 := F2.filter fun k => q k ≤ 302 / 100 * aLJ ^ 2 with hF3
    set F4 := F2.filter fun k => ¬ q k ≤ 302 / 100 * aLJ ^ 2 with hF4
    -- first shell: at most five points
    have m1 : ∀ k ∈ F1, (k ≠ i ∧ k ∉ A) ∧ q k ≤ 51 / 50 * aLJ ^ 2 := fun k hk =>
      ⟨hNmem k (Finset.mem_filter.mp hk).1, (Finset.mem_filter.mp hk).2⟩
    have c1 : F1.card ≤ 5 := by
      have h6 : F1.card ≤ 6 := by
        refine card_first F1 C.y (sep_finset fun k hk => (m1 k hk).1.2) (C.y i)
          (fun k hk => ?_) (fun k hk => (m1 k hk).2)
        exact d0_le_iff.mp (sep_of_notMem hi.1 (m1 k hk).1.1)
      by_contra hcon
      exact hhex (hexagonal_of_six hi (T := F1) (by omega)
        fun k hk => ⟨(m1 k hk).1.1, (m1 k hk).1.2, (m1 k hk).2⟩)
    have hV1 : -5 ≤ ∑ k ∈ F1, V ‖C.y k - C.y i‖ := by
      have h1 := Finset.card_nsmul_le_sum F1 (fun k => V ‖C.y k - C.y i‖) (-1)
        fun k _ => V_ge_neg_one _
      rw [nsmul_eq_mul] at h1
      have h2 : (F1.card : ℝ) ≤ 5 := by exact_mod_cast c1
      linarith
    -- third shell: at most ten points
    have m3 : ∀ k ∈ F3, (k ≠ i ∧ k ∉ A) ∧ 298 / 100 * aLJ ^ 2 ≤ q k ∧
        q k ≤ 302 / 100 * aLJ ^ 2 := by
      intro k hk
      have h1 := Finset.mem_filter.mp hk
      have h2 := Finset.mem_filter.mp h1.1
      refine ⟨hNmem k h2.1, ?_, h1.2⟩
      rcases shells hi.1 (hNmem k h2.1).1 with h | h | h
      · exact absurd h.2 h2.2
      · exact h.1
      · have h3 := h1.2
        simp only [hq] at h3
        linarith
    have hV3 : -0.78572 ≤ ∑ k ∈ F3, V ‖C.y k - C.y i‖ := by
      have h1 := Finset.card_nsmul_le_sum F3 (fun k => V ‖C.y k - C.y i‖) (-0.078572)
        fun k hk => V_third (m3 k hk).2.1
      rw [nsmul_eq_mul] at h1
      have h2 : F3.card ≤ 10 := card_third F3 C.y (sep_finset fun k hk => (m3 k hk).1.2) (C.y i)
        (fun k hk => (m3 k hk).2.1) (fun k hk => (m3 k hk).2.2)
      have h3 : (F3.card : ℝ) ≤ 10 := by exact_mod_cast h2
      linarith
    -- the rest
    have m4 : ∀ k ∈ F4, (k ≠ i ∧ k ∉ A) ∧ 63 / 16 * aLJ ^ 2 ≤ q k := by
      intro k hk
      have h1 := Finset.mem_filter.mp hk
      have h2 := Finset.mem_filter.mp h1.1
      refine ⟨hNmem k h2.1, ?_⟩
      rcases shells hi.1 (hNmem k h2.1).1 with h | h | h
      · exact absurd h.2 h2.2
      · exact absurd h.2 h1.2
      · exact h
    have hV4 : -0.8802 ≤ ∑ k ∈ F4, V ‖C.y k - C.y i‖ := by
      have h1 := tail_M3 F4 C.y (sep_finset fun k hk => (m4 k hk).1.2) (C.y i)
        (fun k hk => (m4 k hk).2)
      have h2 : -∑ k ∈ F4, 2 * (‖C.y k - C.y i‖ ^ 6)⁻¹ ≤ ∑ k ∈ F4, V ‖C.y k - C.y i‖ := by
        rw [← Finset.sum_neg_distrib]
        exact Finset.sum_le_sum fun k _ => V_ge_neg_two _
      linarith
    have he := eTri_bounds.1
    rw [e1]
    unfold eta0 at hw
    norm_num at he hV3 hV4 hw ⊢
    linarith
  have ht : Tendsto (fun F : Finset κ => ∑ k ∈ F, hf D.toAuxData (C.y i - C.y k)) atTop
      (𝓝 (GE D.toAuxData C i)) := (E.summ i).hasSum
  refine ge_of_tendsto ht ?_
  filter_upwards [eventually_ge_atTop {i}] with F hF
  exact hfin F (hF (Finset.mem_singleton_self i))

end

end LJ.Local
