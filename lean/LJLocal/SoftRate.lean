import LJLocal.SoftHex
import LJLocal.Exact

/-! # Hexagonal and regular particles for bounded potentials, with the rate in the tolerance -/

open Filter Topology
open scoped Real ENNReal

namespace LJ.Local

open LJ
open OAI.SharpPlanar (hexNat firstShell firstShell_iff)

/-! ### The two notions of hexagonal points -/

lemma abs_cross_le (u v : Plane) : |cross u v| ≤ ‖u‖ * ‖v‖ := by
  refine abs_le_of_sq_le_sq ?_ (by positivity)
  rw [cross_sq, mul_pow]
  linarith [sq_nonneg (inner ℝ u v)]

lemma cross_add_left (u v w : Plane) : cross (u + v) w = cross u w + cross v w := by
  simp only [cross, PiLp.add_apply]; ring

lemma cross_add_right (u v w : Plane) : cross u (v + w) = cross u v + cross u w := by
  simp only [cross, PiLp.add_apply]; ring

lemma cross_swap (u v : Plane) : cross u v = -cross v u := by
  simp only [cross]; ring

lemma cross_sub_self (u v : Plane) : cross u (u - v) = cross v u := by
  simp only [cross, PiLp.sub_apply]; ring

lemma near_sq {v w : Plane} (hw : ‖w‖ = aLJ) (h : ‖v - w‖ ≤ 1 / 125 * aLJ) :
    |‖v‖ ^ 2 - aLJ ^ 2| ≤ 1 / 50 * aLJ ^ 2 := by
  have ha := aLJ_pos
  have h1 := norm_sub_norm_le v w
  have h2 := norm_sub_norm_le w v
  rw [norm_sub_rev w v] at h2
  rw [hw] at h1 h2
  have h3 : 0 ≤ ‖v‖ := norm_nonneg _
  rw [abs_le]
  constructor <;> nlinarith

lemma eu_mem (k : Fin 6) : eu k ∈ firstShell := by revert k; decide

lemma eu_add_two (k : Fin 6) : eu (k + 2) = eu (k + 1) - eu k := by revert k; decide

lemma hexagonal_of_isHex {κ : Type*} {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ : δ ≤ 1 / 250) {y : κ → Plane} {i : κ}
    (h : IsHex δ y i) : Hexagonal (1 / 50) y i := by
  have ha := aLJ_pos
  obtain ⟨Q, ν, hQ⟩ := h
  set E : Fin 6 → Plane := fun k => Q (ev (eu k)) with hE
  set p : Fin 6 → Plane := fun k => y (ν (eu k)) - y i with hp
  have hEn : ∀ k, ‖E k‖ = aLJ := fun k => by
    rw [hE]; dsimp only; rw [Q.norm_map, norm_ev_unit (eu_mem k)]
  have hd : ∀ k, ‖p k - E k‖ ≤ 1 / 250 * aLJ := fun k =>
    ((hQ.near _ (eu_mem k)).2).trans (mul_le_mul_of_nonneg_right hδ ha.le)
  have hE2 : ∀ k, E (k + 2) = E (k + 1) - E k := fun k => by
    rw [hE]; dsimp only; rw [eu_add_two, ev_sub, map_sub]
  have hc : ∀ k, cross (E (k + 1)) (E (k + 2)) = cross (E k) (E (k + 1)) := fun k => by
    rw [hE2, cross_sub_self]
  -- all consecutive cross products agree
  have hcc : ∀ k, cross (E k) (E (k + 1)) = cross (E 0) (E 1) := by
    have e : ∀ k : Fin 6, k + 2 = k + 1 + 1 := by decide
    have h1 : ∀ k, cross (E (k + 1)) (E (k + 1 + 1)) = cross (E k) (E (k + 1)) := fun k => by
      rw [← e]; exact hc k
    intro k
    have a1 := h1 0
    have a2 := h1 1
    have a3 := h1 2
    have a4 := h1 3
    have a5 := h1 4
    simp only [show (0 : Fin 6) + 1 = 1 from rfl, show (1 : Fin 6) + 1 = 2 from rfl,
      show (2 : Fin 6) + 1 = 3 from rfl, show (3 : Fin 6) + 1 = 4 from rfl,
      show (4 : Fin 6) + 1 = 5 from rfl, show (5 : Fin 6) + 1 = 0 from rfl] at a1 a2 a3 a4 a5
    fin_cases k
    · rfl
    · exact a1
    · exact a2.trans a1
    · exact a3.trans (a2.trans a1)
    · exact a4.trans (a3.trans (a2.trans a1))
    · exact a5.trans (a4.trans (a3.trans (a2.trans a1)))
  have hsq : cross (E 0) (E 1) ^ 2 = 3 / 4 * (aLJ ^ 2) ^ 2 := by
    have h2 := norm_sub_sq_real (E 1) (E 0)
    have h3 : E 1 - E 0 = E 2 := (hE2 0).symm
    rw [h3, hEn, hEn, hEn] at h2
    have h4 : inner ℝ (E 0) (E 1) = aLJ ^ 2 / 2 := by rw [real_inner_comm]; linarith
    rw [cross_sq, hEn, hEn, h4]; ring
  -- perturbation of cross products
  have hpert : ∀ k l, |cross (p k) (p l) - cross (E k) (E l)| ≤ 1 / 100 * aLJ ^ 2 := by
    intro k l
    have e : cross (p k) (p l) - cross (E k) (E l) =
        cross (E k) (p l - E l) + cross (p k - E k) (E l) + cross (p k - E k) (p l - E l) := by
      simp only [cross, PiLp.sub_apply]; ring
    rw [e]
    have b1 := abs_cross_le (E k) (p l - E l)
    have b2 := abs_cross_le (p k - E k) (E l)
    have b3 := abs_cross_le (p k - E k) (p l - E l)
    rw [hEn] at b1 b2
    have d1 := hd k
    have d2 := hd l
    have n1 := norm_nonneg (p k - E k)
    have n2 := norm_nonneg (p l - E l)
    have b4 : ‖p k - E k‖ * ‖p l - E l‖ ≤ 1 / 250 * aLJ * (1 / 250 * aLJ) :=
      mul_le_mul d1 d2 n2 (by positivity)
    have b5 := mul_le_mul_of_nonneg_left d2 ha.le
    have b6 := mul_le_mul_of_nonneg_right d1 ha.le
    refine (abs_add_three _ _ _).trans ?_
    nlinarith
  have hside : ∀ k, |‖p (k + 1) - p k‖ ^ 2 - aLJ ^ 2| ≤ 1 / 50 * aLJ ^ 2 := by
    intro k
    refine near_sq (hEn (k + 2)) ?_
    have e : p (k + 1) - p k - E (k + 2) = (p (k + 1) - E (k + 1)) - (p k - E k) := by
      rw [hE2]; abel
    rw [e]
    refine (norm_sub_le _ _).trans ((add_le_add (hd _) (hd _)).trans (le_of_eq (by ring)))
  have hlen : ∀ k, |‖p k‖ ^ 2 - aLJ ^ 2| ≤ 1 / 50 * aLJ ^ 2 := fun k =>
    near_sq (hEn k) ((hd k).trans (by nlinarith))
  have hcov : ∀ j, j ≠ i → ‖y j - y i‖ ≤ 13 / 10 * aLJ → ∃ k, ν (eu k) = j := by
    intro j hj hd
    obtain ⟨q, hq, e⟩ := hQ.cover j hj hd
    obtain ⟨k, rfl⟩ := eu_surj q hq
    exact ⟨k, e⟩
  have hdiff : ∀ k l, y (ν (eu k)) - y (ν (eu l)) = p k - p l := fun k l => by
    rw [hp]; dsimp only; abel
  have hbig : ∀ c : ℝ, c ^ 2 = 3 / 4 * (aLJ ^ 2) ^ 2 → 0 < c → 1 / 100 * aLJ ^ 2 < c := by
    intro c h1 h2
    have h3 : 0 < aLJ ^ 2 := by positivity
    by_contra h
    have h4 := pow_le_pow_left₀ h2.le (not_lt.mp h) 2
    rw [h1] at h4
    nlinarith [sq_nonneg (aLJ ^ 2), pow_pos h3 2]
  have hne : cross (E 0) (E 1) ≠ 0 := by
    intro h
    rw [h] at hsq
    have : 0 < (aLJ ^ 2) ^ 2 := by positivity
    norm_num at hsq
    exact ha.ne' hsq
  rcases lt_or_gt_of_ne hne with hneg | hpos
  · -- reversed orientation
    have r1 : ∀ k : Fin 6, -(k + 1) + 1 = -k := by decide
    refine ⟨fun k => ν (eu (-k)), fun k => (hQ.near _ (eu_mem _)).1, fun j hj hd => ?_,
      fun k => hlen _, fun k => ?_, fun k => ?_⟩
    · obtain ⟨k, hk⟩ := hcov j hj hd
      exact ⟨-k, by rw [neg_neg]; exact hk⟩
    · rw [hdiff, norm_sub_rev]
      have := hside (-(k + 1))
      rwa [r1] at this
    · change 0 < cross (p (-k)) (p (-(k + 1)))
      have h1 := (abs_le.mp (hpert (-(k + 1)) (-k))).2
      have h2 := hcc (-(k + 1))
      rw [r1] at h2
      rw [h2] at h1
      have h3 := hbig (-cross (E 0) (E 1)) (by rw [neg_sq]; exact hsq) (by linarith)
      rw [cross_swap]
      linarith
  · refine ⟨fun k => ν (eu k), fun k => (hQ.near _ (eu_mem _)).1, hcov, hlen, fun k => ?_,
      fun k => ?_⟩
    · rw [hdiff]; exact hside k
    · change 0 < cross (p k) (p (k + 1))
      have h1 := (abs_le.mp (hpert k (k + 1))).1
      rw [hcc k] at h1
      have h3 := hbig _ hsq hpos
      linarith

/-! ### Counting -/

variable {N : ℕ}

open Classical in
/-- Refinement for finite configurations. -/
lemma card_hex_refine {x : Fin N → Plane} (hx : Function.Injective x) {τ : ℝ} (A : Fin N → Prop)
    (hpair : ∀ i k, k ≠ i → |‖x k - x i‖ ^ 2 - aLJ ^ 2| ≤ 1 / 50 * aLJ ^ 2 →
      ¬ |‖x k - x i‖ ^ 2 - aLJ ^ 2| ≤ τ * aLJ ^ 2 → A i) :
    ((Finset.univ.filter fun i => ¬ Hexagonal τ x i).card : ℝ) ≤
      (Finset.univ.filter fun i => ¬ Hexagonal (1 / 50) x i).card +
        7 * (Finset.univ.filter A).card := by
  have h := cnt_hex_refine (C := freeConf x hx) (τ := τ) (A := {i | A i})
    (fun g i => by rw [Subsingleton.elim g 1, one_smul]) hpair
  change (freeConf x hx).cnt {i | ¬ Hexagonal τ x i} ≤
    (freeConf x hx).cnt {i | ¬ Hexagonal (1 / 50) x i} + _ at h
  rw [cnt_free, cnt_free, cnt_free] at h
  have h2 : (Finset.univ.filter fun i => ¬ Hexagonal τ x i).card ≤
      (Finset.univ.filter fun i => ¬ Hexagonal (1 / 50) x i).card +
        ((Finset.univ.filter A).card + 6 * (Finset.univ.filter A).card) := by exact_mod_cast h
  have h3 : ((Finset.univ.filter fun i => ¬ Hexagonal τ x i).card : ℝ) ≤
      (Finset.univ.filter fun i => ¬ Hexagonal (1 / 50) x i).card +
        ((Finset.univ.filter A).card + 6 * (Finset.univ.filter A).card) := by exact_mod_cast h2
  linarith

open Classical in
/-- Defective particles are controlled by the particles which are not hexagonal. -/
lemma nBad_le_nonhex {x : Fin N → Plane} (hx : Function.Injective x) {R ε : ℝ} (hR : 0 < R)
    (hε : 0 < ε) (hεa : ε ≤ aLJ / 4) :
    (nBad R ε x : ℝ) ≤ (1 + (1 + 2.1 * (nuR R : ℝ)) ^ 2) *
      (Finset.univ.filter fun i => ¬ Hexagonal (tauR R ε) x i).card := by
  have h := cnt_defective_le (C := freeConf x hx) hR hε hεa
  change (freeConf x hx).cnt {i | ¬ Good R ε x i} ≤
    (freeConf x hx).cnt {i | ¬ Hexagonal (tauR R ε) x i} +
      _ * (freeConf x hx).cnt {i | ¬ Hexagonal (tauR R ε) x i} at h
  rw [cnt_free, cnt_free] at h
  have e : nBad R ε x = (Finset.univ.filter fun i => ¬ Good R ε x i).card := by
    unfold nBad; rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  rw [e]
  refine real_of_cnt (by positivity) (h.trans (le_of_eq ?_))
  rw [add_mul, one_mul, ENNReal.ofReal_add (by positivity) (by positivity),
    ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_natCast]

namespace Soft

open Classical in
/-- All but `O(θ⁻² δ)` particles are `θ`-hexagonal. -/
theorem card_nonhex_le (D : Soft) : ∃ K : ℝ, 0 < K ∧ ∀ θ : ℝ, 0 < θ → θ ≤ 1 / 50 →
    ∀ (N : ℕ) (x : Fin N → Plane), Function.Injective x →
      ((Finset.univ.filter fun i => ¬ Hexagonal θ x i).card : ℝ) ≤
        K * (θ ^ 2)⁻¹ * excess D x := by
  have ha := aLJ_pos
  have ha2 : 0 < aLJ ^ 2 := by positivity
  obtain ⟨K1, hK1, hnon⟩ := nonhex_le D (δ := 1 / 250) (by norm_num) (by norm_num)
  obtain ⟨c, hc, hq⟩ := quad_fiftieth D
  refine ⟨K1 + 14 / c, by positivity, fun θ hθ hθ1 N x hx => ?_⟩
  have hex0 := excess_nonneg D hx
  set A : Fin N → Prop := fun i => c * θ ^ 2 ≤ phi D x i with hA
  have h1 := card_hex_refine hx (τ := θ) A (fun i k hk h1 h2 => by
    refine le_trans ?_ (term_le_phi D hx hk)
    have hne : x i - x k ≠ 0 := sub_ne_zero.mpr fun e => hk (hx e).symm
    rw [uz_ne D hne, norm_sub_rev]
    set r := ‖x k - x i‖ ^ 2 with hr
    have e : r / aLJ ^ 2 - 1 = (r - aLJ ^ 2) / aLJ ^ 2 := by rw [sub_div, div_self ha2.ne']
    have e1 : |r / aLJ ^ 2 - 1| = |r - aLJ ^ 2| / aLJ ^ 2 := by
      rw [e, abs_div, abs_of_pos ha2]
    have h3 := hq (r / aLJ ^ 2) (by rw [e1, div_le_iff₀ ha2]; exact h1)
    have h4 : hf D (x i - x k) = D.P.f (r / aLJ ^ 2) := by rw [hf, norm_sub_rev]
    rw [h4]
    refine le_trans (mul_le_mul_of_nonneg_left ?_ hc.le) h3
    rw [← sq_abs (r / aLJ ^ 2 - 1)]
    refine pow_le_pow_left₀ hθ.le ?_ 2
    rw [e1, le_div_iff₀ ha2]
    exact (not_le.mp h2).le)
  have h2 : ((Finset.univ.filter fun i => ¬ Hexagonal (1 / 50) x i).card : ℝ) ≤
      K1 * excess D x := by
    refine le_trans ?_ (hnon N x hx)
    exact_mod_cast Finset.card_le_card fun i hi => by
      rw [Finset.mem_filter] at hi ⊢
      exact ⟨hi.1, fun h => hi.2 (hexagonal_of_isHex (by norm_num) le_rfl h)⟩
  have h3 : ((Finset.univ.filter A).card : ℝ) ≤ 2 / (c * θ ^ 2) * excess D x := by
    have h4 := Finset.card_nsmul_le_sum (Finset.univ.filter A) (phi D x) (c * θ ^ 2)
      (fun i hi => (Finset.mem_filter.mp hi).2)
    rw [nsmul_eq_mul] at h4
    have h5 : ∑ i ∈ Finset.univ.filter A, phi D x i ≤ ∑ i, phi D x i :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
        (fun i _ _ => phi_nonneg D hx i)
    have h6 := sum_phi_le D x
    rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
    linarith
  have hθ2 : 1 ≤ (θ ^ 2)⁻¹ := by
    rw [one_le_inv₀ (by positivity)]
    nlinarith
  have h7 : K1 * excess D x ≤ K1 * (θ ^ 2)⁻¹ * excess D x := by
    have := mul_le_mul_of_nonneg_left hθ2 (mul_nonneg hK1.le hex0)
    nlinarith
  have h8 : 7 * (2 / (c * θ ^ 2) * excess D x) = 14 / c * (θ ^ 2)⁻¹ * excess D x := by
    field_simp; ring
  calc ((Finset.univ.filter fun i => ¬ Hexagonal θ x i).card : ℝ) ≤ _ := h1
    _ ≤ K1 * (θ ^ 2)⁻¹ * excess D x + 7 * (2 / (c * θ ^ 2) * excess D x) := by linarith
    _ = _ := by rw [h8]; ring

/-- The members `τ ≥ κ` of the one-parameter family. -/
theorem exists_of_kappa_le {τ : ℝ} (hτ : kappa ≤ τ) : ∃ D : Soft, D.U = LJ.phi τ ∧
    D.P.f 0 = -∑' p : NZ, LJ.phi τ (hexNat p.1) := by
  have hk := kappa_ge
  have τ0 : 0 < τ := by linarith
  obtain ⟨P, hP, hq⟩ := exists_tauPair_dir hτ
  set E := expPair (-(Mt' τ / Mt τ ^ 2)) (-(1 / Mt τ)) τ0 with hE
  refine ⟨⟨LJ.phi τ, P, continuous_iff_continuousAt.mpr fun s => (hasDerivAt_phi τ s).continuousAt,
    E.C, fun s hs => E.bound_f s hs, fun s hs => ?_, fun s hs he => ?_,
    fun s hs => phi_neg (by linarith) hs, hq, hP.g_nonneg, hP.g_eq⟩, rfl, hP.f_zero⟩
  · rcases hs.eq_or_lt with rfl | h
    · exact hP.at_zero.le
    · exact hP.le s h
  · rcases hs.eq_or_lt with rfl | h
    · exact absurd he hP.at_zero.ne
    · exact hP.eq s h he

end Soft

end LJ.Local
