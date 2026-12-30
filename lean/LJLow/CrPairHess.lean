import LJLow.CrCurvature

/-! # The pair formula for the Hessian in Lemma 11.1 -/

open Filter Set Topology
namespace LJ.Low
open LJ LowStatement

noncomputable def pairQuotient (m n : ℝ) (v u : Plane) (t : ℝ) : ℝ :=
  (pot m n (v + t • u) + pot m n (v + (-t) • u) - 2 * pot m n v) / t ^ 2

variable {m n ℓ : ℝ} (hn : 2 < n) (hm : n < m)
include hn hm

lemma pair_remainder {δ : ℝ} (hδ : 0 < δ) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ v u : Plane, δ ≤ ‖v‖ → ∀ t : ℝ, 0 < t → t * ‖u‖ ≤ δ / 4 →
    |pairQuotient m n v u t - bf (HV m n v) u u| ≤ C * dcy n v * ‖u‖ ^ 3 * t := by
  obtain ⟨C,hc,h⟩ := V_taylor hn hm hδ
  refine ⟨2 * C, by positivity, fun v u hv t ht hd => ?_⟩
  have he : ‖t • u‖ = t * ‖u‖ := by rw [norm_smul,Real.norm_eq_abs,abs_of_pos ht]
  have h1 := h v (t • u) hv (he.trans_le hd)
  have h2 := h v (-(t • u)) hv (by rw [norm_neg,he];exact hd)
  have hx : LV m n v (-(t • u)) = -LV m n v (t • u) := by
    simpa using LV_smul m n v (t • u) (-1)
  rw [hx,bf_neg,norm_neg] at h2
  rw [he,bf_smul] at h1 h2
  unfold pairQuotient pot
  rw [neg_smul,abs_le,le_sub_iff_add_le,le_div_iff₀ (by positivity),sub_le_iff_le_add,div_le_iff₀ (by positivity)]
  constructor <;> linarith only [(abs_le.mp h1).1,(abs_le.mp h1).2,(abs_le.mp h2).1,(abs_le.mp h2).2]

lemma pair_limit (v u : Plane) (hv : u = 0 ∨ v ≠ 0) :
    Tendsto (pairQuotient m n v u) (𝓝[>] 0) (𝓝 (bf (HV m n v) u u)) := by
  rcases hv with rfl | hv
  · have h0 : pairQuotient m n v 0 = fun _ => 0 := by
      funext t; unfold pairQuotient; rw [smul_zero, smul_zero, add_zero]; ring
    rw [h0, bf_zero_left]
    exact tendsto_const_nhds
  have hd := norm_pos_iff.mpr hv
  obtain ⟨C,_,h⟩ := pair_remainder hn hm hd
  have ht : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have ht' : Tendsto (fun t : ℝ => t * ‖u‖) (𝓝[>] 0) (𝓝 0) := by simpa using ht.mul_const ‖u‖
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (.of_forall fun _ => norm_nonneg _) ?_
    (show Tendsto (fun t => C * dcy n v * ‖u‖ ^ 3 * t) (𝓝[>] 0) (𝓝 0) by
      simpa using ht.const_mul (C * dcy n v * ‖u‖ ^ 3))
  filter_upwards [self_mem_nhdsWithin,ht'.eventually_le_const (show 0 < ‖v‖/4 by positivity)] with t h1 h2
  rw [Real.norm_eq_abs]
  exact h v u le_rfl t h1 h2

variable {N : ℕ} {S : Finset Site} {x : Mob N}
local notation "Fixed" S => {p : Site // p ∉ S}

noncomputable def frozenPairHess (m n ℓ : ℝ) (S : Finset Site) (x u : Mob N) : ℝ :=
  1/2 * ∑ i, ∑ j, bf (HV m n (x i - x j)) (u i - u j) (u i - u j) +
    ∑ i, ∑' p : Fixed S, bf (HV m n (x i - triPoint ℓ p.1)) (u i) (u i)

lemma outer_limit (hl : 0 < ℓ) {z : Plane} (hz : z ∈ voronoiUnion ℓ S) (u : Plane) :
    Tendsto (fun t => ∑' p : Fixed S, pairQuotient m n (z - triPoint ℓ p.1) u t)
      (𝓝[>] 0) (𝓝 (∑' p : Fixed S, bf (HV m n (z - triPoint ℓ p.1)) u u)) := by
  let v := fun p : Fixed S => z - triPoint ℓ p.1
  have hgap : ∀ p : Fixed S, ℓ / 2 ≤ ‖v p‖ := fun p => frozen_gap hl hz p.2
  obtain ⟨C,hc,h⟩ := pair_remainder hn hm (half_pos hl)
  obtain ⟨A,ha,hA⟩ := HV_bound hn hm (half_pos hl)
  have hs : Summable fun p => dcy n (v p) := (summable_dcy hl hn z).subtype _
  refine tendsto_tsum_of_dominated_convergence (hs.mul_right (C * ‖u‖ ^ 3 + 4 * A * ‖u‖ ^ 2))
    (fun p => pair_limit hn hm (v p) u (.inr (norm_pos_iff.mp ((half_pos hl).trans_le (hgap p))))) ?_
  have ht : Tendsto (fun t : ℝ => t * ‖u‖) (𝓝[>] 0) (𝓝 0) := by
    simpa using (tendsto_id.mono_left (nhdsWithin_le_nhds (a := (0:ℝ)) (s := Ioi 0))).mul_const ‖u‖
  filter_upwards [Ioo_mem_nhdsGT (zero_lt_one : (0:ℝ)<1),ht.eventually_le_const
    (show 0 < ℓ/2/4 by positivity)] with t ht hd p
  have h1 := (h (v p) u (hgap p) t ht.1 hd).trans
    (mul_le_of_le_one_right (by have := dcy_pos n (v p); positivity) ht.2.le)
  have h2 := bf_le (hA _ (hgap p)) u
  rw [Real.norm_eq_abs]
  have h3 := abs_sub_abs_le_abs_sub (pairQuotient m n (v p) u t) (bf (HV m n (v p)) u u)
  change |pairQuotient m n (v p) u t| ≤ dcy n (v p) * _
  linarith only [h1,h2,h3]

lemma pair_quotients_sum (hl : 0 < ℓ) (S : Finset Site) (x u : Mob N) (t : ℝ) :
    let U : Mob N → ℝ := frozenEnergy m n ℓ S
    (U (x + t • u) + U (x + (-t) • u) - 2 * U x) / t ^ 2 =
      1/2 * ∑ i, ∑ j, pairQuotient m n (x i - x j) (u i - u j) t +
      ∑ i, ∑' p : Fixed S, pairQuotient m n (x i - triPoint ℓ p.1) (u i) t := by
  have hs : ∀ z, Summable fun p : Fixed S => pot m n (z - triPoint ℓ p.1) :=
    fun z => (summable_V hn hm hl z).subtype _
  have ha : ∀ i, ∑' p : Fixed S, pairQuotient m n (x i - triPoint ℓ p.1) (u i) t =
      ((∑' p : Fixed S, pot m n (x i + t • u i - triPoint ℓ p.1)) +
       (∑' p : Fixed S, pot m n (x i + (-t) • u i - triPoint ℓ p.1)) -
       2 * (∑' p : Fixed S, pot m n (x i - triPoint ℓ p.1))) / t ^ 2 := by
    intro i
    simp only [pairQuotient,sub_add_eq_add_sub,div_eq_mul_inv]
    rw [tsum_mul_right, ((hs _).add (hs _)).tsum_sub ((hs _).mul_left 2),
      (hs _).tsum_add (hs _), tsum_mul_left]
  dsimp only
  simp_rw [ha]
  simp only [frozenEnergy, pairQuotient, Pi.add_apply, Pi.smul_apply, smul_sub, add_sub_add_comm,
    ← Finset.sum_div, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
  ring

theorem frozenHess_pairs (hl : 0 < ℓ) (hx : x ∈ confs (voronoiUnion ℓ S) N)
    (hi : Function.Injective x) (u : Mob N) :
    fderiv ℝ (fderiv ℝ (frozenEnergy m n ℓ S)) x u u = frozenPairHess m n ℓ S x u := by
  have hm' : ∀ i j, Tendsto (pairQuotient m n (x i - x j) (u i - u j)) (𝓝[>] 0)
      (𝓝 (bf (HV m n (x i - x j)) (u i - u j) (u i - u j))) := by
    intro i j
    apply pair_limit hn hm
    by_cases h : i = j
    · left; rw [h,sub_self]
    · exact Or.inr (sub_ne_zero.mpr (hi.ne h))
  have hu := frozenHess_limit hn hm hl hx hi u
  have hv := ((tendsto_finsetSum Finset.univ fun i _ =>
    tendsto_finsetSum Finset.univ fun j _ => hm' i j).const_mul (1/2:ℝ)).add
    (tendsto_finsetSum Finset.univ fun i _ => outer_limit hn hm hl (hx i) (u i))
  exact tendsto_nhds_unique (hu.congr (fun t => pair_quotients_sum hn hm hl S x u t)) hv

end LJ.Low
