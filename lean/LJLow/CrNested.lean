import LJLow.CrGram

/-!
# Lemma 3.1. Nested smooth radial Fourier minorants

A second scalar cutoff forces the *closed* support into the positive
set away from zero. Extract a subsequence on which every earlier
support lies in a region of relative error at most one half.
-/

open MeasureTheory Set Filter Topology
open scoped Real ContDiff FourierTransform SchwartzMap
namespace LJ.Low
open LJ

namespace Ker

noncomputable def envelope (K : Ker) (z : Plane) : ℝ := K.k z + √(K.k z) * ‖z‖ ^ 2

lemma envelope_nonneg {K : Ker} (hk : ∀ z, 0 ≤ K.k z) (z : Plane) : 0 ≤ K.envelope z :=
  add_nonneg (hk z) (by positivity)

/-- All fields concern the Fourier side of the approximation. -/
structure Minorant (K G : Ker) (ε : ℝ) : Prop where
  smooth : ContDiff ℝ ∞ G.k
  compact : HasCompactSupport G.k
  nonneg : ∀ z, 0 ≤ G.k z
  le : ∀ z, G.k z ^ 2 ≤ K.k z
  supp : tsupport G.k ⊆ {z | z ≠ 0 ∧ 0 < K.k z}
  error : ∀ z, (K.k z - G.k z ^ 2) * ‖z‖ ^ 2 ≤ ε * K.envelope z

variable {K G : Ker} {ε : ℝ}

lemma Minorant.zero (h : K.Minorant G ε) : G.k 0 = 0 :=
  image_eq_zero_of_notMem_tsupport (fun h0 => (h.supp h0).1 rfl)

lemma Minorant.rapid (h : K.Minorant G ε) : G.Rapid := G.rapid h.smooth h.compact

lemma Minorant.rapid_sq (h : K.Minorant G ε) : G.sqr.Rapid :=
  G.sqr.rapid (h.smooth.pow 2) (h.compact.comp_left (g := fun x : ℝ => x ^ 2) (by simp))

lemma minorant_exists (hk : ∀ z, 0 ≤ K.k z) (he : 0 < ε) : ∃ G, K.Minorant G ε := by
  let t := ε/3
  have ht : 0 < t := by unfold t; positivity
  obtain ⟨F,h0,h1,hz,hs,hc,_,hb⟩ := exists_sqrt_weighted K hk ht
  let χ := fun z => Real.smoothTransition (F.k z / t - 1)
  have hs' : ContDiff ℝ ∞ χ :=
    Real.smoothTransition.contDiff.comp ((hs.div_const _).sub contDiff_const)
  have hχ : ∀ z, χ z ∈ Icc (0 : ℝ) 1 :=
    fun z => ⟨Real.smoothTransition.nonneg _,Real.smoothTransition.le_one _⟩
  have hu : ∀ z, 0 ≤ F.k z * χ z := fun z => mul_nonneg (h0 z) (hχ z).1
  have hv : ∀ z, F.k z * χ z ≤ F.k z := fun z => mul_le_of_le_one_right (h0 z) (hχ z).2
  let G : Ker := ⟨fun z => F.k z * χ z, F.cont.mul hs'.continuous,
    fun z w h => by unfold χ; rw [F.rad z w h], F.C,F.c,F.c_pos,fun z => by
      rw [abs_of_nonneg (hu z)]; exact (hv z).trans ((le_abs_self _).trans (F.bound z))⟩
  refine ⟨G,hs.mul hs',hc.mul_right,hu,fun z => (pow_le_pow_left₀ (hu z) (hv z) 2).trans (h1 z),?_,?_⟩
  · have ha : tsupport G.k ⊆ {z | t ≤ F.k z} := by
      refine closure_minimal ?_ (isClosed_le continuous_const F.cont)
      intro z h
      change t ≤ F.k z
      by_contra! he
      have h2 : χ z = 0 := Real.smoothTransition.zero_of_nonpos (by rw [sub_nonpos,div_le_one ht]; exact he.le)
      exact h (show F.k z * χ z = 0 by rw [h2,mul_zero])
    intro z h
    have h2 : 0 < F.k z := ht.trans_le (ha h)
    exact ⟨fun he => h2.ne' (he ▸ hz), (sq_pos_of_pos h2).trans_le (h1 z)⟩
  · intro z
    have h2 : F.k z ^ 2 - G.k z ^ 2 ≤ 2*t*√(K.k z) := by
      by_cases hx : 2*t ≤ F.k z
      · have ho : χ z = 1 := Real.smoothTransition.one_of_one_le
          (by rw [le_sub_iff_add_le, le_div_iff₀ ht]; linarith)
        change _ - (F.k z * χ z)^2 ≤ _
        rw [ho,mul_one,sub_self]; positivity
      · have hf := Real.le_sqrt_of_sq_le (h1 z)
        have h3 := mul_le_mul (not_le.mp hx).le hf (h0 z) (by positivity)
        nlinarith [sq_nonneg (G.k z)]
    have h3 := mul_le_mul_of_nonneg_right h2 (sq_nonneg ‖z‖)
    have h4 := mul_nonneg ht.le (hk z)
    unfold envelope
    rw [show ε = 3*t by unfold t; ring]
    linarith only [hb z,h3,h4]

noncomputable def accuracy (j : ℕ) : ℝ := 1 / ((j : ℝ)+1)
lemma accuracy_pos (j : ℕ) : 0 < accuracy j := by unfold accuracy; positivity
lemma accuracy_zero : Tendsto accuracy atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat

lemma support_eventually (h : K.Minorant G ε)
    {L : ℕ → Ker} (hL : ∀ j, K.Minorant (L j) (accuracy j)) :
    ∀ᶠ j in atTop, ∀ z ∈ tsupport G.k, K.k z / 2 ≤ (L j).k z ^ 2 := by
  rcases (tsupport G.k).eq_empty_or_nonempty with he | he
  · simp [he]
  obtain ⟨z,hz,hmin⟩ := h.compact.isCompact.exists_isMinOn he
    (f := fun z => K.k z * ‖z‖ ^ 2) (K.cont.mul (continuous_norm.pow 2)).continuousOn
  have hp := h.supp hz
  have ht := mul_pos hp.2 (pow_pos (norm_pos_iff.mpr hp.1) 2)
  obtain ⟨C,c,hc,hC,hu⟩ := root_envelope K
  have h0 : Tendsto (fun j => accuracy j * C) atTop (𝓝 0) := by simpa using accuracy_zero.mul_const C
  filter_upwards [h0.eventually_le_const (half_pos ht)] with j hj w hw
  have h1 : K.envelope w ≤ C := (hu w).trans
    (mul_le_of_le_one_right hC (Real.exp_le_one_iff.mpr (by nlinarith [mul_nonneg hc.le (sq_nonneg ‖w‖)])))
  have h2 := ((hL j).error w).trans ((mul_le_mul_of_nonneg_left h1 (accuracy_pos j).le).trans hj)
  have h3 : K.k z * ‖z‖ ^ 2 ≤ K.k w * ‖w‖ ^ 2 := hmin hw
  refine le_of_mul_le_mul_right ?_ (pow_pos (norm_pos_iff.mpr (h.supp hw).1) 2)
  linarith only [h2,h3]

structure RootSequence (K : Ker) (G : ℕ → Ker) : Prop where
  minor : ∀ j, K.Minorant (G j) (accuracy j)
  nested : ∀ i j, i < j → ∀ z ∈ tsupport (G i).k, K.k z / 2 ≤ (G j).k z ^ 2

theorem root_sequence (hk : ∀ z, 0 ≤ K.k z) : ∃ G, K.RootSequence G := by
  choose L hL using fun j => minorant_exists hk (accuracy_pos j)
  let rel := fun i j : ℕ => i < j ∧ ∀ z ∈ tsupport (L i).k, K.k z / 2 ≤ (L j).k z ^ 2
  obtain ⟨φ,_,hφ⟩ := exists_seq_of_forall_finset_exists (fun _ : ℕ => True) rel (by
    intro s _
    have h : ∀ᶠ j in atTop, ∀ i ∈ s, rel i j :=
      (eventually_all_finset s).mpr fun i _ => (eventually_gt_atTop i).and (support_eventually (hL i) hL)
    obtain ⟨j,hj⟩ := h.exists
    exact ⟨j,trivial,hj⟩)
  have hm : StrictMono φ := fun i j hij => (hφ i j hij).1
  refine ⟨fun j => L (φ j), ?_, fun i j h => (hφ i j h).2⟩
  intro j
  refine { hL (φ j) with error := fun z => ((hL (φ j)).error z).trans ?_ }
  refine mul_le_mul_of_nonneg_right ?_ (envelope_nonneg hk z)
  unfold accuracy
  exact one_div_le_one_div_of_le (by positivity) (add_le_add_left (by exact_mod_cast hm.id_le j) _)

end Ker
end LJ.Low
