import LJLow.Gauss
import LJLow.Linalg
import LJLow.Cint

/-!
# Gaussian integrals with boundary displacements

Let `T ≥ 0` be a quadratic form in the displacements of finitely many particles, and suppose that `T` is
at least `P₀ > 0` on the displacements which vanish outside a set `s` of particles. Then the integral of
`e^{-tT/2}` over small displacements is at most the Gaussian integral of `P₀`: for every fixed value of
the other displacements one completes the square.
-/

open MeasureTheory Set Filter Topology Matrix
open scoped ENNReal

namespace LJ.Low

open LJ

section
variable {κ : Type} [Fintype κ]

/-- Coordinates of a displacement field. -/
def co (y : κ → Plane) : κ × Fin 2 → ℝ := fun p => y p.1 p.2

omit [Fintype κ] in
lemma continuous_co : Continuous (co : (κ → Plane) → κ × Fin 2 → ℝ) :=
  continuous_pi fun p => (continuous_coord p.2).comp (continuous_apply p.1)

/-- The coordinates preserve the volume. -/
lemma co_mp : MeasurePreserving (co : (κ → Plane) → κ × Fin 2 → ℝ) := by
  refine ⟨continuous_co.measurable, ?_⟩
  refine (Measure.pi_eq fun s hs => ?_).symm
  rw [Measure.map_apply continuous_co.measurable (MeasurableSet.univ_pi hs)]
  have h1 : (co : (κ → Plane) → κ × Fin 2 → ℝ) ⁻¹' (univ.pi s) =
      univ.pi fun i => (WithLp.ofLp : Plane → Fin 2 → ℝ) ⁻¹' (univ.pi fun j => s (i, j)) := by
    ext y
    simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, true_implies, co, Prod.forall]
  rw [h1, volume_pi_pi, Fintype.prod_prod_type]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [(PiLp.volume_preserving_ofLp (Fin 2)).measure_preimage
    (MeasurableSet.univ_pi fun j => hs (i, j)).nullMeasurableSet, volume_pi_pi]

end

/-- Completing the square. -/
lemma shift_form {N : Type*} [Fintype N] [DecidableEq N] {P : Matrix N N ℝ} (hP : P.PosDef) (l : N → ℝ) (d : ℝ)
    (h : ∀ u : N → ℝ, 0 ≤ u ⬝ᵥ P *ᵥ u + 2 * (u ⬝ᵥ l) + d) :
    ∃ c : N → ℝ, ∀ u : N → ℝ, (u - c) ⬝ᵥ P *ᵥ (u - c) ≤ u ⬝ᵥ P *ᵥ u + 2 * (u ⬝ᵥ l) + d := by
  have hdet : IsUnit P.det := isUnit_iff_ne_zero.mpr hP.det_pos.ne'
  set c : N → ℝ := -(P⁻¹ *ᵥ l) with hc
  have h1 : P *ᵥ c = -l := by
    rw [hc, mulVec_neg, mulVec_mulVec, mul_nonsing_inv _ hdet, one_mulVec]
  have hs : ∀ u : N → ℝ, c ⬝ᵥ P *ᵥ u = u ⬝ᵥ P *ᵥ c := fun u => by
    rw [dotProduct_mulVec, ← mulVec_transpose, PosDef_symm hP, dotProduct_comm]
  refine ⟨c, fun u => ?_⟩
  have h2 := h c
  have h3 : (u - c) ⬝ᵥ P *ᵥ (u - c) = u ⬝ᵥ P *ᵥ u - 2 * (u ⬝ᵥ P *ᵥ c) + c ⬝ᵥ P *ᵥ c := by
    rw [mulVec_sub, sub_dotProduct, dotProduct_sub, dotProduct_sub, hs u]; ring
  rw [h1, dotProduct_neg] at h2
  rw [h3, h1, dotProduct_neg, dotProduct_neg]
  linarith

section
variable {κ : Type} [Fintype κ] [DecidableEq κ] (s : κ → Prop) [DecidablePred s]

/-- Extension by zero. -/
def ex (u : {i // s i} × Fin 2 → ℝ) : κ × Fin 2 → ℝ := fun p => if h : s p.1 then u (⟨p.1, h⟩, p.2) else 0

/-- Extension by zero from the complement. -/
def ex' (w : {i // ¬ s i} × Fin 2 → ℝ) : κ × Fin 2 → ℝ := fun p => if h : s p.1 then 0 else w (⟨p.1, h⟩, p.2)

omit [DecidableEq κ] in
lemma ex_dot (u : {i // s i} × Fin 2 → ℝ) (v : κ × Fin 2 → ℝ) :
    ex s u ⬝ᵥ v = u ⬝ᵥ fun q => v (q.1.1, q.2) := by
  simp only [dotProduct]
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type, ← Fintype.sum_subtype_add_sum_subtype s]
  have h1 : ∑ i : {x // ¬ s x}, ∑ j, ex s u (i.1, j) * v (i.1, j) = 0 :=
    Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => by
      unfold ex; rw [dite_eq_right i.2, zero_mul]
  rw [h1, add_zero]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  unfold ex; rw [dite_eq_left i.2]

omit [Fintype κ] [DecidableEq κ] in
lemma ex_sub (u v : {i // s i} × Fin 2 → ℝ) : ex s (u - v) = ex s u - ex s v := by
  funext p
  unfold ex
  rw [Pi.sub_apply]
  split_ifs <;> simp

/-- The integral over small displacements. -/
theorem gauss_box {T : Matrix (κ × Fin 2) (κ × Fin 2) ℝ} (hs : Tᵀ = T) (h0 : ∀ y : κ × Fin 2 → ℝ, 0 ≤ y ⬝ᵥ T *ᵥ y)
    {P₀ : Matrix ({i // s i} × Fin 2) ({i // s i} × Fin 2) ℝ} (hP₀ : P₀.PosDef)
    (hle : ∀ u : {i // s i} × Fin 2 → ℝ, u ⬝ᵥ P₀ *ᵥ u ≤ ex s u ⬝ᵥ T *ᵥ ex s u) {t : ℝ} (ht : 0 < t)
    {D : Set Plane} (hD : MeasurableSet D) (hD1 : volume D ≤ 1) :
    ∫⁻ y in {y : κ → Plane | ∀ i, y i ∈ D}, ENNReal.ofReal (Real.exp (-(t / 2) * (co y ⬝ᵥ T *ᵥ co y))) ≤
      ENNReal.ofReal (Real.sqrt (2 * Real.pi / t) ^ (2 * Fintype.card {i // s i}) / Real.sqrt P₀.det) := by
  -- the quadratic form on the block
  set P : Matrix ({i // s i} × Fin 2) ({i // s i} × Fin 2) ℝ := fun p q => T (p.1.1, p.2) (q.1.1, q.2) with hPd
  have hmv : ∀ (v : κ × Fin 2 → ℝ) (w : {i // s i} × Fin 2 → ℝ), v ⬝ᵥ T *ᵥ ex s w = ex s w ⬝ᵥ T *ᵥ v := fun v w => by
    rw [dotProduct_mulVec, ← mulVec_transpose, hs, dotProduct_comm]
  have hPu : ∀ u, u ⬝ᵥ P *ᵥ u = ex s u ⬝ᵥ T *ᵥ ex s u := fun u => by
    rw [ex_dot]
    congr 1
    funext p
    change ∑ q, T (p.1.1, p.2) (q.1.1, q.2) * u q = ∑ q, T (p.1.1, p.2) q * ex s u q
    have := ex_dot s u fun q => T (p.1.1, p.2) q
    simp only [dotProduct] at this
    rw [Finset.sum_congr rfl fun q _ => mul_comm _ _, ← this]
    exact Finset.sum_congr rfl fun q _ => mul_comm _ _
  have hP : P.PosDef := by
    refine posDef_of ?_ fun x hx => ?_
    · ext p q; exact congrFun (congrFun hs _) _
    · rw [hPu]; exact lt_of_lt_of_le (PosDef_pos hP₀ hx) (hle x)
  -- completing the square
  have hcs : ∀ W : κ × Fin 2 → ℝ, ∃ c : {i // s i} × Fin 2 → ℝ, ∀ u : {i // s i} × Fin 2 → ℝ,
      (u - c) ⬝ᵥ P₀ *ᵥ (u - c) ≤ (ex s u + W) ⬝ᵥ T *ᵥ (ex s u + W) := fun W => by
    have he : ∀ u, (ex s u + W) ⬝ᵥ T *ᵥ (ex s u + W) =
        u ⬝ᵥ P *ᵥ u + 2 * (u ⬝ᵥ fun q => (T *ᵥ W) (q.1.1, q.2)) + W ⬝ᵥ T *ᵥ W := fun u => by
      rw [mulVec_add, dotProduct_add, add_dotProduct, add_dotProduct, hmv W u, hPu, ← ex_dot]; ring
    obtain ⟨c, hc⟩ := shift_form hP (fun q => (T *ᵥ W) (q.1.1, q.2)) (W ⬝ᵥ T *ᵥ W) fun u => by
      rw [← he]; exact h0 _
    refine ⟨c, fun u => ?_⟩
    rw [he]
    refine le_trans ?_ (hc u)
    rw [hPu]; exact hle _
  -- the Gaussian integral
  have hint : Integrable fun v : {i // s i} × Fin 2 → ℝ => Real.exp (-(t / 2) * (v ⬝ᵥ P₀ *ᵥ v)) := by
    refine (gauss_integrable (hP₀.smul ht)).congr (Eventually.of_forall fun x => ?_)
    dsimp only
    rw [smul_mulVec, dotProduct_smul, smul_eq_mul]; congr 1; ring
  have hG : ∀ c : {i // s i} × Fin 2 → ℝ, ∫⁻ u : {i // s i} → Plane,
      ENNReal.ofReal (Real.exp (-(t / 2) * ((co u - c) ⬝ᵥ P₀ *ᵥ (co u - c)))) =
        ENNReal.ofReal (Real.sqrt (2 * Real.pi / t) ^ (2 * Fintype.card {i // s i}) / Real.sqrt P₀.det) := fun c => by
    have hcont : Continuous fun v : {i // s i} × Fin 2 → ℝ =>
        ENNReal.ofReal (Real.exp (-(t / 2) * (v ⬝ᵥ P₀ *ᵥ v))) := by
      refine ENNReal.continuous_ofReal.comp (Real.continuous_exp.comp (continuous_const.mul ?_))
      exact continuous_id.dotProduct (continuous_const.matrix_mulVec continuous_id)
    have h1 := (co_mp (κ := {i // s i})).lintegral_comp (f := fun v =>
      ENNReal.ofReal (Real.exp (-(t / 2) * ((v - c) ⬝ᵥ P₀ *ᵥ (v - c)))))
      (hcont.comp (continuous_id.sub continuous_const)).measurable
    refine h1.trans ?_
    rw [lintegral_sub_right_eq_self (fun v : {i // s i} × Fin 2 → ℝ =>
      ENNReal.ofReal (Real.exp (-(t / 2) * (v ⬝ᵥ P₀ *ᵥ v)))) c,
      ← ofReal_integral_eq_lintegral_ofReal hint (Eventually.of_forall fun v => (Real.exp_pos _).le),
      gauss_integral_smul hP₀ ht, Fintype.card_prod, Fintype.card_fin, mul_comm (Fintype.card {i // s i}) 2]
  -- splitting of the displacements
  set f : (κ → Plane) → ℝ≥0∞ := fun y => ENNReal.ofReal (Real.exp (-(t / 2) * (co y ⬝ᵥ T *ᵥ co y))) with hf
  have hfc : Continuous f := by
    refine ENNReal.continuous_ofReal.comp (Real.continuous_exp.comp (continuous_const.mul ?_))
    exact continuous_co.dotProduct (continuous_const.matrix_mulVec continuous_co)
  set e := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : κ => Plane) s with he
  have hmp := (volume_preserving_piEquivPiSubtypeProd (fun _ : κ => Plane) s).symm
  have h1 := hmp.setLIntegral_comp_preimage_emb e.symm.measurableEmbedding f {y : κ → Plane | ∀ i, y i ∈ D}
  rw [← h1]
  have hsv : ∀ (z : ({i // s i} → Plane) × ({i // ¬ s i} → Plane)) (i : κ),
      e.symm z i = if h : s i then z.1 ⟨i, h⟩ else z.2 ⟨i, h⟩ := fun z i => rfl
  have hset : e.symm ⁻¹' {y : κ → Plane | ∀ i, y i ∈ D} =
      {u : {i // s i} → Plane | ∀ i, u i ∈ D} ×ˢ {w : {i // ¬ s i} → Plane | ∀ i, w i ∈ D} := by
    ext z
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_prod]
    constructor
    · intro h
      refine ⟨fun i => ?_, fun i => ?_⟩
      · have := h i.1; rwa [hsv, dite_eq_left i.2] at this
      · have := h i.1; rwa [hsv, dite_eq_right i.2] at this
    · intro h i
      rw [hsv]
      split_ifs with hi
      · exact h.1 _
      · exact h.2 _
  rw [hset, Measure.volume_eq_prod, setLIntegral_prod_symm (fun z => f (e.symm z))
    ((hfc.measurable.comp e.symm.measurable).aemeasurable)]
  have hin : ∀ w : {i // ¬ s i} → Plane, ∫⁻ u in {u : {i // s i} → Plane | ∀ i, u i ∈ D}, f (e.symm (u, w)) ≤
      ENNReal.ofReal (Real.sqrt (2 * Real.pi / t) ^ (2 * Fintype.card {i // s i}) / Real.sqrt P₀.det) := fun w => by
    obtain ⟨c, hc⟩ := hcs (ex' s (co w))
    rw [← hG c]
    refine (setLIntegral_le_lintegral _ _).trans (lintegral_mono fun u => ?_)
    refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_)
    have hco : co (e.symm (u, w)) = ex s (co u) + ex' s (co w) := by
      funext p
      unfold co
      rw [hsv, Pi.add_apply]
      unfold ex ex'
      split_ifs with h
      · rw [add_zero]
      · rw [zero_add]
    rw [hco]
    have := hc (co u)
    have h2 := mul_le_mul_of_nonneg_left this (by positivity : 0 ≤ t / 2)
    linarith
  refine (lintegral_mono hin).trans ?_
  rw [lintegral_const, Measure.restrict_apply_univ, volume_pi_const]
  exact mul_le_of_le_one_right' (pow_le_one' hD1 _)

end

end LJ.Low
