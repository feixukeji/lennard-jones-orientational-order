import Orient.Couple.Quantile
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-! Tensorization on boxes, including the zero-dimensional box. -/
open MeasureTheory Set WithLp Filter
open scoped ENNReal
noncomputable section
namespace Orient.Couple

private abbrev Cube (n : ℕ) (a b : ℝ) : Set (Fin n → ℝ) :=
  Icc (fun _ => a) (fun _ => b)

variable {n : ℕ} {a b : ℝ}

private def cons (x : ℝ) (y : Fin n → ℝ) : Fin (n+1) → ℝ := Fin.cons x y

private lemma cons_mem {x : ℝ} {y : Fin n → ℝ} :
    cons x y ∈ Cube (n+1) a b ↔ x ∈ Icc a b ∧ y ∈ Cube n a b := by
  simp only [Cube, mem_Icc, Pi.le_def, Fin.forall_fin_succ, cons, Fin.cons_zero, Fin.cons_succ]
  tauto

private lemma cont_cons : Continuous (fun z : ℝ × (Fin n → ℝ) => cons z.1 z.2) := by
  refine continuous_pi fun i => ?_
  cases i using Fin.cases with
  | zero => simpa [cons] using (continuous_fst : Continuous (Prod.fst (α := ℝ) (β := Fin n → ℝ)))
  | succ i =>
    simp only [cons, Fin.cons_succ]
    fun_prop

private def slice (a b : ℝ) (f : (Fin (n+1) → ℝ) → ℝ) (x : ℝ) :=
  ∫ y in Cube n a b, f (cons x y)

private lemma cont_slice {f : (Fin (n+1) → ℝ) → ℝ} (hf : Continuous f) :
    Continuous (slice a b f) :=
  continuous_parametric_integral_of_continuous (f := fun x y => f (cons x y))
    (hf.comp cont_cons) isCompact_Icc

private lemma cont_at_slice {f : (Fin (n+1) → ℝ) → ℝ} (hf : Continuous f) (x : ℝ) :
    Continuous fun y => f (cons x y) :=
  (hf.comp cont_cons).comp (.prodMk_right x)

private lemma pos_slice {f : (Fin (n+1) → ℝ) → ℝ} (hab : a < b)
    (hf : Continuous f) (pf : ∀ x, 0 < f x) (x : ℝ) : 0 < slice a b f x := by
  apply (setIntegral_pos_iff_support_of_nonneg_ae
    (Eventually.of_forall fun _ => (pf _).le)
    ((cont_at_slice hf x).continuousOn.integrableOn_compact isCompact_Icc)).mpr
  rw [show Function.support (fun y => f (cons x y)) = univ from
    eq_univ_of_forall fun _ => (pf _).ne', univ_inter, Real.volume_Icc_pi]
  exact pos_iff_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr fun _ _ =>
    (ENNReal.ofReal_pos.mpr (sub_pos.mpr hab)).ne')

private lemma int_slice {f : (Fin (n+1) → ℝ) → ℝ} (hf : Continuous f) :
    (∫ z in Cube (n+1) a b, f z) = ∫ x in Icc a b, slice a b f x := by
  let e := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) => ℝ) 0).symm
  have he : MeasurePreserving e :=
    (volume_preserving_piFinSuccAbove (fun _ : Fin (n+1) => ℝ) 0).symm _
  have hpre : e ⁻¹' Cube (n+1) a b = Icc a b ×ˢ Cube n a b :=
    ((Fin.insertNthOrderIso (fun _ => ℝ) 0).preimage_Icc _ _).trans (Icc_prod_eq _ _)
  rw [← he.setIntegral_preimage_emb e.measurableEmbedding, hpre, Measure.volume_eq_prod,
    setIntegral_prod]
  · simp only [slice, e, MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv,
      Equiv.coe_fn_mk, Fin.insertNth_zero, cast_eq, cons]
  · have hi := hf.continuousOn.integrableOn_compact
      (show IsCompact (Cube (n+1) a b) from isCompact_Icc) (μ := volume)
    rwa [← he.integrableOn_comp_preimage e.measurableEmbedding, hpre, Measure.volume_eq_prod] at hi

private theorem prekopa_cube (hab : a < b) {f g h : (Fin n → ℝ) → ℝ}
    (hf : Continuous f) (hg : Continuous g) (hh : Continuous h)
    (pf : ∀ x, 0 < f x) (pg : ∀ x, 0 < g x)
    (hle : ∀ x ∈ Cube n a b, ∀ y ∈ Cube n a b,
      f x * g y ≤ h ((2 : ℝ)⁻¹ • (x+y)) ^ 2) :
    (∫ x in Cube n a b, f x) * (∫ x in Cube n a b, g x) ≤
      (∫ x in Cube n a b, h x) ^ 2 := by
  induction n with
  | zero =>
    have hm : (0 : Fin 0 → ℝ) ∈ Cube 0 a b :=
      ⟨fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩
    classical
    rw [Measure.volume_pi_eq_dirac 0, restrict_dirac, ite_eq_left hm]
    simpa using hle 0 hm 0 hm
  | succ n ih =>
    rw [int_slice hf, int_slice hg, int_slice hh]
    apply prekopa_line hab (cont_slice hf) (cont_slice hg) (cont_slice hh)
      (pos_slice hab hf pf) (pos_slice hab hg pg)
    intro x hx y hy
    apply ih (cont_at_slice hf x) (cont_at_slice hg y) (cont_at_slice hh ((x+y)/2))
      (fun _ => pf _) (fun _ => pg _)
    intro u hu v hv
    have he : cons ((x+y)/2) ((2:ℝ)⁻¹ • (u+v)) =
        (2:ℝ)⁻¹ • (cons x u + cons y v) := by
      funext i
      cases i using Fin.cases <;> simp [cons, div_eq_inv_mul, mul_add]
    rw [he]
    exact hle _ (cons_mem.mpr ⟨hx, hu⟩) _ (cons_mem.mpr ⟨hy, hv⟩)

def box (n : ℕ) (r : ℝ) : Set (Vec n) := ofLp ⁻¹' Cube n (-r) r

lemma compact_box (n : ℕ) (r : ℝ) : IsCompact (box n r) := by
  have h : box n r = toLp 2 '' Cube n (-r) r := by
    ext x
    exact ⟨fun hx => ⟨ofLp x, hx, rfl⟩, by rintro ⟨y, hy, rfl⟩; exact hy⟩
  rw [h]
  exact isCompact_Icc.image (by fun_prop)

theorem prekopa_box {r : ℝ} (hr : 0 < r) {f g h : Vec n → ℝ}
    (hf : Continuous f) (hg : Continuous g) (hh : Continuous h)
    (pf : ∀ x, 0 < f x) (pg : ∀ x, 0 < g x)
    (hle : ∀ x ∈ box n r, ∀ y ∈ box n r,
      f x * g y ≤ h ((2 : ℝ)⁻¹ • (x+y)) ^ 2) :
    (∫ x in box n r, f x) * (∫ x in box n r, g x) ≤
      (∫ x in box n r, h x) ^ 2 := by
  have he := (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin n)).symm
  rw [← he.setIntegral_preimage_emb (MeasurableEquiv.measurableEmbedding _),
    ← he.setIntegral_preimage_emb (MeasurableEquiv.measurableEmbedding _) g,
    ← he.setIntegral_preimage_emb (MeasurableEquiv.measurableEmbedding _) h]
  exact prekopa_cube (n := n) (neg_lt_self hr) (f := fun x => f (toLp 2 x))
    (g := fun x => g (toLp 2 x)) (h := fun x => h (toLp 2 x))
    (by fun_prop) (by fun_prop) (by fun_prop) (fun _ => pf _) (fun _ => pg _)
    (fun x hx y hy => hle (toLp 2 x) hx (toLp 2 y) hy)

end Orient.Couple
