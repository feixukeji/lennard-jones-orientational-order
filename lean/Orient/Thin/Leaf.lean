import Orient.Thin.Ursell
import Mathlib.MeasureTheory.Integral.Marginal

/-! Integrating a forest with arbitrary positions fixed at its roots.
Every integrated edge costs a single universal constant. -/
noncomputable section
open MeasureTheory Finset LJ LJ.Local LJ.Exp
open scoped Classical ENNReal
namespace Orient.Thin.Cluster

variable {ι : Type*} [DecidableEq ι] {A B : Finset ι} {i a : ι} {f : ι → ι} {p : Period}

def Exit (f : ι → ι) (B : Finset ι) := ∀ C ⊆ B, C.Nonempty → ∃ i ∈ C, f i ∉ C

lemma leaf (hf : Exit f B) (hb : B.Nonempty) : ∃ i ∈ B, ∀ j ∈ B, f j ≠ i := by
  by_contra! h
  have h1 : B ⊆ B.image f := fun j hj => mem_image.mpr (h j hj)
  have h2 := eq_of_subset_of_card_le h1 card_image_le
  obtain ⟨j,hj,hn⟩ := hf B (Subset.refl _) hb
  exact hn (h2.symm ▸ (mem_image_of_mem f hj : f j ∈ B.image f))

def cost := 1 + ∫ x : Plane, kd 6 x

lemma cost_one : 1 ≤ cost :=
  le_add_of_nonneg_right (integral_nonneg fun _ => (kd_pos _ _).le)

lemma cost_pos : 0 < cost := zero_lt_one.trans_le cost_one

def row (p : Period) := (volume : Measure Plane).restrict p.domain

instance (p : Period) : IsFiniteMeasure (row p) := by
  exact ⟨by rw [row,Measure.restrict_apply_univ]; exact p.bounded_domain.measure_lt_top⟩

def productLaw (p : Period) (ι : Type*) [Fintype ι] :=
  Measure.pi (fun _ : ι => row p)

instance (p : Period) (ι : Type*) [Fintype ι] : IsFiniteMeasure (productLaw p ι) := by
  unfold productLaw; infer_instance

lemma product_eq (p : Period) (ι : Type*) [Fintype ι] :
    productLaw p ι = volume.restrict (lb ι p.domain) := by
  rw [lb,volume_pi,Measure.restrict_pi_pi]; rfl

lemma row_bound (hp : 4 < p.L) (a : Plane) :
    (∫⁻ z, ENNReal.ofReal (K6 p z a) ∂row p) ≤ ENNReal.ofReal cost := by
  obtain ⟨h,hi⟩ := K6_integral hp a
  simp_rw [K6_symm p _ a]
  rw [row,← ofReal_integral_eq_lintegral_ofReal h.int (Filter.Eventually.of_forall h.nonneg)]
  exact ENNReal.ofReal_le_ofReal (hi.trans (le_add_of_nonneg_left zero_le_one))

def edgeProd (p : Period) (f : ι → ι) (B : Finset ι) (y : ι → Plane) :=
  ENNReal.ofReal (∏ i ∈ B, K6 p (y i) (y (f i)))

lemma K6_meas (p : Period) : Measurable (fun z : Plane × Plane => K6 p z.1 z.2) :=
  ((measurable_const.add (continuous_d p).measurable).pow_const (6 : ℕ)).inv

omit [DecidableEq ι] in
lemma edgeProd_meas (p : Period) (f : ι → ι) (B : Finset ι) :
    Measurable (edgeProd p f B) :=
  (measurable_fun_prod B fun i _ => (K6_meas p).comp
    ((measurable_pi_apply i).prodMk (measurable_pi_apply (f i)))).ennreal_ofReal

lemma integrate_leaf (hp : 4 < p.L) (hi : i ∈ B) (hl : ∀ j ∈ B, f j ≠ i) (y : ι → Plane) :
    (∫⁻ z, edgeProd p f B (Function.update y i z) ∂row p) ≤
      ENNReal.ofReal cost * edgeProd p f (B.erase i) y := by
  have he (z : Plane) : edgeProd p f B (Function.update y i z) =
      ENNReal.ofReal (K6 p z (y (f i))) * edgeProd p f (B.erase i) y := by
    rw [edgeProd,← mul_prod_erase _ _ hi,Function.update_self,Function.update_of_ne (hl i hi),
      ENNReal.ofReal_mul (K6_pos _ _ _).le]
    refine congrArg _ (congrArg ENNReal.ofReal (prod_congr rfl fun j hj => ?_))
    rw [Function.update_of_ne (mem_erase.mp hj).1,Function.update_of_ne (hl _ (mem_erase.mp hj).2)]
  simp_rw [he]
  rw [lintegral_mul_const' _ _ (show edgeProd _ _ _ _ ≠ ⊤ from ENNReal.ofReal_ne_top)]
  exact mul_le_mul_left (row_bound hp _) _

lemma marginal_const (p : Period) (B : Finset ι) (F : (ι → Plane) → ℝ≥0∞)
    (b : ℝ) (y : ι → Plane) :
    lmarginal (fun _ => row p) B (fun z => ENNReal.ofReal b * F z) y =
      ENNReal.ofReal b * lmarginal (fun _ => row p) B F y := by
  unfold lmarginal
  exact lintegral_const_mul' _ _ ENNReal.ofReal_ne_top

theorem integrate_edges (hp : 4 < p.L) (hf : Exit f B) (y : ι → Plane) :
    lmarginal (fun _ => row p) B (edgeProd p f B) y ≤ (ENNReal.ofReal cost)^B.card := by
  induction B using Finset.strongInductionOn with
  | _ B ih =>
    rcases B.eq_empty_or_nonempty with rfl|hb
    · simp [edgeProd]
    obtain ⟨i,hi,hl⟩ := leaf hf hb
    have h' : Exit f (B.erase i) := fun C hc => hf C (hc.trans (erase_subset _ _))
    rw [lmarginal_erase' _ (edgeProd_meas _ _ _) hi]
    refine (lmarginal_mono (fun z => integrate_leaf hp hi hl z) y).trans ?_
    rw [marginal_const,← card_erase_add_one hi,pow_succ']
    exact mul_le_mul_right (ih _ (erase_ssubset hi) h') _

variable [Fintype ι]

theorem tree_integral (hp : 4 < p.L) (a : ι) (hf : Exit f (univ.erase a)) :
    (∫⁻ y, edgeProd p f (univ.erase a) y ∂productLaw p ι) ≤
      ENNReal.ofReal (cost^(Fintype.card ι)) * volume p.domain := by
  have hc := cost_pos
  have h1 : (ENNReal.ofReal cost)^(univ.erase a).card ≤ ENNReal.ofReal (cost^(Fintype.card ι)) := by
    rw [← ENNReal.ofReal_pow hc.le]
    exact ENNReal.ofReal_le_ofReal (pow_le_pow_right₀ cost_one
      (card_erase_le.trans (le_of_eq card_univ)))
  rw [productLaw,lintegral_eq_lmarginal_univ (0 : ι → Plane),
    lmarginal_erase _ (edgeProd_meas _ _ _) (mem_univ a)]
  refine (lintegral_mono (fun z => (integrate_edges hp hf _).trans h1)).trans ?_
  rw [lintegral_const,row,Measure.restrict_apply_univ]

lemma forest_integral (hp : 4 < p.L) (a : ι) :
    (∫⁻ y, ENNReal.ofReal (forestSum (kernel6 p y) {a} (univ.erase a)) ∂productLaw p ι) ≤
      ENNReal.ofReal ((Fintype.card ι : ℝ)^(Fintype.card ι) * cost^(Fintype.card ι)) *
        volume p.domain := by
  let S := forests {a} (univ.erase a)
  have e (y : ι → Plane) : ENNReal.ofReal (forestSum (kernel6 p y) {a} (univ.erase a)) =
      ∑ f ∈ S, edgeProd p f (univ.erase a) y :=
    ENNReal.ofReal_sum_of_nonneg fun _ _ => prod_nonneg fun _ _ => (K6_pos _ _ _).le
  simp_rw [e]
  rw [lintegral_finsetSum S (f := fun f => edgeProd p f (univ.erase a))
    (fun _ _ => edgeProd_meas _ _ _)]
  refine (sum_le_sum fun f hf => tree_integral hp a (mem_forests.mp hf).exits).trans ?_
  rw [sum_const,nsmul_eq_mul,← mul_assoc,ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_pow (Nat.cast_nonneg (Fintype.card ι)),ENNReal.ofReal_natCast]
  have hcard : S.card ≤ (Fintype.card ι)^(Fintype.card ι) := by
    simpa only [Fintype.card_fun] using card_le_univ S
  exact mul_le_mul_left (mul_le_mul_left (by exact_mod_cast hcard) _) _

end Orient.Thin.Cluster
