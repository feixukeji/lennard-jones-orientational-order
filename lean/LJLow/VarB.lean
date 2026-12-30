import LJLow.SliceI
import LJLow.Therm

/-!
# A lower bound for the variance of the energy

The inequality for one slice is integrated over the fixed particles and summed over all labels.
-/

open MeasureTheory Set Filter Topology

set_option linter.unusedSectionVars false

namespace LJ.Low

open LJ LowStatement

/-! ### Sums over the labels -/

section
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {ρ : ℝ}

/-- The labels as a function of the particle. -/
def unc (Q : ι × Fin 2 → ℤ) : ι → Fin 2 → ℤ := fun i a => Q (i, a)

lemma cc_unc (Q : ι × Fin 2 → ℤ) (x : ι → Plane) (k : ι × Fin 2) : cc ρ (unc Q) x k = x k.1 k.2 / ρ - Q k := rfl

lemma sum_bump (F : Finset ℤ) {x : ι → Plane} (hF : ∀ (k : ι × Fin 2) (z : ℤ), |x k.1 k.2 / ρ - z| < 1 → z ∈ F) :
    ∑ Q ∈ Fintype.piFinset fun _ : ι × Fin 2 => F, bump ρ (unc Q) x = 1 := by
  have h := Finset.prod_univ_sum (t := fun _ : ι × Fin 2 => F) (f := fun k z => qc (x k.1 k.2 / ρ - z) ^ 2)
  unfold bump
  simp_rw [cc_unc]
  rw [← h]
  exact Finset.prod_eq_one fun k _ => sum_qq F _ (hF k)

open Classical in
/-- The indicator function of `(-1, 1)`. -/
noncomputable def ind1 (z : ℝ) : ℝ := if |z| < 1 then 1 else 0

lemma bad_eq (P : ι → Fin 2 → ℤ) (x : ι → Plane) : bad ρ P x =
    ∑ k, ∏ l, if l = k then ind1 (cc ρ P x l) else qc (cc ρ P x l) ^ 2 := by
  unfold bad
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ k), ite_eq_left rfl]
  have : ∏ l ∈ Finset.univ.erase k, (if l = k then ind1 (cc ρ P x l) else qc (cc ρ P x l) ^ 2) =
      ∏ l ∈ Finset.univ.erase k, qc (cc ρ P x l) ^ 2 :=
    Finset.prod_congr rfl fun l hl => ite_eq_right (Finset.ne_of_mem_erase hl)
  rw [this]
  unfold ind1
  split_ifs <;> simp

lemma sum_bad (F : Finset ℤ) {x : ι → Plane} (hF : ∀ (k : ι × Fin 2) (z : ℤ), |x k.1 k.2 / ρ - z| < 1 → z ∈ F) :
    ∑ Q ∈ Fintype.piFinset fun _ : ι × Fin 2 => F, bad ρ (unc Q) x ≤ 6 * Fintype.card ι := by
  classical
  simp_rw [bad_eq, cc_unc]
  rw [Finset.sum_comm]
  refine (Finset.sum_le_card_nsmul _ _ 3 fun k _ => ?_).trans (le_of_eq ?_)
  · have h := Finset.prod_univ_sum (t := fun _ : ι × Fin 2 => F)
      (f := fun l z => if l = k then ind1 (x l.1 l.2 / ρ - (z : ℤ)) else qc (x l.1 l.2 / ρ - z) ^ 2)
    rw [← h, ← Finset.mul_prod_erase _ _ (Finset.mem_univ k)]
    have h1 : ∏ l ∈ Finset.univ.erase k, ∑ z ∈ F, (if l = k then ind1 (x l.1 l.2 / ρ - (z : ℤ)) else
        qc (x l.1 l.2 / ρ - z) ^ 2) = 1 := Finset.prod_eq_one fun l hl => by
      simp_rw [ite_eq_right (Finset.ne_of_mem_erase hl)]
      exact sum_qq F _ (hF l)
    rw [h1, mul_one]
    simp only [ite_true]
    unfold ind1
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, mul_one]
    refine le_trans ?_ (card_near F (x k.1 k.2 / ρ))
    exact_mod_cast Finset.card_le_card fun z hz => by
      rw [Finset.mem_filter] at hz ⊢; exact ⟨hz.1, hz.2.le⟩
  · rw [Finset.card_univ, Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul]; push_cast; ring

end

/-! ### Splitting the particles into two groups -/

section
variable {N : ℕ}

/-- The configuration with the particles `u` in `s` and `y` outside `s`. -/
noncomputable def glue (s : Finset (Fin N)) (u : s → Plane) (y : {i // i ∉ s} → Plane) : Fin N → Plane :=
  (MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Fin N => Plane) (· ∈ s)).symm (u, y)

lemma glue_mem {s : Finset (Fin N)} (u : s → Plane) (y : {i // i ∉ s} → Plane) (i : s) : glue s u y i = u i := by
  unfold glue
  change (if h : i.1 ∈ s then u ⟨i.1, h⟩ else y ⟨i.1, h⟩) = u i
  rw [dite_eq_left i.2]

lemma glue_not {s : Finset (Fin N)} (u : s → Plane) (y : {i // i ∉ s} → Plane) (i : {i // i ∉ s}) : glue s u y i = y i := by
  unfold glue
  change (if h : i.1 ∈ s then u ⟨i.1, h⟩ else y ⟨i.1, h⟩) = y i
  rw [dite_eq_right i.2]

lemma measurable_glue (s : Finset (Fin N)) (y : {i // i ∉ s} → Plane) : Measurable fun u => glue s u y :=
  (MeasurableEquiv.measurable _).comp measurable_prodMk_right

lemma integral_glue (s : Finset (Fin N)) {f : (Fin N → Plane) → ℝ} (hf : Integrable f) :
    ∫ x, f x = ∫ y, ∫ u, f (glue s u y) := by
  have h := (volume_preserving_piEquivPiSubtypeProd (fun _ : Fin N => Plane) (· ∈ s)).symm
  have h1 := h.integral_comp' f
  have h2 := (h.integrable_comp_emb (MeasurableEquiv.measurableEmbedding _)).mpr hf
  rw [Measure.volume_eq_prod] at h2
  rw [← h1, Measure.volume_eq_prod]
  have h3 := integral_prod_symm _ h2
  simp only [Function.comp_apply] at h3
  unfold glue
  convert h3

lemma prod_two (s : Finset (Fin N)) (f : Fin N × Fin 2 → ℝ) :
    ∏ k, f k = (∏ k : s × Fin 2, f (k.1.1, k.2)) * ∏ k : {i // i ∉ s} × Fin 2, f (k.1.1, k.2) := by
  rw [Fintype.prod_prod_type, Fintype.prod_prod_type, Fintype.prod_prod_type]
  convert (Fintype.prod_subtype_mul_prod_subtype (· ∈ s) fun i => ∏ a, f (i, a)).symm

lemma sum_two (s : Finset (Fin N)) (f : Fin N × Fin 2 → ℝ) :
    ∑ k, f k = (∑ k : s × Fin 2, f (k.1.1, k.2)) + ∑ k : {i // i ∉ s} × Fin 2, f (k.1.1, k.2) := by
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type, Fintype.sum_prod_type]
  convert (Fintype.sum_subtype_add_sum_subtype (· ∈ s) fun i => ∑ a, f (i, a)).symm

variable {ρ : ℝ} {s : Finset (Fin N)} (Q : Fin N × Fin 2 → ℤ)

/-- The labels of the particles in `s`. -/
def labs (s : Finset (Fin N)) (Q : Fin N × Fin 2 → ℤ) : s → Fin 2 → ℤ := fun i a => Q (i.1, a)

/-- The labels of the particles outside `s`. -/
def labn (s : Finset (Fin N)) (Q : Fin N × Fin 2 → ℤ) : {i // i ∉ s} → Fin 2 → ℤ := fun i a => Q (i.1, a)

lemma cc_glue_mem (u : s → Plane) (y : {i // i ∉ s} → Plane) (k : s × Fin 2) :
    cc ρ (unc Q) (glue s u y) (k.1.1, k.2) = cc ρ (labs s Q) u k := by
  unfold cc; simp only [glue_mem]; rfl

lemma cc_glue_not (u : s → Plane) (y : {i // i ∉ s} → Plane) (k : {i // i ∉ s} × Fin 2) :
    cc ρ (unc Q) (glue s u y) (k.1.1, k.2) = cc ρ (labn s Q) y k := by
  unfold cc; simp only [glue_not]; rfl

lemma bump_glue (u : s → Plane) (y : {i // i ∉ s} → Plane) :
    bump ρ (unc Q) (glue s u y) = bump ρ (labs s Q) u * bump ρ (labn s Q) y := by
  unfold bump
  rw [prod_two s]
  simp_rw [cc_glue_mem, cc_glue_not]

lemma bad_glue (u : s → Plane) (y : {i // i ∉ s} → Plane) :
    bad ρ (labs s Q) u * bump ρ (labn s Q) y ≤ bad ρ (unc Q) (glue s u y) := by
  classical
  rw [bad_eq, bad_eq, sum_two s, Finset.sum_mul]
  refine le_trans (Finset.sum_le_sum fun k _ => ?_) (le_add_of_nonneg_right (Finset.sum_nonneg fun k _ =>
    Finset.prod_nonneg fun l _ => ?_))
  · rw [prod_two s]
    refine le_of_eq (congrArg₂ (· * ·) (Finset.prod_congr rfl fun l _ => ?_) (Finset.prod_congr rfl fun l _ => ?_))
    · rw [cc_glue_mem]
      by_cases h : l = k
      · subst h; simp only [ite_true]
      · have h2 : ¬ ((l.1.1, l.2) = (k.1.1, k.2)) := fun h2 =>
          h (Prod.ext (Subtype.ext (congrArg (fun z : Fin N × Fin 2 => z.1) h2)) (congrArg (fun z : Fin N × Fin 2 => z.2) h2))
        rw [ite_eq_right h, ite_eq_right h2]
    · rw [cc_glue_not, ite_eq_right fun h2 => l.1.2 (by have := congrArg Prod.fst h2; simp only at this; rw [this]; exact k.1.2)]
  · unfold ind1; split_ifs <;> first | exact zero_le_one | exact le_rfl | exact sq_nonneg _

end

/-! ### The inequality for given labels -/

/-- The hypotheses for the variance bound.  `R Q` are the particles which are moved if the labels are `Q`. -/
structure VarHyp {N : ℕ} (Λ : Set Plane) (U : (Fin N → Plane) → ℝ) (c ρ K₃ CS G : ℝ) (F : Finset ℤ)
    (R : (Fin N × Fin 2 → ℤ) → Finset (Fin N)) : Prop where
  lab : ∀ z ∈ Λ, ∀ (a : Fin 2) (k : ℤ), |z a / ρ - k| < 1 → k ∈ F
  cell : ∀ Q, ∀ i ∈ R Q, ∀ z : Plane, (∀ a, |z a / ρ - Q (i, a)| < 1) → z ∈ Λ
  sl : ∀ Q, ∀ᵐ y : {i // i ∉ R Q} → Plane, (∀ i, y i ∈ Λ) → KU ρ (labn (R Q) Q) y →
    SliceHyp ρ K₃ CS G (labs (R Q) Q) (fun u => U (glue (R Q) u y)) (fun u => U (glue (R Q) u y) - c)

section
variable {N : ℕ} {Λ : Set Plane} {U : (Fin N → Plane) → ℝ} {c ρ K₃ CS G : ℝ} {F : Finset ℤ}
  {R : (Fin N × Fin 2 → ℤ) → Finset (Fin N)}

lemma int_mul (E : Ens Λ U c) {g h : (Fin N → Plane) → ℝ} (hg : Measurable g) {M : ℝ} (hM : ∀ x, |g x| ≤ M)
    (hh : IntegrableOn h (confs Λ N)) : IntegrableOn (fun x => g x * h x) (confs Λ N) :=
  Integrable.bdd_mul hh hg.aestronglyMeasurable (ae_of_all _ fun x => by rw [Real.norm_eq_abs]; exact hM x)

lemma label_ineq (E : Ens Λ U c) (H : VarHyp Λ U c ρ K₃ CS G F R) {t : ℝ} (hρ : 0 < ρ) (ht : 0 < t) (hG : 0 ≤ G) (hK : 0 ≤ K₃)
    (hCS : 0 ≤ CS) {ε p q : ℝ} (h : PQ ε p q) (h4 : ε ≤ 1 / 4) (hεG : t * ε ^ 2 * G ≤ 1) (hcard : ε ^ 2 * N / 2 ≤ 1)
    {α κ : ℝ} (hα : 0 < α) (hκ : 0 < κ) (Q : Fin N × Fin 2 → ℤ) :
    (1 + ε ^ 2 * (R Q).card / 2) * (∫ x in confs Λ N, bump ρ (unc Q) x * Real.exp (-t * U x)) ≤
      α / 2 * (∫ x in confs Λ N, bump ρ (unc Q) x * Real.exp (-(t * p ^ 2) * U x)) +
        α⁻¹ / 2 * (∫ x in confs Λ N, bump ρ (unc Q) x * Real.exp (-(t * q ^ 2) * U x)) +
        ε ^ 2 * ((4 * t * K₃ + 2400 / (κ * ρ ^ 2)) * CS) * (∫ x in confs Λ N, bump ρ (unc Q) x * ((U x - c) * Real.exp (-t * U x))) +
        (1200 * ε ^ 2 * κ + 96000 * ε ^ 4) * (∫ x in confs Λ N, bad ρ (unc Q) x * Real.exp (-t * U x)) := by
  have hε := h.e0
  have tp : 0 ≤ t * p ^ 2 := by positivity
  have tq : 0 ≤ t * q ^ 2 := by positivity
  have mb : Measurable (bump ρ (unc Q) : (Fin N → Plane) → ℝ) := continuous_bump.measurable
  have bb : ∀ x : Fin N → Plane, |bump ρ (unc Q) x| ≤ 1 := fun x => by rw [abs_of_nonneg (bump_nonneg x)]; exact bump_le_one x
  have i1 := int_mul E mb bb (E.integrable_exp ht.le)
  have i2 := int_mul E mb bb (E.integrable_exp tp)
  have i3 := int_mul E mb bb (E.integrable_exp tq)
  have i4 := int_mul E mb bb (by simpa only [pow_one] using E.integrable_pow ht 1)
  have i5 := int_mul E (measurable_bad (ρ := ρ) (P := unc Q)) (M := 2 * N) (fun x => by
    rw [abs_of_nonneg (bad_nonneg x)]; have := bad_le (ρ := ρ) (P := unc Q) x; rwa [Fintype.card_fin] at this) (E.integrable_exp ht.le)
  obtain ⟨a1, ha1⟩ : ∃ a1, a1 = ε ^ 2 * ((4 * t * K₃ + 2400 / (κ * ρ ^ 2)) * CS) := ⟨_, rfl⟩
  obtain ⟨a2, ha2⟩ : ∃ a2, a2 = 1200 * ε ^ 2 * κ + 96000 * ε ^ 4 := ⟨_, rfl⟩
  obtain ⟨a3, ha3⟩ : ∃ a3, a3 = 1 + ε ^ 2 * (R Q).card / 2 := ⟨_, rfl⟩
  have ha2' : 0 ≤ a2 := by rw [ha2]; positivity
  rw [← ha1, ← ha2, ← ha3]
  -- one function
  obtain ⟨f, hf⟩ : ∃ f : (Fin N → Plane) → ℝ, f = fun x => α / 2 * (bump ρ (unc Q) x * Real.exp (-(t * p ^ 2) * U x)) +
      α⁻¹ / 2 * (bump ρ (unc Q) x * Real.exp (-(t * q ^ 2) * U x)) + a1 * (bump ρ (unc Q) x * ((U x - c) * Real.exp (-t * U x))) +
      a2 * (bad ρ (unc Q) x * Real.exp (-t * U x)) - a3 * (bump ρ (unc Q) x * Real.exp (-t * U x)) := ⟨_, rfl⟩
  have if1 : IntegrableOn f (confs Λ N) := by
    rw [hf]
    exact ((((i2.const_mul _).fun_add (i3.const_mul _)).fun_add (i4.const_mul _)).fun_add (i5.const_mul _)).sub' (i1.const_mul _)
  have key : 0 ≤ ∫ x in confs Λ N, f x := by
    rw [← integral_indicator E.measBox, integral_glue (R Q) (if1.integrable_indicator E.measBox)]
    refine integral_nonneg_of_ae ?_
    filter_upwards [H.sl Q] with y hy
    by_cases hint : Integrable fun u => (confs Λ N).indicator f (glue (R Q) u y)
    swap
    · rw [Pi.zero_apply, integral_undef hint]
    -- the easy case
    by_cases hyL : (∀ i, y i ∈ Λ) ∧ KU ρ (labn (R Q) Q) y
    swap
    · refine integral_nonneg fun u => ?_
      by_cases hx : glue (R Q) u y ∈ confs Λ N
      · rw [Pi.zero_apply, indicator_of_mem hx, hf]
        have hy1 : ∀ i, y i ∈ Λ := fun i => by have := hx i.1; rwa [glue_not] at this
        have hy2 : bump ρ (labn (R Q) Q) y = 0 := bump_zero fun hk => hyL ⟨hy1, hk⟩
        simp only [bump_glue, hy2, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
        exact mul_nonneg ha2' (mul_nonneg (bad_nonneg _) (Real.exp_pos _).le)
      · rw [indicator_of_notMem hx]; exact le_rfl
    have S := hy hyL.1 hyL.2
    have hcard' : ε ^ 2 * Fintype.card (R Q) / 2 ≤ 1 := by
      have h1 : (Fintype.card (R Q) : ℝ) ≤ N := by
        rw [Fintype.card_coe]
        exact_mod_cast (Finset.card_le_univ (R Q)).trans (le_of_eq (Fintype.card_fin N))
      have := mul_le_mul_of_nonneg_left h1 (sq_nonneg ε)
      linarith
    have sl := slice hρ ht hG hK hCS S h h4 hεG hcard' hα hκ
    rw [Fintype.card_coe, ← ha1, ← ha2, ← ha3] at sl
    obtain ⟨MD, hMD⟩ := S.bD
    have j1 := int_bump' (P := labs (R Q) Q) hρ S.mΦ S.bΦ (-t)
    have j2 := int_bump' (P := labs (R Q) Q) hρ S.mΦ S.bΦ (-(t * p ^ 2))
    have j3 := int_bump' (P := labs (R Q) Q) hρ S.mΦ S.bΦ (-(t * q ^ 2))
    have j4 := int_bump (P := labs (R Q) Q) hρ S.mΦ S.bΦ (-t) S.mD (M := MD) fun u hu => by
      rw [abs_of_nonneg (S.D0 u hu)]; exact hMD u hu
    have j5 := int_bad (P := labs (R Q) Q) hρ S.mΦ S.bΦ (-t)
    obtain ⟨g, hg⟩ : ∃ g : (R Q → Plane) → ℝ, g = fun u => α / 2 * (bump ρ (labs (R Q) Q) u * Real.exp (-(t * p ^ 2) * U (glue (R Q) u y))) +
        α⁻¹ / 2 * (bump ρ (labs (R Q) Q) u * Real.exp (-(t * q ^ 2) * U (glue (R Q) u y))) +
        a1 * (bump ρ (labs (R Q) Q) u * Real.exp (-t * U (glue (R Q) u y)) * (U (glue (R Q) u y) - c)) +
        a2 * (bad ρ (labs (R Q) Q) u * Real.exp (-t * U (glue (R Q) u y))) -
        a3 * (bump ρ (labs (R Q) Q) u * Real.exp (-t * U (glue (R Q) u y))) := ⟨_, rfl⟩
    have ig : Integrable g := by
      rw [hg]
      exact ((((j2.const_mul _).fun_add (j3.const_mul _)).fun_add (j4.const_mul _)).fun_add (j5.const_mul _)).sub' (j1.const_mul _)
    have g0 : 0 ≤ ∫ u, g u := by
      rw [hg, integral_sub ((((j2.const_mul _).fun_add (j3.const_mul _)).fun_add (j4.const_mul _)).fun_add (j5.const_mul _)) (j1.const_mul _),
        integral_add (((j2.const_mul _).fun_add (j3.const_mul _)).fun_add (j4.const_mul _)) (j5.const_mul _),
        integral_add ((j2.const_mul _).fun_add (j3.const_mul _)) (j4.const_mul _), integral_add (j2.const_mul _) (j3.const_mul _),
        integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul]
      linarith
    have b0 := bump_nonneg (ρ := ρ) (P := labn (R Q) Q) y
    refine le_trans (mul_nonneg b0 g0) ?_
    rw [← integral_const_mul]
    refine integral_mono (ig.const_mul _) hint fun u => ?_
    by_cases hu : KU ρ (labs (R Q) Q) u
    · have hx : glue (R Q) u y ∈ confs Λ N := fun i => by
        by_cases hi : i ∈ R Q
        · have e := glue_mem u y ⟨i, hi⟩
          rw [show glue (R Q) u y i = u ⟨i, hi⟩ from e]
          exact H.cell Q i hi _ fun a => hu (⟨i, hi⟩, a)
        · have e := glue_not u y ⟨i, hi⟩
          rw [show glue (R Q) u y i = y ⟨i, hi⟩ from e]
          exact hyL.1 _
      simp only [indicator_of_mem hx]
      rw [hf, hg]
      simp only [bump_glue]
      have h1 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (bad_glue (ρ := ρ) Q u y)
        (Real.exp_pos (-t * U (glue (R Q) u y))).le) ha2'
      linarith
    · have e : g u = 0 := by rw [hg]; simp only [bump_zero hu, bad_zero hu]; ring
      simp only [e, mul_zero]
      by_cases hx : glue (R Q) u y ∈ confs Λ N
      · rw [indicator_of_mem hx, hf]
        simp only [bump_glue, bump_zero hu, zero_mul, mul_zero, add_zero, zero_add, sub_zero]
        exact mul_nonneg ha2' (mul_nonneg (bad_nonneg _) (Real.exp_pos _).le)
      · rw [indicator_of_notMem hx]
  rw [hf, integral_sub ((((i2.const_mul _).fun_add (i3.const_mul _)).fun_add (i4.const_mul _)).fun_add (i5.const_mul _)) (i1.const_mul _),
    integral_add (((i2.const_mul _).fun_add (i3.const_mul _)).fun_add (i4.const_mul _)) (i5.const_mul _),
    integral_add ((i2.const_mul _).fun_add (i3.const_mul _)) (i4.const_mul _), integral_add (i2.const_mul _) (i3.const_mul _),
    integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul] at key
  linarith

end

end LJ.Low