import Orient.Thin.Relabel

/-! The integrated moment recursion, before inserting the factorials. -/
noncomputable section
open MeasureTheory Finset Filter LJ LJ.Local LJ.Exp
open scoped Classical ENNReal
namespace Orient.Thin.Cluster

variable {δ : Type*} [MeasurableSpace δ] {ν : Measure δ} {f g : δ → ℝ}

structure Nice (ν : Measure δ) (f : δ → ℝ) : Prop where
  meas : Measurable f
  bdd : ∃ c : ℝ, ∀ᵐ x ∂ν, |f x| ≤ c

namespace Nice

lemma integrable [IsFiniteMeasure ν] (h : Nice ν f) : Integrable f ν := by
  obtain ⟨c,hc⟩ := h.bdd
  exact (integrable_const c).mono' h.meas.aestronglyMeasurable (by simpa only [Real.norm_eq_abs])

lemma const (ν : Measure δ) (c : ℝ) : Nice ν (fun _ => c) :=
  ⟨measurable_const,|c|,Eventually.of_forall fun _ => le_rfl⟩

lemma mul (hf : Nice ν f) (hg : Nice ν g) : Nice ν (fun x => f x * g x) := by
  obtain ⟨c,hc⟩ := hf.bdd
  obtain ⟨d,hd⟩ := hg.bdd
  refine ⟨hf.meas.mul hg.meas,c*d,?_⟩
  filter_upwards [hc,hd] with x hx hy
  rw [abs_mul]; exact mul_le_mul hx hy (abs_nonneg _) ((abs_nonneg _).trans hx)

lemma sub (hf : Nice ν f) (hg : Nice ν g) : Nice ν (fun x => f x - g x) := by
  obtain ⟨c,hc⟩ := hf.bdd
  obtain ⟨d,hd⟩ := hg.bdd
  refine ⟨hf.meas.sub hg.meas,c+d,?_⟩
  filter_upwards [hc,hd] with x hx hy
  exact (abs_sub _ _).trans (add_le_add hx hy)

lemma sum {ι : Type*} (s : Finset ι) {F : ι → δ → ℝ} (h : ∀ i ∈ s, Nice ν (F i)) :
    Nice ν (fun x => ∑ i ∈ s, F i x) := by
  choose! c hc using fun i hi => (h i hi).bdd
  refine ⟨measurable_fun_sum _ fun i hi => (h i hi).meas,∑ i ∈ s, c i,?_⟩
  filter_upwards [(eventually_all_finset s).mpr hc] with x hx
  exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum hx)

variable {ι : Type*} [DecidableEq ι] {F : δ → Finset ι → ℝ}

lemma inverse (h : ∀ A, Nice ν (fun x => F x A)) (A : Finset ι) :
    Nice ν (fun x => invSeq (F x) A) := by
  induction A using Finset.strongInductionOn with
  | _ A ih =>
    simp only [invSeq_eq (B := A)]
    refine (const _ _).sub (sum _ fun C hc => ?_)
    obtain ⟨hne,hc⟩ := mem_erase.mp hc
    exact (ih C (Finset.ssubset_iff_subset_ne.mpr ⟨mem_powerset.mp hc,hne⟩)).mul (h _)

lemma root (h : ∀ A, Nice ν (fun x => F x A)) (a : ι) (A : Finset ι) :
    Nice ν (fun x => rooted (F x) a A) :=
  sum _ fun _ _ => (h _).mul (inverse h _)

end Nice

structure Profile (p : Period) (W : Sites → ℝ) : Prop where
  empty : W ∅ = 1
  meas : ∀ {n : ℕ} (A : Finset (Fin n)), Measurable (fun y => evalSet W y A)
  bounded : ∀ Y, OnTorus p Y → 0 ≤ W Y ∧ W Y ≤ 1

variable {p : Period} {W : Sites → ℝ} {n : ℕ}

lemma product_ae (p : Period) (n : ℕ) : ∀ᵐ y ∂productLaw p (Fin n),
    Function.Injective y ∧ ∀ i, y i ∈ p.domain := by
  rw [product_eq,ae_restrict_iff' (measurableSet_lb _ p.measurable_domain)]
  filter_upwards [ae_injective n] with y hi hy
  exact ⟨hi,mem_lb.mp hy⟩

lemma eval_conf (A : Finset (Fin n)) (y : Fin n → Plane) :
    conf (A.image y) = cf (fun i : A => y i) := by
  apply Config.ext'
  ext z
  exact mem_image.trans ⟨fun ⟨i,hi,h⟩ => ⟨⟨i,hi⟩,h⟩,fun ⟨i,h⟩ => ⟨i,i.2,h⟩⟩

namespace Profile
variable (h : Profile p W)
include h

lemma nice (A : Finset (Fin n)) : Nice (productLaw p (Fin n)) (fun y => evalSet W y A) := by
  refine ⟨h.meas A,1,?_⟩
  filter_upwards [product_ae p n] with y hy
  have hd : OnTorus p (A.image y) := by
    intro z hz
    obtain ⟨i,_,rfl⟩ := mem_image.mp hz
    exact hy.2 _
  obtain ⟨h1,h2⟩ := h.bounded _ hd
  rwa [evalSet,abs_of_nonneg h1]

lemma root_nice (a : Fin n) : Nice (productLaw p (Fin n)) (fun y => fullRoot W y a) :=
  Nice.root (F := evalSet W) h.nice a _

lemma mass_zero : massInt p W 0 = 1 := by
  simp [massInt,fullWeight,evalSet,h.empty,productLaw,Measure.real]

lemma mass_bound (n : ℕ) :
    0 ≤ massInt p W n ∧ massInt p W n ≤ (volume p.domain).toReal ^ n := by
  have hh : ∀ᵐ y ∂productLaw p (Fin n), 0 ≤ fullWeight W y ∧ fullWeight W y ≤ 1 := by
    filter_upwards [product_ae p n] with y hy
    refine h.bounded _ ?_
    intro z hz
    obtain ⟨i,_,rfl⟩ := mem_image.mp hz
    exact hy.2 _
  refine ⟨integral_nonneg_of_ae (hh.mono fun _ h => h.1),
    (integral_mono_ae (h.nice univ).integrable (integrable_const 1) (hh.mono fun _ h => h.2)).trans ?_⟩
  simp [integral_const,Measure.real,productLaw,Measure.pi_univ,row,ENNReal.toReal_pow]

theorem recurrence (n : ℕ) :
    massInt p W (n+1) = ∑ j ∈ range (n+1),
      (n.choose j : ℝ) * (rootInt p W j * massInt p W (n-j)) := by
  let a : Fin (n+1) := 0
  let B := univ.erase a
  have hc : B.card = n := by simp [B]
  let F := fun (C : Finset (Fin (n+1))) (y : Fin (n+1) → Plane) =>
    rooted (evalSet W y) a C * evalSet W y (B \ C)
  have hi (C) (_ : C ∈ B.powerset) : Integrable (F C) (productLaw p (Fin (n+1))) :=
    ((Nice.root (F := evalSet W) h.nice a C).mul (h.nice _)).integrable
  have he (y : Fin (n+1) → Plane) : fullWeight W y = ∑ C ∈ B.powerset, F C y := by
    have h0 : evalSet W y ∅ = 1 := by simp [evalSet,h.empty]
    exact (congrArg (evalSet W y) (insert_erase (mem_univ a)).symm).trans (rooted_eq h0 a B)
  have he' (C) (hC : C ∈ B.powerset) : (∫ y, F C y ∂productLaw p (Fin (n+1))) =
      rootInt p W C.card * massInt p W (n-C.card) := by
    have h' := component_split p W (a := a) (mem_powerset.mp hC)
    rw [hc] at h'
    exact h'
  rw [massInt]
  simp_rw [he]
  rw [integral_finsetSum _ hi,sum_congr rfl he',
    sum_powerset_apply_card (fun j => rootInt p W j * massInt p W (n-j)),hc]
  simp only [nsmul_eq_mul]

end Profile
end Orient.Thin.Cluster
