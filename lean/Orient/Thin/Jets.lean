import Orient.Thin.Labelled
import Mathlib.Analysis.Calculus.ContDiff.Bounds

/-! The convention `‖D^j f‖ ≤ b^j` includes `|f| ≤ 1`. The Leibniz
rule then adds the two bounds without any loss at order zero. -/
noncomputable section
open Filter Topology LJ LJ.Local
open scoped Classical ContDiff
namespace Orient.Thin

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

structure Jet (r : ℕ) (b : ℝ) (f : E → ℝ) (x : E) : Prop where
  smooth : ContDiff ℝ ∞ f
  bound : ∀ j : ℕ, j ≤ r → ‖iteratedFDeriv ℝ j f x‖ ≤ b^j

namespace Jet
variable {f g : E → ℝ} {x : E} {r : ℕ} {b c : ℝ}

lemma enlarge (hf : Jet r b f x) (hb : 0 ≤ b) (h : b ≤ c) : Jet r c f x :=
  ⟨hf.smooth,fun j hj => (hf.bound j hj).trans (pow_le_pow_left₀ hb h j)⟩

lemma one (hb : 0 ≤ b) : Jet r b (fun _ => 1) x := by
  refine ⟨contDiff_const,fun j _ => ?_⟩
  by_cases e : j = 0
  · subst j; simp
  rw [iteratedFDeriv_const_of_ne e,Pi.zero_apply,norm_zero]
  positivity

lemma mul (hf : Jet r b f x) (hg : Jet r c g x) (hb : 0 ≤ b) :
    Jet r (b+c) (fun z => f z * g z) x := by
  refine ⟨hf.smooth.mul hg.smooth,fun j hj => ?_⟩
  rw [add_pow]
  refine (norm_iteratedFDeriv_mul_le hf.smooth hg.smooth x (n := j) (by simp)).trans ?_
  refine Finset.sum_le_sum fun i hi => ?_
  have hi' := (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)).trans hj
  rw [mul_comm _ (j.choose i : ℝ), ← mul_assoc]
  exact mul_le_mul (mul_le_mul_of_nonneg_left (hf.bound i hi') (by positivity))
    (hg.bound _ ((Nat.sub_le _ _).trans hj)) (norm_nonneg _) (by positivity)

lemma complement (hf : Jet r b f x) (h : 0 ≤ f x) :
    Jet r b (fun z => 1 - f z) x := by
  refine ⟨contDiff_const.sub hf.smooth,fun j hj => ?_⟩
  by_cases e : j = 0
  · subst j
    have hh := hf.bound 0 (Nat.zero_le r)
    rw [norm_iteratedFDeriv_zero,Real.norm_of_nonneg h,pow_zero] at hh
    rw [norm_iteratedFDeriv_zero,Real.norm_of_nonneg (sub_nonneg.mpr hh),pow_zero]
    exact sub_le_self _ h
  change ‖iteratedFDeriv ℝ j ((fun _ : E => (1 : ℝ)) - f) x‖ ≤ _
  rw [iteratedFDeriv_sub_apply contDiffAt_const (hf.smooth.contDiffAt.of_le (by simp)),
    iteratedFDeriv_const_of_ne e,Pi.zero_apply,zero_sub,norm_neg]
  exact hf.bound j hj

lemma product {ι : Type} (s : Finset ι) {F : ι → E → ℝ} (hb : 0 ≤ b)
    (hf : ∀ i ∈ s, Jet r b (F i) x) :
    Jet r (b*s.card) (fun z => ∏ i ∈ s, F i z) x := by
  induction s using Finset.induction_on with
  | empty => simp only [Finset.prod_empty,Finset.card_empty,Nat.cast_zero,mul_zero]; exact one le_rfl
  | @insert a s ha ih =>
    simp only [Finset.prod_insert ha,Finset.card_insert_of_notMem ha,Nat.cast_add,Nat.cast_one,
      mul_add,mul_one,add_comm (b * s.card)]
    exact (hf _ (Finset.mem_insert_self _ _)).mul
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi)) hb

lemma sum_bound {ι : Type} {s : Finset ι} {F : ι → E → ℝ} (hf : ∀ i ∈ s, Jet r b (F i) x)
    {j : ℕ} (hj : j ≤ r) :
    ‖iteratedFDeriv ℝ j (fun z => ∑ i ∈ s, F i z) x‖ ≤ s.card * b^j := by
  rw [iteratedFDeriv_fun_sum_apply (f := F) (fun i hi =>
    (hf i hi).smooth.contDiffAt.of_le (by simp))]
  exact (norm_sum_le _ _).trans ((Finset.sum_le_card_nsmul _ _ _ fun i hi =>
    (hf i hi).bound j hj).trans (by rw [nsmul_eq_mul]))

lemma average {ι τ : Type} {s : Finset ι} {t : Finset τ} {F : ι → E → ℝ} {G : τ → E → ℝ}
    (hf : ∀ i ∈ s, Jet r b (F i) x) (hg : ∀ i ∈ t, Jet r b (G i) x)
    {a : ℝ} (ha : 0 < a) (he : (s.card : ℝ) + t.card = a) :
    Jet r b (fun z => ((∑ i ∈ s, F i z) + ∑ i ∈ t, G i z) / a) x := by
  have hF : ContDiff ℝ ∞ (fun z => ∑ i ∈ s, F i z) := ContDiff.sum fun i hi => (hf i hi).smooth
  have hG : ContDiff ℝ ∞ (fun z => ∑ i ∈ t, G i z) := ContDiff.sum fun i hi => (hg i hi).smooth
  refine ⟨(hF.add hG).div_const a,fun j hj => ?_⟩
  let u := fun z => ∑ i ∈ s, F i z
  let v := fun z => ∑ i ∈ t, G i z
  have e : (fun z => (u z + v z) / a) = a⁻¹ • (u+v) := by
    funext z; simp only [Pi.smul_apply,Pi.add_apply,smul_eq_mul,div_eq_inv_mul]
  change ‖iteratedFDeriv ℝ j (fun z => (u z + v z) / a) x‖ ≤ _
  have hu : ContDiffAt ℝ j u x := hF.contDiffAt.of_le (by simp)
  have hv : ContDiffAt ℝ j v x := hG.contDiffAt.of_le (by simp)
  have huv : ContDiffAt ℝ j (u+v) x := hu.add hv
  rw [e,iteratedFDeriv_const_smul_apply huv,iteratedFDeriv_add_apply hu hv,
    norm_smul,Real.norm_of_nonneg (by positivity),← div_eq_inv_mul,div_le_iff₀ ha,
    ← he,mul_comm (b^j),add_mul]
  exact (norm_add_le _ _).trans (add_le_add (sum_bound hf hj) (sum_bound hg hj))

end Jet

variable {η : ℝ} {k : ℕ}

theorem switch_jet (hη : 0 < η) (r : ℕ) : ∃ B : ℝ, 0 < B ∧ ∀ p : Period, 4*η < p.L →
    ∀ {k : ℕ} (i : Fin k) (y : Plane) (x : Fin k → Plane),
      Jet r B (fun z => edge η p (z i) y) x := by
  choose C hC h using periodicEdge_bounds hη
  let B := 1 + ∑ j ∈ Finset.range (r+1), C j
  have hB : 1 ≤ B := le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => (hC _).le)
  refine ⟨B,by linarith,fun p hp k i y x => ?_⟩
  let f := fun z => periodicEdge η p (z-y)
  have hf : ContDiff ℝ ∞ f := (periodicEdge_smooth hη hp).comp (contDiff_id.sub contDiff_const)
  let π : (Fin k → Plane) →L[ℝ] Plane := ContinuousLinearMap.proj i
  have hπ : ‖π‖ ≤ 1 := π.opNorm_le_bound zero_le_one fun z => by
    rw [one_mul]; exact norm_le_pi_norm z i
  have he : (fun z : Fin k → Plane => edge η p (z i) y) = f ∘ π :=
    funext fun z => edge_sub _ _ _ _
  refine ⟨he.symm ▸ hf.comp π.contDiff,fun j hj => ?_⟩
  by_cases e : j = 0
  · subst j
    rw [norm_iteratedFDeriv_zero,pow_zero,Real.norm_of_nonneg (show 0 ≤ edge η p (x i) y from
      (step_bounds _).1)]
    exact (step_bounds _).2
  rw [he,π.iteratedFDeriv_comp_right hf _ (by simp)]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans
    ((mul_le_of_le_one_right (norm_nonneg _) (Finset.prod_le_one₀ (fun _ _ => norm_nonneg _)
      (fun _ _ => hπ))).trans ?_)
  unfold f
  rw [iteratedFDeriv_comp_sub]
  refine (h j p hp _).trans (le_trans ?_ (le_self_pow₀ hB e))
  have h1 := Finset.single_le_sum (f := C) (fun j _ => (hC j).le)
    (Finset.mem_range.mpr (Nat.lt_succ_of_le hj))
  exact h1.trans (le_add_of_nonneg_left zero_le_one)

end Orient.Thin
