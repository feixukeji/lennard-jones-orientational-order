import SunHu.EvoBill

/-! §9.1. Use a 3s by 3s window to include a layer of original
stars around Dₛ. Translation invariance evaluates its cost exactly. -/
open LJ LJ.Local MeasureTheory ProbabilityTheory Filter Topology Finset Real
open scoped ENNReal Classical
noncomputable section
namespace SunHu.Evo

def offset (s : ℕ) (y : ℕ × ℕ) := grid s s - grid y.1 y.2

def localStrain (l q : ℝ) (s : ℕ) (X : Config) :=
  (∑ y ∈ bins (3*s), strain l q (X.shift (offset s y)))/9

theorem strain_nn (l q : ℝ) (X : Config) : 0 ≤ strain l q X :=
  sum_nonneg fun _ _ => sq_nonneg _

theorem localStrain_nn (l q : ℝ) (s : ℕ) (X : Config) :
    0 ≤ localStrain l q s X := div_nonneg (sum_nonneg fun _ _ => strain_nn _ _ _) (by norm_num)

theorem localStrain_meas (l q : ℝ) (s : ℕ) :
    Measurable (localStrain l q s) :=
  (measurable_sum _ (fun _ _ => (strain_meas l q).comp (Config.measurable_shift' _))).div_const _

theorem localStrain_mean {P : Measure Config} (st : Stationary P)
    {l q : ℝ} (i : Integrable (strain l q) P) (s : ℕ) :
    Integrable (localStrain l q s) P ∧
      (∫ X, localStrain l q s X ∂P) = s^2*(∫ X, strain l q X ∂P) := by
  have mp (y) : MeasurePreserving (Config.shift (offset s y)) P P :=
    ⟨Config.measurable_shift' _,st.shift _⟩
  have h (y) (_ : y ∈ bins (3*s)) :
      Integrable (fun X => strain l q (X.shift (offset s y))) P :=
    (mp y).integrable_comp_of_integrable i
  have e (y) : ∫ X, strain l q (X.shift (offset s y)) ∂P = ∫ X, strain l q X ∂P := by
    have a := integral_map (μ:=P) (mp y).measurable.aemeasurable
      (strain_meas l q).aestronglyMeasurable
    rw [st.shift] at a
    exact a.symm
  refine ⟨(integrable_finsetSum _ h).div_const _,?_⟩
  unfold localStrain
  rw [integral_div,integral_finsetSum _ h]
  simp only [e,sum_const,nsmul_eq_mul,bins,card_product,card_range,Nat.cast_mul,Nat.cast_ofNat]
  ring

def recovery (l q β C : ℝ) (s : ℕ) (X : Config) (F : Finset Plane) :=
  C*(localStrain l q s X + (log β/β)^2*s^2 + F.card)

theorem recovery_nn (l q β : ℝ) {C : ℝ} (h : 0 ≤ C) (s : ℕ) (X : Config) (F : Finset Plane) :
    0 ≤ recovery l q β C s X F :=
  mul_nonneg h (add_nonneg (add_nonneg (localStrain_nn _ _ _ _)
    (mul_nonneg (sq_nonneg _) (sq_nonneg _))) (Nat.cast_nonneg _))

theorem recovery_mean {Ω : Type} [MeasurableSpace Ω] {ν : Measure Ω} [IsProbabilityMeasure ν]
    {l q : ℝ} (β C : ℝ) (s : ℕ) {before : Ω → Config} {P : Measure Config}
    (st : Stationary P) (i : Integrable (strain l q) P) (mp : MeasurePreserving before ν P)
    {F : Ω → Finset Plane} (m : Integrable (fun w => ((F w).card:ℝ)) ν) :
    Integrable (fun w => recovery l q β C s (before w) (F w)) ν ∧
    (∫ w, recovery l q β C s (before w) (F w) ∂ν) =
      C*(((∫ X, strain l q X ∂P) + (log β/β)^2)*s^2 + (∫ w, ((F w).card:ℝ) ∂ν)) := by
  obtain ⟨a,b⟩ := localStrain_mean st i s
  have d : Integrable (fun w => localStrain l q s (before w)) ν :=
    mp.integrable_comp_of_integrable a
  have e := integral_map (μ:=ν) mp.measurable.aemeasurable
    (localStrain_meas l q s).aestronglyMeasurable
  rw [mp.map_eq,b] at e
  let k := (log β/β)^2*(s:ℝ)^2
  have g : Integrable (fun w => localStrain l q s (before w)+k) ν :=
    d.add (integrable_const _)
  refine ⟨(g.add m).const_mul C,?_⟩
  unfold recovery
  rw [integral_const_mul,integral_add g m,integral_add d (integrable_const _),
    ←e,integral_const,probReal_univ,one_smul]
  unfold k
  ring

end SunHu.Evo

