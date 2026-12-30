import SunHu.Averages

/-! §9.4. A tail event selecting a direction. The proof needs a lower
bound on the original density, with no uniform upper bound on the tail density. -/
open LJ LJ.Local LJ.LowStatement MeasureTheory Filter Topology Set
open scoped ENNReal ComplexConjugate
noncomputable section
namespace SunHu

variable {P : Measure Config}

def given (P : Measure Config) (B : Set Config) := (P B)⁻¹ • P.restrict B

theorem conditioned {p : Powers} {β μ : ℝ} (g : GibbsState p.m p.n β μ P)
    {B : Set Config} (mb : MeasurableSet[tail] B) (pb : P B ≠ 0) :
    GibbsState p.m p.n β μ (given P B) :=
  Low.cond_gibbs g (tail_le _ mb) (is_tail mb) pb

theorem TailStationary.given {B : Set Config} (ts : TailStationary P)
    (mb : MeasurableSet[tail] B) : TailStationary (SunHu.given P B) := by
  intro s hs y
  rw [SunHu.given,Measure.restrict_smul, Measure.restrict_restrict (tail_le _ hs),
      Measure.map_smul _ (Config.measurable_shift' _).aemeasurable,ts _ (hs.inter mb)]

theorem given_ae {B : Set Config} {R : Config → Prop} (mb : MeasurableSet[tail] B)
    (h : ∀ᵐ X ∂P, X ∈ B → R X) : ∀ᵐ X ∂given P B, R X :=
  Measure.ae_smul_measure ((ae_restrict_iff' (tail_le _ mb)).mpr h) _

theorem given_condExp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {f : Config → E} [IsFiniteMeasure P] {B : Set Config}
    (mb : MeasurableSet[tail] B) (pb : P B ≠ 0)
    [IsFiniteMeasure (given P B)] (hf : Integrable f P) :
    P[f | tail] =ᵐ[given P B] (given P B)[f | tail] := by
  have fin : (P B)⁻¹ ≠ ∞ := ENNReal.inv_ne_top.mpr pb
  refine ae_eq_condExp_of_forall_setIntegral_eq tail_le
    (hf.restrict.smul_measure fin) ?_ ?_ stronglyMeasurable_condExp.aestronglyMeasurable
  · exact fun _ _ _ => (integrable_condExp.restrict.smul_measure fin).integrableOn
  · intro s hs _
    rw [given,Measure.restrict_smul,Measure.restrict_restrict (tail_le _ hs),
      integral_smul_measure,integral_smul_measure,setIntegral_condExp tail_le hf (hs.inter mb)]

theorem dom_tail [IsFiniteMeasure P] {f : Config → ℂ} (hf : Integrable f P)
    (hn : Integrable N P) (b : ∀ x, ‖f x‖ ≤ N x) :
    ∀ᵐ x ∂P, ‖P[f | tail] x‖ ≤ P[N | tail] x :=
  (norm_condExp_le f).trans (condExp_mono hf.norm hn (ae_of_all _ b))

def sector (H : Config → ℂ) (D : Config → ℝ) (c u : ℝ) (z : ℂ) : Set Config :=
  {x | c/2 ≤ D x ∧ (1-u)*‖z‖*D x < (H x * conj z).re}

theorem sector_meas {H : Config → ℂ} {D : Config → ℝ}
    (mh : Measurable[tail] H) (md : Measurable[tail] D) (c u : ℝ) (z : ℂ) :
    MeasurableSet[tail] (sector H D c u z) :=
  (measurableSet_le measurable_const md).inter (measurableSet_lt (md.const_mul _)
    (Complex.measurable_re.comp (mh.mul_const _)))

theorem sector_exists [IsProbabilityMeasure P] {H : Config → ℂ} {D : Config → ℝ}
    (hi : Integrable H P) (di : Integrable D P) {c u : ℝ}
    (cd : c ≤ ∫ x, D x ∂P) (hu : 0 < u) (hu1 : u ≤ 1) (hc : 0 < c)
    (dom : ∀ᵐ x ∂P, ‖H x‖ ≤ D x)
    (small : (∫ x, D x ∂P) - (∫ x, ‖H x‖ ∂P) < u*(c/2)) :
    ∃ z : ℂ, P (sector H D c u z) ≠ 0 := by
  by_contra! zero
  let seq := TopologicalSpace.denseSeq ℂ
  have all : ∀ᵐ x ∂P, ∀ n : ℕ, x ∉ sector H D c u (seq n) := by
    refine ae_all_iff.mpr (fun n => ?_)
    rw [ae_iff]
    simpa using zero (seq n)
  have low : ∀ᵐ x ∂P, u*(D x-c/2) ≤ D x-‖H x‖ := by
    filter_upwards [all,dom] with x hx hy
    by_cases hd : c/2 ≤ D x
    · have hh : ‖H x‖ ≤ (1-u)*D x := by
        by_contra! big
        let A := {z : ℂ | (1-u)*‖z‖*D x < (H x*conj z).re}
        have op : IsOpen A := isOpen_lt (by fun_prop) (by fun_prop)
        have nn : 0 < ‖H x‖ :=
          lt_of_le_of_lt (mul_nonneg (sub_nonneg.mpr hu1) (by linarith)) big
        have mem : H x ∈ A := by
          change (1-u)*‖H x‖*D x < (H x*conj (H x)).re
          rw [Complex.mul_conj,Complex.ofReal_re,Complex.normSq_eq_norm_sq]
          nlinarith [mul_lt_mul_of_pos_right big nn]
        obtain ⟨i,hs⟩ := (TopologicalSpace.denseRange_denseSeq ℂ).exists_mem_open op ⟨_,mem⟩
        exact hx i ⟨hd,hs⟩
      nlinarith
    · nlinarith
  have h := integral_mono_ae ((di.sub (integrable_const (c/2))).const_mul u) (di.sub hi.norm) low
  simp only [Pi.sub_apply,integral_const_mul,integral_sub di (integrable_const _),
    integral_sub di hi.norm,integral_const,probReal_univ,one_smul] at h
  linarith [mul_le_mul_of_nonneg_left cd hu.le]


theorem project_bound [IsProbabilityMeasure P] {H : Config → ℂ} {D : Config → ℝ}
    (hi : Integrable H P) (di : Integrable D P) {c u : ℝ} {z : ℂ}
    (chosen : ∀ᵐ x ∂P, x ∈ sector H D c u z) :
    (c/2 ≤ ∫ x, D x ∂P) ∧ (1-u)*(∫ x, D x ∂P) ≤ ‖∫ x, H x ∂P‖ ∧
      ∀ᵐ x ∂P, c/2 ≤ D x ∧ (1-u)*D x ≤ ‖H x‖ := by
  have nz : 0 < ‖z‖ := by
    obtain ⟨x,_,hx⟩ := chosen.exists
    by_contra! he
    rw [norm_le_zero_iff.mp he] at hx
    simp at hx
  refine ⟨?_,?_,?_⟩
  · have h := integral_mono_ae (integrable_const (c/2)) di (chosen.mono fun _ h => h.1)
    simpa using h
  · have h := integral_mono_ae (di.const_mul ((1-u)*‖z‖)) (hi.mul_const (conj z)).re
      (chosen.mono fun _ h => h.2.le)
    have hr := integral_re (hi.mul_const (conj z))
    simp only [RCLike.re_to_complex,integral_mul_const] at hr
    simp only [integral_const_mul,RCLike.re_to_complex,hr] at h
    apply le_of_mul_le_mul_right _ nz
    have a := h.trans (Complex.re_le_norm _)
    rw [norm_mul,Complex.norm_conj] at a
    linarith
  · filter_upwards [chosen] with x hx
    refine ⟨hx.1,le_of_mul_le_mul_right ?_ nz⟩
    have a := hx.2.le.trans (Complex.re_le_norm _)
    rw [norm_mul,Complex.norm_conj] at a
    linarith

theorem mass_sq [IsFiniteMeasure P] (f : Config → ℂ) (hf : MemLp f 2 P) :
    Integrable (fun x => ‖P[f | tail] x‖^2) P := by
  have a := Lp.memLp (center (lift hf))
  apply (memLp_two_iff_integrable_sq_norm a.aestronglyMeasurable).mp a |>.congr
  filter_upwards [center_ae hf] with x hx
  simp only [hx]

theorem number_mass [IsFiniteMeasure P] (hn : MemLp N 2 P) :
    mass P countC = ∫ x, (P[N | tail] x)^2 ∂P := by
  have e : (fun x => (P[N | tail] x : ℂ)) =ᵐ[P] P[countC | tail] :=
    Complex.ofRealCLM.comp_condExp_comm (m:=tail) (hn.integrable (by norm_num))
  apply integral_congr_ae
  filter_upwards [e] with x hx
  rw [←hx,Complex.norm_real,Real.norm_eq_abs,sq_abs]

theorem D_square [IsFiniteMeasure P] (hn : MemLp N 2 P) :
    Integrable (fun x => (P[N | tail] x)^2) P := by
  have e : (fun x => (P[N | tail] x : ℂ)) =ᵐ[P] P[countC | tail] :=
    Complex.ofRealCLM.comp_condExp_comm (m:=tail) (hn.integrable (by norm_num))
  apply (mass_sq countC hn.ofReal).congr
  filter_upwards [e] with x hx
  rw [←hx,Complex.norm_real,Real.norm_eq_abs,sq_abs]

theorem number_limit [IsFiniteMeasure P] (ts : TailStationary P) (hn : MemLp N 2 P) :
    Tendsto (numberCorr P) (Bornology.cobounded Plane) (𝓝 (mass P countC)) := by
  have a := Complex.continuous_re.continuousAt.tendsto.comp (corr_limit (f:=countC) ts hn.ofReal local_countC)
  rw [Complex.ofReal_re] at a
  apply a.congr
  intro y
  rw [Function.comp_apply,corr]
  have h : (fun X => countC X * conj (obs countC y X)) =
        (fun X => ((N X*N (X.shift (-y)) : ℝ) : ℂ)) := by
    funext X
    unfold countC obs
    rw [Complex.conj_ofReal,Complex.ofReal_mul]
  rw [h]
  have j : (∫ X, ((N X*N (X.shift (-y)) : ℝ) : ℂ) ∂P) =
      (numberCorr P y : ℂ) := integral_ofReal
  rw [j,Complex.ofReal_re]

end SunHu

