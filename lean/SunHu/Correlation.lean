import SunHu.Exterior
import SunHu.Projection
import Mathlib.MeasureTheory.Function.ConditionalExpectation.CondJensen
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Indicator

/-! §9.4, ordinary correlation limits for square-integrable local fields. -/
open LJ LJ.Local MeasureTheory Set Filter Topology
open scoped ENNReal ComplexConjugate InnerProductSpace
noncomputable section
namespace SunHu

/-- Translation invariance after conditioning on any tail event, §9.3.
Unnormalized restrictions include null events. -/
def TailStationary (P : Measure Config) :=
  ∀ B : Set Config, MeasurableSet[tail] B → ∀ z : Plane,
    (P.restrict B).map (Config.shift z) = P.restrict B

def corr (P : Measure Config) (f : Config → ℂ) (y : Plane) : ℂ :=
  ∫ X, f X * conj (obs f y X) ∂P

def numberCorr (P : Measure Config) (y : Plane) :=
  ∫ X, N X * N (X.shift (-y)) ∂P

def mass (P : Measure Config) (f : Config → ℂ) := ∫ X, ‖P[f | tail] X‖^2 ∂P

variable {P : Measure Config} {f : Config → ℂ}

theorem TailStationary.shift (ts : TailStationary P) (y : Plane) :
    P.map (Config.shift y) = P := by
  simpa using ts univ MeasurableSet.univ y

theorem TailStationary.mp (ts : TailStationary P) (y : Plane) :
    MeasurePreserving (Config.shift y) P P := ⟨Config.measurable_shift' _,ts.shift _⟩

theorem TailStationary.fixed (ts : TailStationary P) (hf : Measurable f)
    (B : Set Config) (b : MeasurableSet[tail] B) (y : Plane) :
    ∫ S in B, obs f y S ∂P = ∫ S in B, f S ∂P := by
  have e := integral_map (μ:=P.restrict B) (Config.measurable_shift' (-y)).aemeasurable
    hf.aestronglyMeasurable
  rw [ts B b] at e
  exact e.symm

variable [IsFiniteMeasure P]

abbrev Space (P : Measure Config) := Lp ℂ 2 P
def lift (hf : MemLp f 2 P) := hf.toLp f
def tr (ts : TailStationary P) (y : Plane) (w : Space P) :=
  Lp.compMeasurePreserving _ (ts.mp (-y)) w
def center (w : Space P) : Space P := condExpL2 ℂ ℂ tail_le w

omit [IsFiniteMeasure P] in
theorem tr_ae (ts : TailStationary P) (hf : MemLp f 2 P) (y : Plane) :
    ⇑(tr ts y (lift hf)) =ᵐ[P] obs f y :=
  (Lp.coeFn_compMeasurePreserving _ _).trans
    ((ts.mp (-y)).quasiMeasurePreserving.ae_eq_comp hf.coeFn_toLp)

theorem center_ae (hf : MemLp f 2 P) :
    ⇑(center (lift hf)) =ᵐ[P] P[f | tail] :=
  hf.condExpL2_ae_eq_condExp tail_le

theorem center_fixed (ts : TailStationary P) (hf : MemLp f 2 P) (mf : Measurable f)
    (y : Plane) : center (tr ts y (lift hf)) = center (lift hf) := by
  apply Tail.same_projection
  intro B hB
  exact (integral_congr_ae (ae_restrict_of_ae (tr_ae ts hf y))).trans
    ((ts.fixed mf B hB y).trans (integral_congr_ae (ae_restrict_of_ae hf.coeFn_toLp.symm)))

omit [IsFiniteMeasure P] in
theorem far_mem (ts : TailStationary P) (hf : MemLp f 2 P) (loc : LocalTest f)
    (n : ℕ) : ∀ᶠ y in Bornology.cobounded Plane,
      tr ts y (lift hf) ∈ lpMeas ℂ ℂ (exterior n) 2 P := by
  filter_upwards [loc.far n] with y hy
  exact mem_lpMeas_iff_aestronglyMeasurable.mpr
    ⟨obs f y,hy.stronglyMeasurable,tr_ae ts hf y⟩

/-- Weak convergence of translated local fields against every L² test. -/
theorem weak_limit (ts : TailStationary P) (hf : MemLp f 2 P) (loc : LocalTest f)
    (w : Space P) : Tendsto (fun y => ⟪tr ts y (lift hf), w⟫_ℂ) (Bornology.cobounded Plane)
      (𝓝 ⟪center (lift hf), w⟫_ℂ) := by
  let proj (n) : Space P := condExpL2 ℂ ℂ (exterior_le n) w
  have c : Tendsto proj atTop (𝓝 (center w)) := Tail.reverse_L2 anti_exterior exterior_le w
  have ht (u : Space P) : ⟪u,center w⟫_ℂ = ⟪center u,w⟫_ℂ := by
    let K := lpMeas ℂ ℂ tail 2 P
    let : Fact (tail ≤ (inferInstance : MeasurableSpace Config)) := ⟨tail_le⟩
    let : K.HasOrthogonalProjection := by unfold K; infer_instance
    exact (Submodule.starProjection_isSymmetric (K:=K) u w).symm
  refine Metric.tendsto_nhds.mpr ?_
  intro ε he
  obtain ⟨n,hn⟩ := ((c.sub_const (center w)).norm.const_mul ‖lift hf‖ |>.eventually
    (gt_mem_nhds (show ‖lift hf‖ * ‖center w-center w‖ < ε by simpa))).exists
  filter_upwards [far_mem ts hf loc n] with y hy
  have hh : ⟪tr ts y (lift hf), w-proj n⟫_ℂ = 0 := by
    let K := lpMeas ℂ ℂ (exterior n) 2 P
    let : Fact (exterior n ≤ (inferInstance : MeasurableSpace Config)) := ⟨exterior_le n⟩
    let : K.HasOrthogonalProjection := by unfold K; infer_instance
    exact inner_eq_zero_symm.mp (Submodule.starProjection_inner_eq_zero (K:=K) w _ hy)
  rw [inner_sub_right] at hh
  rw [dist_eq_norm,sub_eq_zero.mp hh,← center_fixed ts hf loc.measurable y,←ht,
      ←inner_sub_right]
  refine (norm_inner_le_norm _ _).trans_lt ?_
  rw [tr,Lp.norm_compMeasurePreserving]
  exact hn

theorem corr_limit (ts : TailStationary P) (hf : MemLp f 2 P) (loc : LocalTest f) :
    Tendsto (corr P f) (Bornology.cobounded Plane) (𝓝 (mass P f : ℂ)) := by
  have a := weak_limit ts hf loc (lift hf)
  have v : ⟪center (lift hf),lift hf⟫_ℂ = (mass P f : ℂ) := by
    let K := lpMeas ℂ ℂ tail 2 P
    let : Fact (tail ≤ (inferInstance : MeasurableSpace Config)) := ⟨tail_le⟩
    let : K.HasOrthogonalProjection := by unfold K; infer_instance
    have orth : ⟪center (lift hf),lift hf-center (lift hf)⟫_ℂ = 0 :=
      inner_eq_zero_symm.mp (Submodule.starProjection_inner_eq_zero (K:=K) (lift hf) _
        (Submodule.starProjection_apply_mem _ _))
    have mass_eq : ‖center (lift hf)‖^2 = mass P f := by
      rw [Tail.norm_sq_integral,mass]
      apply integral_congr_ae
      filter_upwards [center_ae hf] with S hs
      simp only [hs]
    rw [inner_sub_right] at orth
    rw [sub_eq_zero.mp orth,inner_self_eq_norm_sq_to_K,←mass_eq]
    simp
  rw [v] at a
  apply a.congr
  intro y
  rw [← Tail.pair_inner,Tail.pair,corr]
  apply integral_congr_ae
  filter_upwards [tr_ae ts hf y,hf.coeFn_toLp] with S hs ht
  rw [hs,lift,ht]

end SunHu
