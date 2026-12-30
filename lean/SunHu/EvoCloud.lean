import SunHu.EvoDual

/-! Finite-volume states for (8.1). The one-point mark space E may
include the location and carried bits. A set of unlabelled states is
measurable exactly when its pullback to every labelled sector is.
This avoids the coarser point-membership sigma-field on Finset E. -/
open MeasureTheory ProbabilityTheory Finset Real Filter
open scoped Classical ENNReal
noncomputable section
namespace SunHu.Evo

@[ext] structure Cloud (E : Type*) where
  pts : Finset E

namespace Cloud
variable {E : Type} [DecidableEq E] [MeasurableSpace E]

def pack {I : Type} [Fintype I] (x : I → E) : Cloud E := ⟨Unordered.atoms x⟩

instance : MeasurableSpace (Cloud E) where
  MeasurableSet' A := ∀ (I : Type) [Fintype I], MeasurableSet (pack (I:=I) ⁻¹' A)
  measurableSet_empty := fun I _ => MeasurableSet.empty
  measurableSet_compl := fun _ m I _ => (m I).compl
  measurableSet_iUnion := by
    intro f h I _
    rw [Set.preimage_iUnion]
    exact MeasurableSet.iUnion fun i => h i I

theorem m_pack (I : Type) [Fintype I] : Measurable (pack (E:=E) (I:=I)) :=
  fun _ m => m I

theorem from_labels {Y : Type*} [MeasurableSpace Y] {g : Cloud E → Y}
    (h : ∀ (I : Type) [Fintype I], Measurable (fun x : I → E => g (pack x))) :
    Measurable g := fun _ m I _ => h I m

omit [MeasurableSpace E] in
theorem choose_labels (x : Cloud E) :
    ∃ w : x.pts → E, pack w = x := by
  refine ⟨Subtype.val,?_⟩
  ext z
  simp [pack,Unordered.atoms]

omit [MeasurableSpace E] in
theorem subset_pack {I : Type} [Fintype I] (x : I → E) (s : Finset I) :
    (⟨s.image x⟩ : Cloud E) = pack (fun i : s => x i) := by
  ext z
  simp [pack,Unordered.atoms]

def join (c a : Cloud E) := (⟨c.pts ∪ a.pts⟩ : Cloud E)
omit [MeasurableSpace E] in
theorem pack_join {I J : Type} [Fintype I] [Fintype J] (x : I → E) (y : J → E) :
    join (pack x) (pack y) = pack (Sum.elim x y) := by
  ext a
  simp [join,pack,Unordered.atoms,Sum.exists]

theorem pack_meas {Y : Type*} [MeasurableSpace Y] {I : Type} [Fintype I] {x : Y → I → E}
    (h : ∀ i, Measurable (fun y => x y i)) : Measurable (fun y => pack (x y)) :=
  (m_pack _).comp (Measurable.of_eval h)

theorem join_meas {Y : Type*} [MeasurableSpace Y] {I J : Type} [Fintype I] [Fintype J]
    {x : Y → I → E} {y : Y → J → E} (h : Measurable x) (k : Measurable y) :
    Measurable (fun w => join (pack (x w)) (pack (y w))) := by
  simp_rw [pack_join]
  apply pack_meas
  rintro (i|j)
  · exact (measurable_pi_apply i).comp h
  · exact (measurable_pi_apply j).comp k

theorem join_fixed (c : Cloud E) : Measurable (join c) := by
  obtain ⟨w,e⟩ := choose_labels c
  apply from_labels
  intro I _
  rw [←e]
  exact join_meas (x:=fun _ => w) (y:=id) measurable_const measurable_id

def M₂ (f : Cloud E → Cloud E → ℝ≥0∞) :=
  ∀ (I J : Type) [Fintype I] [Fintype J], Measurable fun w : (I → E) × (J → E) =>
    f (pack w.1) (pack w.2)

def M₃ (f : Cloud E → Cloud E → Cloud E → ℝ≥0∞) :=
  ∀ (I J H : Type) [Fintype I] [Fintype J] [Fintype H],
    Measurable fun w : (I → E) × (J → E) × (H → E) =>
      f (pack w.1) (pack w.2.1) (pack w.2.2)

theorem M₂.left {f : Cloud E → Cloud E → ℝ≥0∞} (m : M₂ f) (x : Cloud E) :
    Measurable (f x) := by
  obtain ⟨w,e⟩ := choose_labels x
  apply from_labels
  intro I _
  rw [←e]
  exact (m _ I).comp (measurable_const (a:=w) |>.prodMk measurable_id)

theorem M₂.symm {f : Cloud E → Cloud E → ℝ≥0∞} (m : M₂ f) :
    M₂ (fun x y => f y x) := fun I J _ _ => (m J I).comp measurable_swap

theorem M₃.right {f : Cloud E → Cloud E → Cloud E → ℝ≥0∞} (m : M₃ f) (c : Cloud E) :
    M₂ (f c) := by
  obtain ⟨w,e⟩ := choose_labels c
  intro I J _ _
  rw [←e]
  exact (m _ I J).comp (measurable_const (a:=w) |>.prodMk measurable_id)

theorem M₃.flip {f : Cloud E → Cloud E → Cloud E → ℝ≥0∞} (m : M₃ f) :
    M₃ (fun c x y => f c y x) :=
  fun I J H _ _ _ => (m I H J).comp (measurable_fst.prodMk (measurable_swap.comp measurable_snd))

theorem M₃.times {f : Cloud E → Cloud E → Cloud E → ℝ≥0∞}
    (m : M₃ f) {g h : Cloud E → ℝ≥0∞} (mg : Measurable g) (mh : Measurable h) :
    M₃ (fun c x y => g (join c x) * (f c x y * h (join c y))) :=
  fun I J H _ _ _ =>
    (mg.comp (join_meas measurable_fst (measurable_fst.comp measurable_snd))).mul
      ((m I J H).mul (mh.comp (join_meas measurable_fst (measurable_snd.comp measurable_snd))))

def gas (μ : Measure E) : Measure (Cloud E) :=
  Measure.sum fun n : ℕ => (n.factorial:ℝ≥0∞)⁻¹ • (Unordered.tuples μ (Fin n)).map pack

theorem gas_integral (μ : Measure E) {f : Cloud E → ℝ≥0∞} (m : Measurable f) :
    (∫⁻ x, f x ∂gas μ) = Unordered.integral μ (fun s => f ⟨s⟩) := by
  rw [gas,lintegral_sum_measure]
  apply tsum_congr
  intro n
  rw [lintegral_smul_measure,lintegral_map m (m_pack _),smul_eq_mul]
  rfl

instance gas_fin (μ : Measure E) [IsFiniteMeasure μ] : IsFiniteMeasure (gas μ) := by
  constructor
  rw [gas,Measure.sum_apply _ MeasurableSet.univ]
  have t := (summable_pow_div_factorial (μ.real Set.univ)).tsum_ofReal_ne_top
  apply lt_of_eq_of_lt _ t.lt_top
  apply tsum_congr
  intro n
  rw [Measure.smul_apply,Measure.map_apply (m_pack _) MeasurableSet.univ,Set.preimage_univ,
    smul_eq_mul,Unordered.tuples,Measure.pi_univ,prod_const,card_univ,Fintype.card_fin,
    div_eq_inv_mul,ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_inv_of_pos (by positivity),
    ENNReal.ofReal_natCast,ENNReal.ofReal_pow (by positivity),measureReal_def,
    ENNReal.ofReal_toReal (measure_ne_top _ _)]

end Cloud
end SunHu.Evo

