import SunHu.Tiling

/-! §9.3. The last term of the two changes of variables controls every
measurable tail conditioning at once. -/
open LJ LJ.Local LJ.LowStatement MeasureTheory MeasurableSpace Set Filter Topology
open scoped ENNReal
noncomputable section
namespace SunHu

def cylinders : Set (Set Config) :=
  {A | MeasurableSet A ∧ ∃ r : ℝ, ∀ X Y, Agrees r X Y → (X ∈ A ↔ Y ∈ A)}

theorem cylinders_inter : IsPiSystem cylinders := by
  rintro A ⟨a,r,hr⟩ B ⟨b,s,hs⟩ _
  refine ⟨a.inter b,max r s,?_⟩
  intro X Y e
  exact and_congr (hr X Y (fun x hx => e x (hx.trans (le_max_left _ _))))
    (hs X Y (fun x hx => e x (hx.trans (le_max_right _ _))))

theorem cylinders_generate : (inferInstance : MeasurableSpace Config) =
    MeasurableSpace.generateFrom cylinders := by
  have m (n : ℕ) : Measurable[generateFrom cylinders] (fun S : Config => S.inn (Metric.closedBall 0 n)) := by
    intro A hA
    apply measurableSet_generateFrom
    refine ⟨Config.measurable_inn measurableSet_closedBall hA, n, ?_⟩
    intro X Y e
    have a : X.inn (Metric.closedBall 0 n) = Y.inn (Metric.closedBall 0 n) := by
      apply Config.ext'
      rw [Config.inn_carrier,Config.inn_carrier]
      ext x
      simp only [mem_inter_iff,mem_closedBall_zero_iff]
      by_cases h : ‖x‖ ≤ n
      · rw [e x h]
      · simp [h]
    exact iff_of_eq (congrArg (· ∈ A) a)
  have h : Measurable[generateFrom cylinders] (id : Config → Config) := by
    apply @Config.measurable_of_meas Config (generateFrom cylinders) id
    intro B hB
    have a (n : ℕ) : Measurable[generateFrom cylinders] (fun S : Config => S.meas (B ∩ Metric.closedBall 0 n)) := by
      have e := @Config.measurable_meas_set Config (generateFrom cylinders) _ (m n) (B:=fun _ => B) (measurable_snd hB)
      simp only [Config.meas_inn _ measurableSet_closedBall,Measure.restrict_apply hB] at e
      exact e
    have eq (X : Config) : X.meas B = ⨆ n : ℕ, X.meas (B ∩ Metric.closedBall 0 n) := by
      have inc : Monotone (fun n : ℕ => B ∩ Metric.closedBall (0:Plane) n) :=
        fun _ _ h => inter_subset_inter_right B (Metric.closedBall_subset_closedBall (by exact_mod_cast h))
      simpa only [←inter_iUnion,Metric.iUnion_closedBall_nat,inter_univ] using inc.measure_iUnion (μ:=X.meas)
    have e : (fun a => (id a : Config).meas B) =
        (fun a => ⨆ n : ℕ, a.meas (B ∩ Metric.closedBall 0 n)) := funext eq
    rw [e]
    exact Measurable.iSup a
  exact le_antisymm (fun A hb => h (t:=A) hb) (generateFrom_le fun _ h => h.1)

theorem cylinders_translate {A : Set Config} (h : A ∈ cylinders) (y : Plane) :
    Config.shift y ⁻¹' A ∈ cylinders := by
  obtain ⟨a,r,l⟩ := h
  refine ⟨Config.measurable_shift' _ a,r+‖y‖,?_⟩
  intro X Y e
  apply l
  simpa using e.shift (y:=-y) (u:=r) (by simp)

theorem stationary_extend {P : Measure Config} [IsFiniteMeasure P]
    (h : ∀ A ∈ cylinders, ∀ y, P (Config.shift y ⁻¹' A) = P A)
    (y : Plane) : P.map (Config.shift y) = P := by
  refine Measure.ext_of_generateFrom_of_iUnion cylinders (fun _ => Set.univ)
    cylinders_generate cylinders_inter (Set.iUnion_const _) ?_ (fun _ => measure_ne_top _ _) ?_
  · exact fun _ => ⟨MeasurableSet.univ,0,fun _ _ _ => Iff.rfl⟩
  · intro A ha
    rw [Measure.map_apply (Config.measurable_shift' y) ha.1,h A ha y]

/-- The symmetric work inequality requested from the cutoff maps in
§9.3. The two weights need only represent the shifted local event
on each unchanged tail slice. -/
def Work (P : Measure Config) : Prop :=
  ∀ A ∈ cylinders, ∀ y : Plane, ∀ δ : ℝ, 0 < δ →
  ∃ a b : Config → ℝ, Integrable a P ∧ Integrable b P ∧
    (∀ᵐ X ∂P, 0 < a X ∧ 0 < b X) ∧
    Integrable (fun X => |Real.log (a X) + Real.log (b X)|) P ∧
    (∫ X, |Real.log (a X) + Real.log (b X)| ∂P) ≤ δ ∧
    ∀ B : Set Config, MeasurableSet[tail] B →
      (∫ X in A ∩ B, a X ∂P) = (P.restrict B).real (Config.shift y ⁻¹' A) ∧
      (∫ X in A ∩ B, b X ∂P) = (P.restrict B).real (Config.shift (-y) ⁻¹' A)

theorem midpoint {P : Measure Config} [IsFiniteMeasure P]
    (h : Work P) {B A : Set Config} (mb : MeasurableSet[tail] B) (ha : A ∈ cylinders)
    (y : Plane) :
    2 * (P.restrict B).real A ≤ (P.restrict B).real (Config.shift y ⁻¹' A)
      + (P.restrict B).real (Config.shift (-y) ⁻¹' A) := by
  apply le_of_forall_pos_le_add
  intro δ hδ
  obtain ⟨a,b,ia,ib,pos,ic,small,change⟩ := h A ha y δ hδ
  let c X := |Real.log (a X) + Real.log (b X)|
  have bound : ∀ᵐ X ∂P, 2 ≤ a X + b X + c X := by
    filter_upwards [pos] with x hx
    unfold c
    linarith [Real.log_le_sub_one_of_pos (hx.1),Real.log_le_sub_one_of_pos hx.2,
      neg_le_abs (Real.log (a x) + Real.log (b x))]
  have v := integral_mono_ae (μ:=P.restrict (A∩B)) (integrable_const 2)
    ((ia.restrict.add ib.restrict).add ic.restrict) (ae_restrict_of_ae bound)
  have le := setIntegral_le_integral (s:=A∩B) ic
    (ae_of_all P fun _ => abs_nonneg _)
  change (∫ _ in A ∩ B, (2:ℝ) ∂P) ≤ ∫ x in A ∩ B, a x + b x + c x ∂P at v
  have iab : Integrable (fun x => a x + b x) P := ia.add ib
  unfold c at v
  rw [setIntegral_const,smul_eq_mul,integral_add iab.restrict ic.restrict,
    integral_add ia.restrict ib.restrict,(change B mb).1,(change B mb).2] at v
  rw [show (P.restrict B).real A = P.real (A ∩ B) by
      simp only [measureReal_def,Measure.restrict_apply ha.1]]
  linarith


theorem convex_bounded (f : ℕ → ℝ) (C : ℝ) (bound : ∀ n, f n ≤ C)
    (convex : ∀ n : ℕ, 2*f (n+1) ≤ f n + f (n+2)) :
    f 1 ≤ f 0 := by
  have step (n : ℕ) : f 1 - f 0 ≤ f (n+1)-f n := by
    induction n with
    | zero => exact le_rfl
    | succ n ih => linarith [convex n]
  have low (n : ℕ) : f 0+n*(f 1-f 0) ≤ f n := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Nat.cast_succ]
      linarith [step n]
  by_contra! big
  obtain ⟨n,hn⟩ := exists_nat_gt ((C-f 0)/(f 1-f 0))
  rw [div_lt_iff₀ (sub_pos.mpr big)] at hn
  linarith [bound n,low n]

theorem stationary_of_midpoint {P : Measure Config} [IsFiniteMeasure P]
    (mid : ∀ A ∈ cylinders, ∀ y : Plane,
      2*P.real A ≤ P.real (Config.shift y ⁻¹' A) + P.real (Config.shift (-y) ⁻¹' A)) :
    ∀ y : Plane, P.map (Config.shift y) = P := by
  have upper (A) (ha : A ∈ cylinders) (v : Plane) :
      P.real (Config.shift v ⁻¹' A) ≤ P.real A := by
    let f (n : ℕ) := P.real (Config.shift (n • v) ⁻¹' A)
    have b (n) : f n ≤ P.real Set.univ := measureReal_mono (subset_univ _)
    have m (n : ℕ) := mid _ (cylinders_translate ha ((n+1) • v)) v
    have cv (n : ℕ) : 2*f (n+1) ≤ f n + f (n+2) := by
      have step : Config.shift v ⁻¹' (Config.shift ((n+1) • v) ⁻¹' A) =
          Config.shift ((n+2) • v) ⁻¹' A := by
        ext X
        simp only [mem_preimage,Config.shift_shift]
        rw [succ_nsmul v (n+1),add_comm v]
      have back : Config.shift (-v) ⁻¹' (Config.shift ((n+1) • v) ⁻¹' A) =
          Config.shift (n • v) ⁻¹' A := by
        ext X
        simp only [mem_preimage,Config.shift_shift]
        rw [succ_nsmul,← add_assoc,neg_add_cancel_comm]
      specialize m n
      rw [step,back,add_comm (P.real _) (P.real _)] at m
      exact m
    have z : Config.shift 0 = id := funext fun X => X.shift_zero
    simpa only [f,zero_smul,one_smul,z,preimage_id] using convex_bounded f _ b cv
  apply stationary_extend
  intro A ha v
  apply (ENNReal.toReal_eq_toReal_iff' (measure_ne_top P _) (measure_ne_top P _)).mp
  change P.real _ = P.real A
  linarith [mid A ha v,upper A ha v,upper A ha (-v)]

theorem Work.stationary {P : Measure Config} [IsFiniteMeasure P] (h : Work P) :
    TailStationary P := fun _ mb => stationary_of_midpoint fun _ ha => midpoint h mb ha

/-- An alternative input used by a general translation theorem.
The implication includes the Gibbs conditioning, not merely stationarity of P. -/
theorem tail_of_all {p : Powers} {β μ : ℝ} {P : Measure Config}
    (r : ∀ Q, GibbsState p.m p.n β μ Q → Stationary Q)
    (g : GibbsState p.m p.n β μ P) : TailStationary P := by
  intro B mb z
  let := g.prob
  by_cases hb : P B = 0
  · simp [Measure.restrict_eq_zero.mpr hb]
  have a := (r _ (conditioned (p:=p) g mb hb)).shift z
  rw [given,Measure.map_smul _ (Config.measurable_shift' _).aemeasurable] at a
  have a' := congrArg (fun Q : Measure Config => P B • Q) a
  simp only [smul_smul,ENNReal.mul_inv_cancel hb (measure_ne_top _ _),one_smul] at a'
  exact a'

end SunHu

