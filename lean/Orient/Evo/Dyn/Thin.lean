import Orient.Evo.Dyn.Start

/-! The density used before installing the first colour. Regularity is used
only on strictly separated tuples. -/
noncomputable section
open LJ LJ.Local LJ.Exp Set MeasureTheory
open scoped Classical ENNReal
namespace Orient.Evo.Dyn

variable {r : Run} {p : Period} {n : ℕ}

def energyAt (p : Period) (m n' : ℝ) (x : Fin n → Plane) :=
  (1/2:ℝ) * ∑' i : Fin n, ∑' a : {a : Fin n × Lattice // a ≠ (i,0)},
    Gen.V m n' ‖x i - (x a.val.1 + p.shift a.val.2)‖

lemma energy_eq {S : Config} {x : Fin n → Plane} (hx : Function.Injective x)
    (h : p.central S = range x) (m n' : ℝ) :
    p.energy m n' S = energyAt p m n' x := by
  let e : Fin n ≃ p.central S := Equiv.ofBijective (fun i => ⟨x i,by rw [h]; exact ⟨i,rfl⟩⟩)
    ⟨fun i j t => hx (congrArg Subtype.val t),by
      rintro ⟨y,hy⟩
      rw [h] at hy
      obtain ⟨i,rfl⟩ := hy
      exact ⟨i,rfl⟩⟩
  unfold Period.energy energyAt
  rw [← e.tsum_eq]
  apply congrArg
  refine tsum_congr fun i => ?_
  let E := e.prodCongr (Equiv.refl Lattice)
  let d : {a : Fin n × Lattice // a ≠ (i,0)} ≃
      {a : p.central S × Lattice // a ≠ (e i,0)} :=
    E.subtypeEquiv fun a => not_congr (E.injective.eq_iff (a := a) (b := (i,0))).symm
  rw [← d.tsum_eq]
  rfl

lemma energy_measurable (p : Period) (m n' : ℝ) (n : ℕ) :
    Measurable (energyAt (n := n) p m n') := by
  unfold energyAt
  refine Measurable.const_mul (Measurable.tsum fun i => Measurable.tsum fun a => ?_) _
  unfold Gen.V
  fun_prop

lemma step_meas : Measurable step01 := by
  have d : Measurable stepFn :=
    Measurable.ite (measurableSet_lt measurable_const measurable_id)
      (by fun_prop) measurable_const
  exact d.div (d.add (d.comp (measurable_const.sub measurable_id)))

lemma dist_meas (p : Period) (i j : Fin n) :
    Measurable fun x : Fin n → Plane => sepDist p (x i) (x j) := by
  have a : Measurable (fun x : Fin n → Plane => x i) := measurable_pi_apply i
  have b : Measurable (fun x : Fin n → Plane => x j) := measurable_pi_apply j
  exact Measurable.iInf fun v => ((a.sub b).add_const (p.shift v)).norm

def hardAt (p : Period) (η : ℝ) (x : Fin n → Plane) :=
  Real.sqrt (∏ i, ∏ j ∈ Finset.univ.erase i, step01 ((sepDist p (x i) (x j)-η)/η))

lemma hard_measurable (p : Period) (η : ℝ) (n : ℕ) : Measurable (hardAt (n := n) p η) := by
  unfold hardAt
  exact (Finset.measurable_fun_prod _ fun i _ => Finset.measurable_fun_prod _ fun j _ =>
    step_meas.comp (((dist_meas p i j).sub_const η).div_const η)).sqrt

lemma bare_hard (p : Period) (η : ℝ) {x : Fin n → Plane} (hx : Function.Injective x) :
    hardFactor η p (bare x) = hardAt p η x := by
  have inj : Function.Injective (fun i => (x i,(∅:Bits))) := fun _ _ e => hx (congrArg Prod.fst e)
  rw [hardFactor,bare,hardAt,Finset.prod_image inj.injOn]
  apply congrArg Real.sqrt
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [← Finset.image_erase inj,Finset.prod_image inj.injOn]

def Safe (p : Period) (η : ℝ) (n : ℕ) :=
  {x : Fin n → Plane | ∀ i j, i ≠ j → η < sepDist p (x i) (x j)}

lemma safe_measurable (p : Period) (η : ℝ) (n : ℕ) : MeasurableSet (Safe p η n) := by
  simp only [Safe,ofPred_forall]
  exact .iInter fun i => .iInter fun j => .iInter fun _ =>
    measurableSet_lt measurable_const (dist_meas p i j)

lemma masked_measurable {α : Type} [MeasurableSpace α] {D : Set α} (hd : MeasurableSet D)
    {f : α → ℝ} (h : Measurable (fun a : D => f a)) : Measurable (D.indicator f) := by
  intro B hb
  have a : MeasurableSet (D ∩ f ⁻¹' B) := by
    have e : D ∩ f ⁻¹' B = (Subtype.val : D → α) '' (Subtype.val ⁻¹' (f ⁻¹' B)) := by
      rw [image_preimage_eq_inter_range,Subtype.range_coe,inter_comm]
    rw [e]
    exact (MeasurableEmbedding.subtype_coe hd).measurableSet_image' (h hb)
  by_cases b : (0:ℝ) ∈ B
  · convert a.union hd.compl using 1
    ext y
    by_cases t : y ∈ D <;> simp [t,b]
  convert a using 1
  ext y
  by_cases t : y ∈ D <;> simp [t,b]

def safeU (p : Period) (η : ℝ) (U : Correction) (x : Fin n → Plane) :=
  (Safe p η n).indicator (fun y => sector p U (fun _ => ∅) y Finset.univ) x

lemma safeU_measurable {η L : ℝ} {U : Correction} (reg : Regular η L U) (hp : L ≤ p.L)
    (n : ℕ) : Measurable (safeU (n := n) p η U) := by
  apply masked_measurable (safe_measurable _ _ _)
  apply Continuous.measurable
  have e : ContinuousOn (fun y => sector p U (fun _ => ∅) y Finset.univ) (Safe p η n) :=
    fun x hx => (reg.2.2 p (by rintro a h; cases h; exact hp) n x _ hx).continuousAt.continuousWithinAt
  exact continuousOn_iff_continuous_domRestrict.mp e

end Orient.Evo.Dyn
