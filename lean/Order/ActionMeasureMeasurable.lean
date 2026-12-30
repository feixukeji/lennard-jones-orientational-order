import Order.ActionMeasureDefs

/-! Joint measurability on the centre and the marked sample. The coefficient
vanishes wherever either of the masked functions is evaluated off its sector. -/
noncomputable section
open LJ Set MeasureTheory Filter Topology
open scoped Classical ENNReal
namespace Orient.Evo.ActionMeasure
open Concrete Swap.Jet
open Dyn (Many RealBorel masked)

variable {a : Params} {U V : Correction} {j : ℕ} {p : Period} {C D X : Cloud}
  {t : ℝ} {w : Cloud → ℝ} {α : Type} [MeasurableSpace α] {z : α → Plane} {A : α → Cloud}

lemma Data.coeff_meas (h : Data a U j p) (hx : (run a U).sectorOK j p (C ∪ D))
    (f : (run a U).labels j C) (mz : Measurable z) (ma : Many A) (t : ℝ) :
    Measurable fun i => (run a U).coeff j p (z i) t C D f.val (A i) id := by
  let r := run a U
  let ν := fun i => (z i,C,f.val)
  have mc : Many (fun _ : α => C) := Many.const C
  have md : Many (fun _ : α => D) := Many.const D
  have mf : Measurable (fun _ : α => f.val) := measurable_const
  have reg := (h.input.1 j le_rfl).1
  have k := Dyn.kernel_measurable h.valid h.tau reg h.radius p
  have inside : MeasurableSet {i | ∀ b ∈ A i, b.1 ∈ r.polygon j p (ν i)} :=
    ma.list.all fun _ m => k.polygon _ mz mc mf m.fst
  have refill : Measurable fun i => r.refill j p (ν i) D :=
    Dyn.selection_meas a r.spacing j p false mz mc mf md
  have g := Dyn.gamma_meas (Dyn.bit_meas h.valid h.tau U p) j z mf mc ma
  have localH_meas : Measurable fun i => r.localH j p (ν i) D := by
    have e : (fun i => r.localH j p (ν i) D) =
        fun i => localH a (fun n => Dyn.clipped a (r.U n)) j p (ν i) D :=
      funext fun _ => Dyn.local_clip h.valid.2.2.1 h.radius hx.1 r.U f.val _
    rw [e]
    exact Dyn.clipped_meas (W := r.U) reg p mz mc (fun _ => f.val) md
  have exit := Dyn.exit_meas a U j p (mc.union ma)
  simp only [Swap.coeff_id (Swap.sector_sub hx Finset.subset_union_left)
    (Swap.sector_sub hx Finset.subset_union_right) f]
  refine Measurable.ite inside ?_ measurable_const
  exact (((((k.old _ mz mc mf ma).const_mul _).mul (k.cutoff_meas mz mc mf)).mul refill).mul g).mul
    (localH_meas.sub ((exit.sub_const _).const_mul t)).exp

lemma masked_energy_meas {r : Run} (η : 0 < r.a.η)
    (mv : RealBorel (masked r j p (V p))) : RealBorel (masked r j p (energy r p V)) := by
  let E := fun Y => if separated p r.a.η Y ∧ Dyn.inCell p Y then
    p.energy r.a.w.m r.a.w.n (points Y) else 0
  have e : masked r j p (energy r p V) =
      masked r j p (fun Y => -r.a.β * E Y + masked r j p (V p) Y) := by
    funext Y
    by_cases hy : r.sectorOK j p Y
    · simp only [masked,hy,↓reduceIte,E,hy.1,Dyn.in_cell hy,and_self,energy]
    simp only [masked,hy,↓reduceIte]
  rw [e]
  exact Dyn.masked_meas fun _ _ _ m =>
    ((Dyn.masked_energy r.a.w p r.a.η η m).const_mul _).add (mv _ m)

lemma Data.contribution_meas (h : Data a U j p)
    (hx : (run a U).sectorOK j p (C ∪ D)) (hd : Disjoint C D)
    (f : (run a U).labels j C) (mv : RealBorel (masked (run a U) j p (V p)))
    (mw : RealBorel (masked (run a U) j p w)) (t : ℝ) :
    let r := run a U
    Measurable fun x : ChangeSample r j => contribution r j p t V w C D f.val x.1 (cloud x.2) := by
  intro r
  let Y := fun x : ChangeSample r j => C ∪ cloud x.2
  have ma : Many (fun x : ChangeSample r j => cloud x.2) := Dyn.draw_many.comp measurable_snd
  have my : Many Y := (Many.const C).union ma
  have mc := h.coeff_meas hx f measurable_fst ma t
  have me := masked_energy_meas h.valid.2.2.1 mv _ my
  have mabs := continuous_abs.measurable.comp mc
  have b := (mabs.mul (me.sub_const (energy r p V (C ∪ D))).exp).mul (mw _ my)
  convert b using 1
  funext x
  by_cases eq : (run a U).coeff j p x.1 t C D f.val (cloud x.2) id = 0
  · simp only [contribution,r,Pi.mul_apply,Function.comp_apply,eq,abs_zero,zero_mul]
  have hy := sector_of_coeff (central a U j p) hx hd (sample_colours x.2) eq
  simp only [contribution,Y,r,Pi.mul_apply,Function.comp_apply,masked,hy,↓reduceIte]

lemma Data.term_meas (h : Data a U j p)
    (hx : (run a U).sectorOK j p (C ∪ D)) (hd : Disjoint C D)
    (f : (run a U).labels j C) (mw : RealBorel (masked (run a U) j p w)) (t : ℝ) :
    Measurable (actionTerm (run a U) j p t w C D f.val) := by
  have mv : RealBorel (masked (run a U) j p ((run a U).U j p)) :=
    Dyn.flow_meas (h.input.1 j le_rfl).1 h.low
  exact Measurable.ite (measurable_fst p.domain_measurable)
    (h.contribution_meas hx hd f mv mw t) measurable_const

lemma mass_eq {r : Run} {f : Patch}
    (m : Measurable fun x : ChangeSample r j => contribution r j p t V w C D f x.1 (cloud x.2))
    (z : Plane) :
    mass r j p t V w C D f z = ∫⁻ x, ENNReal.ofReal (contribution r j p t V w C D f z (cloud x))
      ∂reference (r.a.topBit j+1) p.domain := by
  symm
  apply reference_eq (k := r.a.topBit j+1) (B := p.domain)
    (f := fun A => ENNReal.ofReal (contribution r j p t V w C D f z A))
  exact (m.comp (measurable_prodMk_left (x := z))).ennreal_ofReal

lemma Data.mass_meas (h : Data a U j p)
    (hx : (run a U).sectorOK j p (C ∪ D)) (hd : Disjoint C D)
    (f : (run a U).labels j C) (mv : RealBorel (masked (run a U) j p (V p)))
    (mw : RealBorel (masked (run a U) j p w)) (t : ℝ) :
    Measurable (mass (run a U) j p t V w C D f.val) := by
  have m := h.contribution_meas hx hd f mv mw t
  have : IsFiniteMeasure (reference ((run a U).a.topBit j+1) p.domain) :=
    reference_finite _ p.domain_lt_top.ne
  rw [funext (mass_eq m)]
  exact Measurable.lintegral_prod_right' m.ennreal_ofReal

lemma Data.incoming_meas (h : Data a U j p) (hx : (run a U).sectorOK j p X)
    (mv : RealBorel (masked (run a U) j p (V p))) (t : ℝ) :
    Measurable fun z => (run a U).incoming j p z t X [] V := by
  simp only [incoming_sum]
  refine Finset.measurable_fun_sum _ fun D hD => ?_
  have : Finite ((run a U).labels j (X \ D)) := labels_finite ..
  have ok : (run a U).sectorOK j p (X \ D ∪ D) := by
    rwa [Finset.sdiff_union_of_subset (Finset.mem_powerset.mp hD)]
  exact Measurable.tsum fun f => h.mass_meas ok Finset.sdiff_disjoint f mv
    (Dyn.masked_meas fun _ _ _ _ => measurable_const) t

lemma Data.centres (h : Data a U j p) (c : a.Cold) (hp : a.radius j ≤ p.L)
    (inflow : (run a U).Inflow j) (W : ℝ → Correction) (sol : solves (run a U) j W)
    (m : ∀ t ∈ Icc (0:ℝ) 1, RealBorel (masked (run a U) j p (W t p))) :
    Centres (run a U) j p W := by
  intro t ht X hx
  let r := run a U
  let L := ENNReal.ofReal (Real.exp (intensity r j p * t - (W t p X - r.U j p X)) * a.δ j)
  refine IntegrableOn.of_bound p.domain_lt_top
    (h.incoming_meas hx (m t ht) t).ennreal_toReal.aestronglyMeasurable L.toReal ?_
  filter_upwards [ae_restrict_mem p.domain_measurable] with z hz
  rw [Real.norm_eq_abs,abs_of_nonneg ENNReal.toReal_nonneg]
  have hc := central a U j p
  exact ENNReal.toReal_mono ENNReal.ofReal_ne_top (incoming_bound hc inflow hp hx ht hz
    (fun _ hy => (value_bound c hc inflow sol hp hy ht).2))

end Orient.Evo.ActionMeasure
