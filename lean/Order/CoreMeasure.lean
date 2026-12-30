import Order.SeamOutput
import Order.ProjectedSupport
import Orient.Evo.Dyn.Reference
import Mathlib.MeasureTheory.Constructions.Polish.EmbeddingReal

/-! The same auxiliary measure is used for a transported core at both
periods. The empty core has a single point of mass one. -/
noncomputable section
open LJ LJ.Local MeasureTheory Set
open scoped Classical ENNReal
namespace Orient.Swap.Str
open Concrete

abbrev coreSpace (a : Params) (j : ℕ) := Evo.Dyn.Sample (a.topBit j+1)

def emptySample (k : ℕ) : Evo.Dyn.Sample k := ⟨⟨0,Fin.elim0⟩,Fin.elim0⟩

lemma empty_draw (k : ℕ) : Evo.Dyn.draw (emptySample k) = ∅ := by
  change Evo.Dyn.marks (Fin.elim0 : Fin 0 → Plane) (Fin.elim0 : Fin 0 → Evo.Dyn.Word k) = ∅
  simp [Evo.Dyn.marks]

lemma empty_reference (k : ℕ) :
    Evo.Dyn.refMeasure k ∅ = Measure.dirac (emptySample k) := by
  ext s hs
  rw [Evo.Dyn.refMeasure,Measure.sum_apply _ hs,tsum_eq_single (⟨0,Fin.elim0⟩ : Evo.Dyn.Tag k)]
  · have all : LJ.Exp.lb (Fin 0) ∅ = Set.univ := by ext x; simp [LJ.Exp.mem_lb]
    change ((↑(Nat.factorial 0):ℝ≥0∞)⁻¹ •
      ((volume.restrict (LJ.Exp.lb (Fin 0) ∅)).map (Sigma.mk
        (β := fun i : Evo.Dyn.Tag k => Fin i.1 → Plane) ⟨0,Fin.elim0⟩))) s = _
    rw [all,Measure.restrict_univ,volume_pi,Measure.pi_of_empty (x := Fin.elim0),
      Measure.map_dirac' (Evo.Dyn.tag_meas _) _,Nat.factorial_zero,Nat.cast_one,inv_one,one_smul]
    rfl
  rintro ⟨n,w⟩ ne
  cases n with
  | zero => exact (ne (by rw [Subsingleton.elim w (Fin.elim0 : Fin 0 → Evo.Dyn.Word k)])).elim
  | succ n =>
    have off : LJ.Exp.lb (Fin (n+1)) ∅ = ∅ := eq_empty_iff_forall_notMem.mpr fun _ h =>
      (LJ.Exp.mem_lb.mp h 0).elim
    dsimp only
    simp [off]

def coreWindow (r : Run) (j : ℕ) (p : Period) (ν : Channel) (o : Bool) : Set Plane :=
  if o then Metric.closedBall (centre (r.a.R j) p ν) (9*End.length r j) else ∅

def coreVol (r : Run) (j : ℕ) (p : Period) (ν : Channel) (o : Bool) :=
  Evo.Dyn.refMeasure (r.a.topBit j+1) (coreWindow r j p ν o)

lemma core_window_meas (r : Run) (j : ℕ) (p : Period) (ν : Channel) (o : Bool) :
    MeasurableSet (coreWindow r j p ν o) := by
  cases o <;> simp [coreWindow,measurableSet_closedBall]

instance core_finite (r : Run) (j : ℕ) (p : Period) (ν : Channel) (o : Bool) :
    IsFiniteMeasure (coreVol r j p ν o) := by
  have b : volume (coreWindow r j p ν o) ≠ ⊤ := by
    cases o
    · simp [coreWindow]
    exact measure_closedBall_lt_top.ne
  have m : Evo.Dyn.Borel (fun _ => 1) := fun _ _ _ _ => measurable_const
  have t := Evo.Dyn.reference_apply m (r.a.topBit j+1) (coreWindow r j p ν o)
  rw [lintegral_one] at t
  exact ⟨lt_top_iff_ne_top.mpr (t ▸ mass_bounded b (c := 1) (fun _ _ => by simp))⟩

instance sample_standard (k : ℕ) : StandardBorelSpace (Evo.Dyn.Sample k) := by
  let τ := Evo.Dyn.Tag k
  let : MeasurableSpace τ := ⊤
  have : DiscreteMeasurableSpace τ := ⟨fun _ => trivial⟩
  let E (i : τ) : (Fin i.1 → Plane) → τ × ℝ :=
    fun x => (i,embeddingReal (Fin i.1 → Plane) x)
  have h (i : τ) : MeasurableEmbedding (E i) :=
    (measurable_const.prodMk (measurable_embeddingReal (Fin i.1 → Plane))).measurableEmbedding
      (fun _ _ e => (measurableEmbedding_embeddingReal _).injective (congrArg Prod.snd e))
  let f (s : Evo.Dyn.Sample k) := E s.1 s.2
  have emb : MeasurableEmbedding f := by
    refine ⟨?_,Evo.Dyn.sample_meas (fun i => (h i).measurable),?_⟩
    · rintro ⟨i,x⟩ ⟨j,y⟩ eq
      have same : i = j := congrArg Prod.fst eq
      subst j
      rw [show x = y from (h i).injective eq]
    intro S hs
    have eq : f '' S = ⋃ i : τ, E i '' (Sigma.mk (β := fun j : τ => Fin j.1 → Plane) i ⁻¹' S) := by
      ext b
      simp only [Set.mem_iUnion,Set.mem_image,Set.mem_preimage]
      exact ⟨fun ⟨⟨i,x⟩,m,e⟩ => ⟨i,x,m,e⟩,fun ⟨i,x,m,e⟩ => ⟨⟨i,x⟩,m,e⟩⟩
    rw [eq]
    exact MeasurableSet.iUnion fun i => (h i).measurableSet_image' ((Evo.Dyn.tag_meas i) hs)
  obtain ⟨t,b,p⟩ := emb.measurableSet_range.standardBorel.polish
  let e := emb.equivRange
  refine ⟨⟨t.induced e, @BorelSpace.mk _ (t.induced e) _ ?_,
    @Equiv.polishSpace_induced _ _ t p e.toEquiv⟩⟩
  rw [borel_comap, ← BorelSpace.measurable_eq (α := Set.range f)]
  exact e.measurableEmbedding.comap_eq.symm

end Orient.Swap.Str
