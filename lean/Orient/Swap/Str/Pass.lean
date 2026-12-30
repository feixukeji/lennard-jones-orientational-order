import Orient.Swap.Str.Entropy

/-! A single entropy and energy comparison. The type of a list can change
when an unordered core moves between the two systems. -/
noncomputable section
open MeasureTheory Set Filter Orient.Couple
namespace Orient.Swap.Str

structure Lists where
  space : Type
  measurable : MeasurableSpace space
  vol : @Measure space measurable
  finite : @IsFiniteMeasure space measurable vol

attribute [instance] Lists.measurable Lists.finite

variable {V : Finset Lattice} {M : ℝ} {L : Laws V M} {S : Slice L}

structure System (d : ℕ) extends Lists where
  energy : Vec d × space → ℝ
  meas : Measurable energy

variable {d : ℕ} {P : Measure (Vec d)}

def value (B : System d) (h : ℝ) (f : Fibre P B.vol) :=
  h + f.ent - ∫ z, B.energy z ∂f.law

structure Pass (S : Slice L) where
  old : System S.dim
  ideal : System S.dim
  plus : System S.dim
  minus : System S.dim
  f : Fibre (L.source.map S.project) old.vol
  g : Fibre (L.ideal.map S.project) ideal.vol
  ff : f.finite
  gf : g.finite
  fi : Integrable old.energy f.law
  gi : Integrable ideal.energy g.law
  perm : old.space × ideal.space → plus.space × minus.space
  preserves : MeasurePreserving perm (old.vol.prod ideal.vol) (plus.vol.prod minus.vol)

namespace Pass
variable (T : Pass S) (J : Plan S)

def start := value T.old S.h₀ T.f
def fresh := value T.ideal S.h₁ T.g

abbrev Space := (Vec S.dim × Vec S.dim) × (T.old.space × T.ideal.space)

def inputs := Fibre.pair T.f T.g (fst_mp J.marginals) (snd_mp J.marginals)

def fstIn : T.Space → Vec S.dim × T.old.space := Fibre.left Prod.fst
def sndIn : T.Space → Vec S.dim × T.ideal.space := Fibre.right Prod.snd
def fstOut : T.Space → Vec S.dim × T.plus.space :=
  Prod.map (mix S.multiplier) (Prod.fst ∘ T.perm)
def sndOut : T.Space → Vec S.dim × T.minus.space :=
  Prod.map (mix (-S.multiplier)) (Prod.snd ∘ T.perm)

lemma fst_in : MeasurePreserving T.fstIn (T.inputs J).law T.f.law :=
  Fibre.pair_left T.f T.g (fst_mp J.marginals) (snd_mp J.marginals)

lemma snd_in : MeasurePreserving T.sndIn (T.inputs J).law T.g.law :=
  Fibre.pair_right T.f T.g (fst_mp J.marginals) (snd_mp J.marginals)

structure Outputs where
  f : Fibre (J.joint.map (mix S.multiplier)) T.plus.vol
  g : Fibre (J.joint.map (mix (-S.multiplier))) T.minus.vol
  fst : MeasurePreserving T.fstOut (T.inputs J).law f.law
  snd : MeasurePreserving T.sndOut (T.inputs J).law g.law
  ff : f.finite
  gf : g.finite

def Outputs.left {T : Pass S} {J : Plan S} (O : Outputs T J) := value T.plus J.plus O.f
def Outputs.right {T : Pass S} {J : Plan S} (O : Outputs T J) := value T.minus J.minus O.g

theorem resample : ∃ O : Outputs T J,
    S.h₀ + T.f.ent + (S.h₁ + T.g.ent) ≤ J.plus + O.f.ent + (J.minus + O.g.ent) := by
  have := S.source.1
  have := prob_of_coupled J.marginals
  have h : (T.inputs J).finite ∧ (T.inputs J).ent = T.f.ent + T.g.ent :=
    Fibre.pair_entropy (fst_mp J.marginals) (snd_mp J.marginals) T.ff T.gf
  have h₁ : Measurable (mix S.multiplier) := by unfold mix; fun_prop
  have h₂ : Measurable (mix (-S.multiplier)) := by unfold mix; fun_prop
  obtain ⟨f,g,l,r,u,v,e⟩ := Fibre.rearrange h.1
    (h₁.measurePreserving J.joint) (h₂.measurePreserving J.joint) T.preserves
  rw [h.2] at e
  refine ⟨⟨f,g,l,r,u,v⟩,?_⟩
  change _ ≤ J.plus + f.ent + (J.minus + g.ent)
  linarith only [J.entropy,e]

/-- Deterministic exchange estimate on the joint sample. The lower bound
may depend on the channel. No bound on the mean output energies is assumed. -/
def Energy (rate tail : ℝ) :=
  ∃ b : ℝ, ∀ᵐ z ∂(T.inputs J).law,
    b ≤ T.plus.energy (T.fstOut z) ∧ b ≤ T.minus.energy (T.sndOut z) ∧
    T.plus.energy (T.fstOut z) + T.minus.energy (T.sndOut z) ≤
      T.old.energy (T.fstIn z) + T.ideal.energy (T.sndIn z) + rate*sqCost z.1 + tail

private lemma both {X : Type} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
    {f g h : X → ℝ} (mf : Measurable f) (mg : Measurable g) (i : Integrable h μ)
    {b : ℝ} (e : ∀ᵐ z ∂μ, b ≤ f z ∧ b ≤ g z ∧ f z+g z ≤ h z) :
    Integrable f μ ∧ Integrable g μ ∧ (∫ z, f z ∂μ) + (∫ z, g z ∂μ) ≤ ∫ z, h z ∂μ := by
  have p : Integrable f μ := by
    refine ((integrable_const |b|).add (i.sub (integrable_const b)).abs).mono'
      mf.aestronglyMeasurable ?_
    filter_upwards [e] with z a
    change ‖f z‖ ≤ |b| + |h z - b|
    rw [Real.norm_eq_abs]
    exact abs_le.mpr ⟨by linarith [neg_le_abs b,abs_nonneg (h z-b)],
      by linarith [le_abs_self (h z-b),abs_nonneg b]⟩
  have q : Integrable g μ := by
    refine ((integrable_const |b|).add (i.sub (integrable_const b)).abs).mono'
      mg.aestronglyMeasurable ?_
    filter_upwards [e] with z a
    change ‖g z‖ ≤ |b| + |h z - b|
    rw [Real.norm_eq_abs]
    exact abs_le.mpr ⟨by linarith [neg_le_abs b,abs_nonneg (h z-b)],
      by linarith [le_abs_self (h z-b),abs_nonneg b]⟩
  exact ⟨p,q,(integral_add p q).symm.le.trans (integral_mono_ae (p.add q) i
    (e.mono fun _ a => a.2.2))⟩

theorem one {rate tail : ℝ} (e : T.Energy J rate tail) :
    ∃ O : Outputs T J, Integrable T.plus.energy O.f.law ∧ Integrable T.minus.energy O.g.law ∧
      T.start + T.fresh ≤ O.left + O.right + (rate * cost J.joint + tail) := by
  obtain ⟨O,h⟩ := T.resample J
  have := S.source.1
  have := prob_of_coupled J.marginals
  have i := (T.fst_in J).integrable_comp_of_integrable T.fi
  have k := (T.snd_in J).integrable_comp_of_integrable T.gi
  have m := (T.inputs J).fst.integrable_comp_of_integrable
    (cost_integrable S.source.2.1 S.ideal.2.1 J.marginals)
  obtain ⟨b,hb⟩ := e
  obtain ⟨p,q,le⟩ := both (T.plus.meas.comp O.fst.measurable)
    (T.minus.meas.comp O.snd.measurable) (((i.add k).add (m.const_mul rate)).add
    (integrable_const tail)) (b := b) hb
  have u := (integrable_map_measure T.plus.meas.aestronglyMeasurable
    O.fst.measurable.aemeasurable).mpr p
  have v := (integrable_map_measure T.minus.meas.aestronglyMeasurable
    O.snd.measurable.aemeasurable).mpr q
  rw [O.fst.map_eq] at u
  rw [O.snd.map_eq] at v
  refine ⟨O,u,v,?_⟩
  have mc : Measurable (@sqCost S.dim) := by unfold sqCost; fun_prop
  erw [Fibre.pull O.fst T.plus.meas,Fibre.pull O.snd T.minus.meas,
    integral_add' ((i.add k).add (m.const_mul rate)) (integrable_const tail),
    integral_add' (i.add k) (m.const_mul rate),integral_add' i k,integral_const_mul,
    integral_const,probReal_univ,one_smul,Fibre.pull (T.fst_in J) T.old.meas,
    Fibre.pull (T.snd_in J) T.ideal.meas,Fibre.pull (T.inputs J).fst mc] at le
  unfold start fresh Outputs.left Outputs.right value cost
  linarith only [le,h]

end Pass
end Orient.Swap.Str
