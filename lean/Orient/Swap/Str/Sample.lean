import Orient.Swap.Str.Source
import Orient.Swap.Str.Ideal

/-! Assemble a strip sample out of the two full laws. The same lemma
applies after re-splitting the old periodic law at the preceding level. -/
noncomputable section
open MeasureTheory Set Filter Orient.Concrete
namespace Orient.Swap.Str

lemma projected_lp {V U : Finset Lattice} {h M : ℝ} {p : Profile V h}
    (F : White p) {P : Measure Patch} [IsProbabilityMeasure P]
    (b : BoundedOn P U M) (s : V ⊆ U) : MemLp id 2 (P.map F.project) := by
  rw [memLp_map_measure_iff aestronglyMeasurable_id F.measurable.aemeasurable]
  let L := F.coords.toLinearMap.toContinuousLinearMap
  refine MemLp.of_bound F.measurable.aestronglyMeasurable (‖L‖*|M|) ?_
  filter_upwards [b] with z hz
  refine (L.le_opNorm (restrict V z)).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg L))
  exact (pi_norm_le_iff_of_nonneg (abs_nonneg M)).mpr fun i =>
    (hz i (s i.property)).trans (le_abs_self M)

variable {d : ℕ}

structure Input (T : System d) (P : Measure (Vec d)) where
  law : Measure (Vec d × T.space)
  entropy : ℝ
  ent : FullEntropy (volume.prod T.vol) law entropy
  energy : Integrable T.energy law
  marginal : law.map Prod.fst = P

namespace Input
variable {T : System d} {P : Measure (Vec d)} (I : Input T P)

def score := I.entropy - ∫ z, T.energy z ∂I.law

structure Split where
  h : ℝ
  f : Fibre P T.vol
  ent : HasEntropy P h
  map : f.law = I.law
  finite : f.finite
  int : Integrable T.energy f.law
  value_eq : I.score = value T h f

def split (lp : MemLp id 2 P) : Split I :=
  Classical.choice (show Nonempty (Split I) by
    obtain ⟨h,f,b,m,k,t,e⟩ := disintegrate I.ent I.energy I.marginal lp
    exact ⟨h,f,b,m,k,t,e⟩)

theorem selected {p : Vec d × T.space → ℝ} {s : Set (Vec d × T.space)} {Z b : ℝ}
    (m : Measurable p) (n : ∀ x, 0 ≤ p x)
    (unit : (∫⁻ x, ENNReal.ofReal (p x) ∂volume.prod T.vol) = 1)
    (ms : MeasurableSet s) (fin : (volume.prod T.vol) s ≠ ⊤)
    (support : ∀ x, 0 < p x → x ∈ s ∧ b ≤ T.energy x ∧ p x ≤ Real.exp (-T.energy x-Z))
    (marginal : (Couple.weighted (volume.prod T.vol) p).map Prod.fst = P) :
    ∃ X : Input T P, X.law = Couple.weighted (volume.prod T.vol) p ∧ Z ≤ X.score := by
  obtain ⟨H,e,i,g⟩ := source_entropy m n unit T.meas ms fin support
  exact ⟨⟨_,H,e,i,marginal⟩,rfl,g⟩

theorem transformed {X : Type} [MeasurableSpace X] {μ R : Measure X} {H : ℝ}
    {E : X → ℝ} (h : FullEntropy μ R H) (i : Integrable E R)
    (chart : Chart μ R (volume.prod T.vol))
    (eq : ∀ᵐ z ∂R, T.energy (chart.f z) = E z - Real.log chart.jac)
    (marginal : (R.map chart.f).map Prod.fst = P) :
    ∃ Z : Input T P, Z.law = R.map chart.f ∧ Z.score = H-(∫ z, E z ∂R) := by
  have := h.prob
  obtain ⟨j,k⟩ := adjusted_energy chart i T.meas eq
  refine ⟨⟨_,_,change_chart h chart,j,marginal⟩,rfl,?_⟩
  simp only [score,k]
  ring

end Input

variable {r : Run} {j n k : ℕ} {both : Bool}
  {F : Coordinates r.a j (k+1) both}
  {sub : strips (r.a.R j) (k+1) both ⊆ region (r.a.R j) n}
  {L : FieldLaws r.a j n}

structure Experiment (F : Coordinates r.a j (k+1) both)
    (sub : strips (r.a.R j) (k+1) both ⊆ region (r.a.R j) n)
    (L : FieldLaws r.a j n) where
  old : System F.white.dim
  ideal : System F.white.dim
  plus : System F.white.dim
  minus : System F.white.dim
  x : Input old (L.source.map F.white.project)
  y : Input ideal (L.ideal.map F.white.project)
  perm : old.space × ideal.space → plus.space × minus.space
  preserves : MeasurePreserving perm (old.vol.prod ideal.vol) (plus.vol.prod minus.vol)
  avg : ∀ D ∈ F.blocks, (∫ z, ‖mean D z‖^2 ∂L.ideal) ≤ r.a.β*r.a.lam^2*(1+(↑(k+1:ℕ):ℝ))

namespace Experiment

variable (T : Experiment (r := r) F sub L)

def source : T.x.Split := by
  have := L.ps
  exact T.x.split (projected_lp F.white L.bs sub)

def fresh : T.y.Split := by
  have := L.pi
  exact T.y.split (projected_lp F.white L.bi sub)

def sample : Sample (r := r) F sub L :=
  ⟨T.source.h,T.fresh.h,T.source.ent,T.fresh.ent,T.avg,
    ⟨T.old,T.ideal,T.plus,T.minus,T.source.f,T.fresh.f,T.source.finite,T.fresh.finite,
      T.source.int,T.fresh.int,T.perm,T.preserves⟩⟩

lemma start : T.sample.pass.start = T.x.score := T.source.value_eq.symm
lemma ideal_value : T.sample.pass.fresh = T.y.score := T.fresh.value_eq.symm

lemma sources (J : Plan T.sample.slice) :
    MeasurePreserving T.sample.pass.fstIn (T.sample.pass.inputs J).law T.x.law ∧
    MeasurePreserving T.sample.pass.sndIn (T.sample.pass.inputs J).law T.y.law := by
  rw [← T.source.map,← T.fresh.map]
  exact ⟨T.sample.pass.fst_in J,T.sample.pass.snd_in J⟩

end Experiment
end Orient.Swap.Str
