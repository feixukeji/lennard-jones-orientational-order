import Order.FlowMassBound

/-! All derivatives are taken with the marked integration sample fixed.
Rebasing gives one neighbourhood of the exterior valid for every sample. -/
noncomputable section
open LJ Set Filter Topology MeasureTheory
open scoped Classical
namespace Orient.Evo.Flow.Mass
open Concrete Swap.Jet

variable {a : Params} {U : Correction} {j : ℕ} {p : Period} {t : ℝ} {z : Plane}
  {C D Y : Cloud} {l : Swap.Word} {α : Type} [MeasurableSpace α]

private lemma partial_slices {g : α → Fun} {K : ℝ} (m : Slices g) (dom : Dom Y 8 g K)
    (len : l.length ≤ 8) (mem : ∀ o ∈ l, Allowed Y o) :
    Slices (fun x => Run.partials l (g x)) := by
  induction l with
  | nil => exact m
  | cons o l ih =>
    have hl : l.length < 8 := len
    obtain ⟨ho,al⟩ := List.forall_mem_cons.mp mem
    exact (ih hl.le al).diff ((dom l hl.le al).2 hl o ho)

lemma coeff_partial_meas (d : ActionMeasure.Data a U j p)
    (bound : coefficientBounds (run a U) j p) (hx : (run a U).sectorOK j p (C ∪ D))
    (dis : Disjoint C D) (f : (run a U).labels j C) (hz : z ∈ p.domain)
    (ht : t ∈ Icc (0:ℝ) 1) {B : α → Cloud} (ma : Dyn.Many B)
    (len : l.length ≤ 8) (mem : ∀ o ∈ l, Allowed (C ∪ D) o) :
    Measurable fun x => Run.partials l ((run a U).coeff j p z t C D f.val (B x)) id := by
  obtain ⟨K,_,control⟩ := bound
  let r := run a U
  let g := fun x => r.coeff j p z t C D f.val (B x)
  have near : ∀ᶠ u in 𝓝 (id : Map), (Measurable fun x => g x u) ∧
      ∀ x, Here (C ∪ D) u 8 (g x) K := by
    filter_upwards [sector_near hx d.valid.2.2.1] with u hu
    let f' : r.labels j (Run.move p u C) :=
      ⟨_,label_ready (hu.1.sub Finset.subset_union_left) f⟩
    let G := fun x => r.coeff j p z t (Run.move p u C) (Run.move p u D) f'.val (B x)
    have eq (x) : g x = G x ∘ rebase p (C ∪ D) u := Action.coeff_rebase hu.1 f (B x) z t
    have ok := Action.moved_sector hu.2
    constructor
    · simp only [eq,Function.comp_apply,rebase_self]
      exact d.coeff_meas ok f' (measurable_const (a := z)) ma t
    intro x
    rw [eq]
    apply Here.pull hu.1
    rw [show Run.move p u (C ∪ D) = Run.move p u C ∪ Run.move p u D from Finset.image_union ..]
    exact (control _ _ ok (hu.1.disjoint dis) z hz f' (B x) t ht).2.1.here
  have m : Slices g := near.mono fun _ h => h.1
  have dom : Dom (C ∪ D) 8 g K := dom_of_here (near.mono fun _ h => h.2)
  exact (partial_slices m dom len mem).self_of_nhds

lemma charge_meas (d : ActionMeasure.Data a U j p)
    (bound : coefficientBounds (run a U) j p)
    (mv : Dyn.RealBorel (Dyn.masked (run a U) j p ((run a U).flow j t p)))
    (hy : (run a U).sectorOK j p Y) (hz : z ∈ p.domain) (ht : t ∈ Icc (0:ℝ) 1)
    (len : l.length ≤ 8) (mem : ∀ o ∈ l, Allowed Y o) (i : Index) :
    Measurable fun x : Sample (a.topBit j+1) => charge (run a U) j p t z Y i l (cloud x) := by
  let r := run a U
  by_cases hi : fits r j Y i
  case neg =>
    simp only [charge,show ¬ fits (run a U) j Y i from hi,↓reduceIte]
    exact measurable_const
  let C := Y \ i.1
  let f : r.labels j C := ⟨i.2,hi.2⟩
  let H := ActionMeasure.energy r p (r.flow j t)
  have e : C ∪ i.1 = Y := Finset.sdiff_union_of_subset hi.1
  have ok : r.sectorOK j p (C ∪ i.1) := by rwa [e]
  have ma : Dyn.Many (fun x : Sample (a.topBit j+1) => cloud x) := Dyn.draw_many
  have mc := coeff_partial_meas d bound ok Finset.sdiff_disjoint f hz ht ma len (by rwa [e])
  have me := ActionMeasure.masked_energy_meas d.valid.2.2.1 mv _ ((Dyn.Many.const C).union ma)
  have m := (continuous_abs.measurable.comp mc).mul (me.sub_const (H Y)).exp
  convert m using 1
  funext x
  rw [charge,ite_eq_left hi]
  change |Run.partials l (r.coeff j p z t C i.1 f.val (cloud x)) id| * Real.exp (H (C ∪ cloud x) - H Y) =
    |Run.partials l (r.coeff j p z t C i.1 f.val (cloud x)) id| *
      Real.exp (Dyn.masked r j p H (C ∪ cloud x) - H Y)
  by_cases off : r.coeff j p z t C i.1 f.val (cloud x) id = 0
  · rw [partial_off bound hy hi.1 f hz ht len mem off,abs_zero,zero_mul,zero_mul]
  have target := Evo.support (central a U j p) hy (ActionMeasure.sample_colours x) off
  rw [Dyn.masked,ite_eq_left target]

end Orient.Evo.Flow.Mass
