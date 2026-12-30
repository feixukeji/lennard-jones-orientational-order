import Order.VolumeRatesGamma

/-! Both normalizers use the same marked plane sample. The full domain
may be restricted to the folded disc before pulling back the measure. -/
noncomputable section
open LJ Set MeasureTheory Filter
open scoped Classical ENNReal
namespace Orient.Evo.Volume.Rates
open Concrete Swap.End Swap.Jet

variable {a : Params} {U : Correction} {j : ℕ} {p q : Period} {z : Plane}
  {C A : Cloud} {e : Plane ≃ᵢ Plane} {b : Bool} {f : Patch}

private lemma density_meas (d : FlowLocal.Data a U j p) (hi : (run a U).Input j)
    (ν : Channel) : Measurable fun x : Sample (a.topBit j+1) =>
      ENNReal.ofReal (newDensity (run a U) j p ν (cloud x)) :=
  Dyn.refill_meas d.valid (Dyn.bit_meas d.valid (by linarith only [d.small]) U p)
    (hi.1 j le_rfl).1 d.pos (measurable_const (a := ν.1)) (Dyn.Many.const ν.2.1)
      (measurable_const (a := ν.2.2)) Dyn.draw_many

private lemma confined_of_refill (d : FlowLocal.Data a U j p) (e : Plane ≃ᵢ Plane)
    (on' : (run a U).refill j p (Volume.view a j p (e z) C f) A ≠ 0) :
    ∀ x ∈ A, x.1 ∈ p.fold '' (e '' Metric.closedBall z (2*K₀ a*a.R j)) := by
  have s := d.selected (show Concrete.weight a (run a U).spacing j p
    (e z,down p C,repLabel a j p f) A false ≠ 0 from on')
  intro x hx
  have dom := s.ok.dom _ (Finset.mem_union_right _ hx)
  obtain ⟨v,hv⟩ := s.near x hx
  rw [e.image_closedBall]
  exact ⟨x.1+p.shift v,Metric.mem_closedBall.mpr (by rwa [dist_eq_norm]),
    (p.fold_add _ _).trans (p.fold_id dom)⟩

lemma zn_plane (d : FlowLocal.Data a U j p) (hi : (run a U).Input j)
    (e : Plane ≃ᵢ Plane) (z : Plane) (C : Cloud) (f : Patch) :
    let r := run a U
    let ν := Volume.view a j p (e z) C f
    r.Zn j p ν =
      ∫⁻ x, ENNReal.ofReal (newDensity r j p ν (down p (act e (cloud x))))
        ∂reference (a.topBit j+1) (Metric.closedBall z (2*K₀ a*a.R j)) := by
  intro r ν
  let k := a.topBit j+1
  let S := Metric.closedBall z (2*K₀ a*a.R j)
  let T := p.fold '' (e '' S)
  let g := fun x : Sample k => ENNReal.ofReal (newDensity r j p ν (cloud x))
  have mg : Measurable g := density_meas d hi ν
  have small : p.SmallWindow (e '' S) :=
    Samples.ball_small e (by linarith only [d.long,p.pos])
  have meas : MeasurableSet T := p.measurable_image
    (e.toHomeomorph.measurableEmbedding.measurableSet_image' measurableSet_closedBall)
  have mp := Samples.project_preserving k p e (show MeasurableSet S from measurableSet_closedBall) small
  rw [Zn_domain,← reference_eq (k := k) (B := p.domain)
    (f := fun B => ENNReal.ofReal (newDensity r j p ν B)) mg]
  calc
    (∫⁻ x, g x ∂reference k p.domain) =
        ∫⁻ x in Samples.confined k T, g x ∂reference k p.domain := by
      rw [← lintegral_indicator (Samples.confined_meas meas)]
      refine lintegral_congr fun x => ?_
      by_cases h : x ∈ Samples.confined k T
      · exact (indicator_of_mem h g).symm
      rw [indicator_of_notMem h]
      have off : r.refill j p ν (cloud x) = 0 := by
        by_contra on'
        exact h ((Samples.confined_iff x).mpr
          (confined_of_refill (z := z) (C := C) (f := f) d e on'))
      simp only [g,newDensity,off,zero_mul,ENNReal.ofReal_zero]
    _ = ∫⁻ x, g (Samples.project p e x) ∂reference k S := (mp.lintegral_comp mg).symm
    _ = _ := lintegral_congr fun x => by unfold g; rw [Samples.project_cloud]

lemma zn_match (d : Data a U j p q) (he : handed e b) (hz : z ∈ p.domain)
    (hw : e z ∈ q.domain) (hp : room p z C) (hq : room q z C) (lab : f ∈ labels a j C) :
    let r := run a U
    r.Zn j p (Volume.view a j p z C f) =
      r.Zn j q (Volume.view a j q (e z) (act e C) (twist a j e b f)) := by
  intro r
  have plain (X : Cloud) : act (IsometryEquiv.refl Plane) X = X :=
    (Finset.image_congr (g := id) (fun _ _ => rfl)).trans Finset.image_id
  have left := zn_plane d.left d.input (IsometryEquiv.refl Plane) z C f
  simp only [plain,show IsometryEquiv.refl Plane z = z from rfl] at left
  rw [left,zn_plane d.right d.input e z (act e C) (twist a j e b f)]
  refine lintegral_congr_ae ?_
  filter_upwards [Samples.ae_confined (a.topBit j+1) (S := Metric.closedBall z (2*K₀ a*a.R j))
    measurableSet_closedBall] with x inside
  have fits {s : Period} (ds : FlowLocal.Data a U j s) (h : room s z C) :
      room s z (C ∪ cloud x) := by
    intro y hy
    rcases Finset.mem_union.mp hy with m|m
    · exact h _ m
    rw [← dist_eq_norm]
    exact (Metric.mem_closedBall.mp (inside _ m)).trans (disc_fits ds)
  have scene : Scene a j p q z e b C (cloud x) f :=
    ⟨he,hz,hw,fits d.left hp,fits d.right hq,lab⟩
  exact congrArg ENNReal.ofReal (scene.density_eq d)

end Orient.Evo.Volume.Rates
