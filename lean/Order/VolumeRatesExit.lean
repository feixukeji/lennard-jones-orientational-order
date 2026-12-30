import Order.VolumeRatesWeights
import Order.VolumeSamples

/-! A local insertion changes the exit integral only in a disc. The
folds of this disc on the two periods are compared before integration. -/
noncomputable section
open LJ Set MeasureTheory
open scoped Classical
namespace Orient.Evo.Volume.Rates
open Concrete Swap.End

variable {a : Params} {U : Correction} {j i : ℕ} {p q : Period} {z : Plane}
  {X C A : Cloud} {e : Plane ≃ᵢ Plane} {b : Bool} {f : Patch}

lemma four_percent (d : FlowLocal.Data a U j p) :
    35*K₀ a*a.R j ≤ 4*p.L/100 := by
  linarith only [d.long,p.pos]

lemma disc_small (d : FlowLocal.Data a U j p) :
    2*(35*K₀ a*a.R j) < p.L := by linarith only [four_percent d,p.pos]

lemma disc_fits (d : FlowLocal.Data a U j p) :
    2*K₀ a*a.R j ≤ 26*p.L/100 := by linarith only [d.long,p.pos]

lemma ball_small {R : ℝ} (hr : 2*R < p.L) : p.SmallWindow (Metric.closedBall z R) := by
  intro x hx y hy
  rw [← dist_eq_norm]
  exact (dist_triangle_right _ _ z).trans_lt (by
    linarith only [hr,Metric.mem_closedBall.mp hx,Metric.mem_closedBall.mp hy])

private def change (a : Params) (U : Correction) (i : ℕ) (p : Period) (C A : Cloud) (w : Plane) :=
  Swap.intensity a U i p (C ∪ A) w - Swap.intensity a U i p C w

private lemma change_off (d : FlowLocal.Data a U j p) (ij : i ≤ j)
    (s : FlowLocal.Selected a j p z C A f) {w : Plane}
    (hw : w ∈ p.domain \ p.fold '' Metric.closedBall z (35*K₀ a*a.R j)) :
    change a U i p C A w = 0 := by
  have loc : Swap.LocalChange p z (2*K₀ a*a.R j) (C ∪ A) C := by
    intro x hx
    have out : x ∉ A := fun m => hx (s.near _ m)
    simp [out]
  have ag : Swap.Agree p w (Swap.reach a i) (C ∪ A) C := by
    apply loc.outside
    rintro ⟨v,hv⟩
    refine hw.2 ⟨w+p.shift v,Metric.mem_closedBall.mpr ?_,(p.fold_add _ _).trans (p.fold_id hw.1)⟩
    rw [dist_eq_norm]
    linarith only [hv,d.reach_le ij,
      mul_nonneg (zero_le_one.trans (Swap.K_large a)) (Nat.cast_nonneg (α := ℝ) (a.R j))]
  have eq := Swap.prelim_local d.size.τ (d.one i) (Swap.spacing_range d.valid d.spaced ij)
    ag s.ok.sep (fun _ hx _ hy => s.ok.sep _ (Finset.mem_union_left _ hx)
      _ (Finset.mem_union_left _ hy)) s.ok.dom (fun _ hx => s.ok.dom _ (Finset.mem_union_left _ hx))
  simp only [change,Swap.intensity,eq,sub_self]

lemma exit_integral (d : FlowLocal.Data a U j p) (ij : i ≤ j)
    (s : FlowLocal.Selected a j p z C A f) :
    let r := run a U
    r.exitRate i p (C ∪ A) - r.exitRate i p C =
      (∫ w in Metric.closedBall z (35*K₀ a*a.R j), change a U i p C A (p.fold w)) /
        (a.R i:ℝ)^2 := by
  intro r
  let B := Metric.closedBall z (35*K₀ a*a.R j)
  have sub : p.fold '' B ⊆ p.domain := by rintro _ ⟨x,_,rfl⟩; exact p.fold_mem x
  have int (X) : IntegrableOn (Swap.intensity a U i p X) p.domain :=
    Swap.intensity_int d.valid d.cold
  change (∫ w in p.domain, Swap.intensity a U i p (C ∪ A) w)/(a.R i:ℝ)^2 -
    (∫ w in p.domain, Swap.intensity a U i p C w)/(a.R i:ℝ)^2 = _
  rw [← sub_div,← integral_sub (int _) (int _)]
  apply congrArg (· / (a.R i:ℝ)^2)
  change (∫ w in p.domain, change a U i p C A w) = _
  rw [setIntegral_eq_of_subset_of_forall_sdiff_eq_zero p.measurable_domain sub
    (fun _ hw => change_off d ij s hw)]
  have mp := p.preserving (show MeasurableSet B from measurableSet_closedBall)
    (ball_small (disc_small d))
  have m : IntegrableOn (change a U i p C A) p.domain := (int _).sub (int _)
  have meas := (m.mono_set sub).aestronglyMeasurable
  rw [← mp.map_eq] at meas ⊢
  exact integral_map mp.measurable.aemeasurable meas

lemma exit_match (d : Data a U j p q) (ij : i ≤ j) (he : handed e b)
    (hp : room p z (C ∪ A)) (hq : room q z (C ∪ A))
    (s : FlowLocal.Selected a j p z (down p C) (down p A) (repLabel a j p f))
    (s' : FlowLocal.Selected a j q (e z) (down q (act e C)) (down q (act e A))
      (repLabel a j q (twist a j e b f))) :
    let r := run a U
    r.exitRate i p (down p C ∪ down p A) - r.exitRate i p (down p C) =
      r.exitRate i q (down q (act e C) ∪ down q (act e A)) - r.exitRate i q (down q (act e C)) := by
  intro r
  rw [exit_integral d.left ij s,exit_integral d.right ij s']
  apply congrArg (· / (a.R i:ℝ)^2)
  let B := Metric.closedBall z (35*K₀ a*a.R j)
  let g := fun w => change a U i q (down q (act e C)) (down q (act e A)) (q.fold w)
  have emb : MeasurableEmbedding e := e.toHomeomorph.measurableEmbedding
  have mp := (Thin.iso_volume e).restrict_image_emb emb B
  have eq := mp.integral_comp emb g
  rw [show e '' B = Metric.closedBall (e z) (35*K₀ a*a.R j) from e.image_closedBall ..] at eq
  refine Eq.trans (setIntegral_congr_fun measurableSet_closedBall ?_) eq
  intro w hw
  have near : ‖w-z‖ ≤ 35*K₀ a*a.R j := by rwa [← dist_eq_norm,← Metric.mem_closedBall]
  have int (Y : Cloud) (m : Y ⊆ C ∪ A) :
      Swap.intensity a U i p (down p Y) (p.fold w) =
        Swap.intensity a U i q (down q (act e Y)) (q.fold (e w)) := by
    have pre := prelim_fold d ij he
      (Aligned.neighborhood (Aligned.sub hp m) (near.trans (four_percent d.left)))
      (Aligned.neighborhood (Aligned.sub hq m) (near.trans (four_percent d.right)))
    exact congrArg (fun x => a.κ*a.β*x/(1+x)) pre
  have whole := int (C ∪ A) (Finset.Subset.refl _)
  rw [act_union,down_union,down_union] at whole
  exact congrArg₂ (· - ·) whole (int C Finset.subset_union_left)

end Orient.Evo.Volume.Rates
