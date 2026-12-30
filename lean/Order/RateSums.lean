import Order.RateWeights
import Order.RateWindow
import Order.RateMixed

noncomputable section
open LJ LJ.Local Real Set MeasureTheory
open scoped Classical
namespace Orient.Swap.End
open Concrete

variable {a : Params} {U : Correction} {i j : ℕ} {L : ℝ} {z w : Plane} {X : Cloud}
  {p q b : Period} {l : ℕ → ℝ} {ν : Channel}

lemma RateCloud.total_sum (h : RateCloud L z X p) (a : Params) (l : ℕ → ℝ) (i : ℕ) (w : Plane) :
    total a l i p (p.fold w) (down p X) =
      ∑ A ∈ X.powerset, ∑' f : labels a i (X \ A),
        weight a l i p (channelAt a i p w (X \ A) f.val) (down p A) true := by
  rw [total,h.powerset_down.1,Finset.sum_image h.powerset_down.2]
  refine Finset.sum_congr rfl fun A m => ?_
  rw [h.down_sdiff (Finset.mem_powerset.mp m)]
  obtain ⟨e,he⟩ := (h.sub (Finset.sdiff_subset (t := A))).label_equiv a i
  rw [← e.tsum_eq]
  exact tsum_congr fun f => by rw [he]; rfl

lemma rate_prelim (h : RateCloud L z X p) (k : RateCloud L z X q)
    (hw : ‖w-z‖ ≤ 10*L) (ts : TestScale a) (hr : Rec.LargeR a)
    (mp : ∀ k ∈ Finset.Icc 1 (12*Nat.clog 2 (a.R i)), 0 < mesh a (a.R i) k)
    (hl : l i ∈ Ioc (0:ℝ) (K₀ a)) (d : reach a i ≤ L) (sep : separated none a.η X) :
    prelim a l i p (p.fold w) (down p X) = prelim a l i q (q.fold w) (down q X) := by
  let Y := keepBits (a.topBit i) X
  have near (x) (hx : x ∈ Y) : ‖x.1-z‖ ≤ 9*L := by
    obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp hx
    exact h.near u hu
  have P : RateCloud L z Y p := ⟨h.pos,h.large,near⟩
  have Q : RateCloud L z Y q := ⟨h.pos,k.large,near⟩
  have sy : separated none a.η Y := by
    intro x hx y hy ne
    obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hy
    exact sep u hu v hv (fun eq => ne (by rw [eq]))
  rw [prelim,prelim,RateCloud.keep_down,RateCloud.keep_down,P.total_sum,Q.total_sum]
  refine Finset.sum_congr rfl fun A m => tsum_congr fun f => ?_
  have eq : Y \ A ∪ A = Y := Finset.sdiff_union_of_subset (Finset.mem_powerset.mp m)
  exact rate_weight (eq.symm ▸ P) (eq.symm ▸ Q) hw ts hr mp hl d f.property
    (eq.symm ▸ sy) Finset.sdiff_disjoint

theorem Context.layout_prior (c : Context a U j p q ν)
    (scale : ∀ i < j, 4*reach a i ≤ width a j) (hr : Rec.LargeR a)
    (mp : ∀ i k, k ∈ Finset.Icc 1 (12*Nat.clog 2 (a.R i)) → 0 < mesh a (a.R i) k)
    {s : Parts} (hp : 100*length (run a U) j ≤ b.L)
    (h : Layout s b z a.η (width a j) (length (run a U) j)) :
    ∀ X ⊆ s.base, prior (run a U) j b X = prior (run a U) j p (down p (up b z X)) := by
  intro X sub
  let Y := up b z X
  let L := length (run a U) j
  have large : 100*L ≤ p.L := by
    refine le_trans ?_ c.hp
    change 100*((run a U).spacing j*a.R j) ≤ a.Lstar*a.R j
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by linarith only [c.scale.2.2.2.1,c.upper,c.pos])
      (Nat.cast_nonneg _)
  have dom : X ⊆ s.whole := by rw [← s.base_union]; exact sub.trans Finset.subset_union_left
  have sep : separated none a.η Y := up_sep (p := b)
    (fun _ hx _ hy => h.sep _ (dom hx) _ (dom hy)) z
  have undo : down b Y = X := down_up z (fun _ hx => h.dom _ (dom hx))
  have B : RateCloud L z Y b :=
    ⟨c.lp,hp,fun _ m => h.small _ (Finset.image_mono _ sub m)⟩
  have P : RateCloud L z Y p := ⟨c.lp,large,B.near⟩
  change prior _ _ b X = prior _ _ p (down p Y)
  rw [← undo]
  refine Finset.sum_congr rfl fun i m => ?_
  have ij := Finset.mem_range.mp m
  have r := c.scale.1.trans (radius_ge c.num i)
  have le := spacing_range c.valid c.spaced ij.le
  have reach_le : reach a i ≤ L := by linarith only [scale i ij,c.bounds.2,c.lp]
  rw [B.integral c.valid c.cold c.test r le sep reach_le,
    P.integral c.valid c.cold c.test r le sep reach_le]
  apply congrArg (· / (a.R i:ℝ)^2)
  apply setIntegral_congr_fun measurableSet_closedBall
  intro w mw
  have d : ‖w-z‖ ≤ 10*L := by rwa [← dist_eq_norm,← Metric.mem_closedBall]
  simp only [intensity,rate_prelim B P d c.test hr (mp i) le reach_le sep]

end Orient.Swap.End
