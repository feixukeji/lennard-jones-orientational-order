import Order.VolumeCompareEvolution

/-! Remove the restriction on colours, then specialize the disc estimate
to equal frames or to an insertion across arbitrary isometric frames. -/
noncomputable section
open LJ Set
open scoped Classical
namespace Orient.Evo.Volume.Compare
open Concrete Thin

def Estimate (η L : ℝ) (V : Correction) (b : ℝ) :=
  ∀ d : Disc, L ≤ d.p.L → L ≤ d.q.L →
    ∀ k (x : Args k) (σ : Fin k → Bits) (o : Op k),
      (∀ i, x i ∈ Metric.closedBall d.z d.R) →
      (∀ i l, i ≠ l → η < ‖x i - x l‖) →
      (o.2 = none ∨ d.e = IsometryEquiv.refl Plane) →
      |difference d V x σ o| ≤ b * weight d (x o.1)

variable {η L b : ℝ} {V : Correction}

lemma uncut {a : Params} {U : Correction} {j : ℕ} {t : ℝ} (hu : a.Thin U) (hb : 1 < a.B)
    (h : ∀ d : Disc, a.radius j ≤ d.p.L → a.radius j ≤ d.q.L →
      control (run a U) j d ((run a U).flow j t) b) :
    Estimate a.η (a.radius j) ((run a U).flow j t) b := by
  intro d hp hq k x σ o ball sep op
  let τ := fun i => (σ i).filter (· ≤ a.topBit j)
  have eq (p : Period) : sector p ((run a U).flow j t) σ = sector p ((run a U).flow j t) τ := by
    funext y A
    unfold sector
    rw [flow_cut hu hb j t p, keep_sector]
  rw [difference, eq d.p, eq d.q]
  exact h d hp hq k x τ o ⟨ball, sep, fun _ _ m => (Finset.mem_filter.mp m).2, op⟩

theorem Estimate.first (h : Estimate η L V b) : FirstComparison η L V b := by
  intro p q hp hq z R S hr hs nested k x σ o ball sep
  have nn := (dist_nonneg (x := x o.1) (y := z)).trans (Metric.mem_closedBall.mp (ball o.1))
  let d : Disc := ⟨p,q,IsometryEquiv.refl Plane,z,R,S,nn,nested,hr,hs⟩
  have e := h d hp hq k x σ o ball sep (Or.inr rfl)
  rw [weight, mul_add, mul_one_div, mul_one_div] at e
  exact e

theorem Estimate.insertion (h : Estimate η L V b) : InsertComparison η L V := by
  refine ⟨2*b, ?_⟩
  intro p q hp hq R hr hs X a ha sep ball f
  let Y := insert a X
  have mem : a ∈ Y := Finset.mem_insert_self _ _
  have nn := (norm_nonneg _).trans (ball a mem)
  let d : Disc := ⟨p,q,f,0,R,R,nn,le_rfl,hr,hs⟩
  let e := Y.equivFin.symm
  let u := fun i => (e i).val
  let x := fun i => (u i).1
  let σ := fun i => (u i).2
  let i := e.symm ⟨a,mem⟩
  have inj : Function.Injective u := fun _ _ eq => e.injective (Subtype.ext eq)
  have hi : u i = a := by simp [u, i]
  have all : Finset.univ.image u = insert a X := by
    ext w
    rw [Finset.mem_image]
    exact ⟨fun ⟨l, _, hw⟩ => hw ▸ (e l).property,
      fun hw => ⟨e.symm ⟨w,hw⟩, Finset.mem_univ _, by simp [u]⟩⟩
  have left (A) : sector p V σ x A = value V p (A.image u) := by
    rw [value, Run.move, Finset.image_image]
    rfl
  have right (A) : sector q V σ (f ∘ x) A = value V q (act f (A.image u)) := by
    rw [value, Run.move, act, Finset.image_image, Finset.image_image]
    rfl
  have le := h d hp hq _ x σ (i,none)
    (fun l => mem_closedBall_zero_iff.mpr (ball _ (e l).property))
    (fun l m ne => sep _ (e l).property _ (e m).property (inj.ne ne)) (Or.inl rfl)
  change |mixed [(i,none)] (sector p V σ) x Finset.univ -
    mixed [(i,none)] (sector q V σ) (f ∘ x) Finset.univ| ≤
    b * (1/(1+R-‖x i-0‖)^4 + 1/(1+R-‖x i-0‖)^4) at le
  simpa only [mixed, left, right, Finset.image_erase inj, all, hi, Finset.erase_insert ha,
    show x i = a.1 from congrArg Prod.fst hi, sub_zero, mul_add, mul_one_div, two_mul, add_div]
    using le

end Orient.Evo.Volume.Compare
