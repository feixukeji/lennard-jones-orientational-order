import Order.BitCancellation
import Order.QuietRate
import Order.TriggerView

/-! Classify each old exit centre before integrating. Either it sees
one of the two pure ends, or every possible trigger in range is zero. -/
noncomputable section
open LJ Finset MeasureTheory
open scoped Classical
namespace Orient.Swap.Str
open Concrete

variable {a : Params} {U : Correction} {i j n : ℕ} {p q : Period} {ν : Channel}
  {x y u v : Seam} {both : Bool}

private lemma close_pair {z X Y : Plane} {b : ℝ}
    (hx : Close p z b (p.wrap X)) (hy : Close p z b (p.wrap Y)) :
    sepDist p X Y ≤ b+b := by
  obtain ⟨k,h⟩ := close_triangle (close_symm hy) hx
  rw [← p.sep_wrap]
  rw [add_sub_right_comm] at h
  exact (p.sep_le _ _ k).trans h

def priorCloud (r : Run) (j : ℕ) (p : Period) (ν : Channel) (e : Seam) :=
  End.down p (ringCloud r j p ν e)

lemma intensity_pair (c : End.Context a U j p q ν) (d : a.c ∈ Set.Ioc (0:ℝ) (1/100))
    (ht : a.τ ≤ 1/1000) (ij : i < j) (scale : 4*reach a i ≤ End.width a j)
    (inj : ∀ e ∈ (run a U).seams j p ν,
      Set.InjOn (seamField (run a U) j p ν e) ↑(Ring (a.R j)))
    (sep : ∀ e ∈ (run a U).seams j p ν, separated none a.η (ringCloud (run a U) j p ν e))
    (hw : 0 < width (a.R j) (n+1))
    (swap : Crossed (run a U) j p ν (n+1) both x y u v) (z : Plane) :
    let F := fun e => intensity a U i p (priorCloud (run a U) j p ν e) z
    F u + F v = F x + F y := by
  intro F
  let r := run a U
  let Y := seamField r j p ν
  let X := priorCloud r j p ν
  let active (e : Seam) (w : Lattice) := Close p z (reach a i) (p.wrap (Y e w))
  have hr := c.scale.1.trans (radius_ge c.num i)
  by_cases endpoint : ∃ e ∈ r.seams j p ν,
      ∃ w ∈ Ring (a.R j) \ midSet (a.R j), active e w
  · obtain ⟨t,hT,b,hb,hit⟩ := endpoint
    have visible (e) (he : e ∈ r.seams j p ν) (w) (mw : w ∈ Ring (a.R j)) (h : active e w) :
        endLabel (a.R j) b w := by
      refine end_near c hT he hb mw ((close_pair hit h).trans ?_)
      linarith only [scale,c.bounds.1,c.η]
    have valid (e) (he : e ∈ r.seams j p ν) : separated p a.η (X e) :=
      (ring_cloud c he).separation (sep e he)
    refine end_pair (R := a.R j) (r := r) (j := j) rfl hw swap b F ?_
    intro e he f hf agree
    have ag : Agree p z (reach a i) (X e) (X f) := agree_annulus
      (fun w mw h => agree w (visible _ he w mw h)) (fun w mw h => agree w (visible _ hf w mw h))
    have localEq := prelim_local c.test hr (spacing_range c.valid c.spaced ij.le) ag
      (valid e he) (valid f hf) (End.down_dom _ _) (End.down_dom _ _)
    change intensity a U i p (X e) z = intensity a U i p (X f) z
    simp only [intensity,localEq]
  have zero (e) (he : e ∈ r.seams j p ν) : F e = 0 := by
    refine quiet_rate c.test hr ?_ ?_
    · intro t mt
      obtain ⟨w,mw,rfl⟩ := mem_image.mp mt
      obtain ⟨b,_,rfl⟩ := mem_image.mp mw
      rfl
    intro t mt close
    obtain ⟨w,mw,rfl⟩ := mem_image.mp mt
    obtain ⟨b,mb,rfl⟩ := mem_image.mp mw
    have mid : b ∈ midSet (a.R j) := by
      by_contra miss
      exact endpoint ⟨e,he,b,mem_sdiff.mpr ⟨mb,miss⟩,close⟩
    exact wrapped_trigger c d ht ij scale he (inj e he) (mem_filter.mp mid).2 (ring_cloud c he)
  rw [zero _ swap.ha,zero _ swap.hb,zero _ swap.hx,zero _ swap.hy]

theorem rate_cancel (c : End.Context a U j p q ν) (d : a.c ∈ Set.Ioc (0:ℝ) (1/100))
    (ht : a.τ ≤ 1/1000) (scale : ∀ i < j, 4*reach a i ≤ End.width a j)
    (inj : ∀ e ∈ (run a U).seams j p ν,
      Set.InjOn (seamField (run a U) j p ν e) ↑(Ring (a.R j)))
    (sep : ∀ e ∈ (run a U).seams j p ν, separated none a.η (ringCloud (run a U) j p ν e))
    (hw : 0 < width (a.R j) (n+1))
    (swap : Crossed (run a U) j p ν (n+1) both x y u v) :
    let F := previous (run a U) j p ν
    F u + F v = F x + F y := by
  intro F
  let r := run a U
  let X := priorCloud r j p ν
  have expand (e) : F e =
      ∑ i ∈ range j, (∫ z in p.domain, intensity a U i p (X e) z)/(a.R i:ℝ)^2 := rfl
  rw [expand,expand,expand,expand,← sum_add_distrib,← sum_add_distrib]
  refine sum_congr rfl fun k hk => ?_
  have ij := mem_range.mp hk
  have int (e) : IntegrableOn (intensity a U k p (X e)) p.domain := intensity_int c.valid c.cold
  rw [← add_div,← add_div,← integral_add (int u) (int v),← integral_add (int x) (int y)]
  exact congrArg (· / (a.R k:ℝ)^2) (integral_congr_ae
    (.of_forall fun z => intensity_pair c d ht ij (scale k ij) inj sep hw swap z))

end Orient.Swap.Str
