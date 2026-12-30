import Order.FlowFarDefs

/-! A channel is indexed on the original large cloud. Transporting its
index is faithful on every subcloud, including for channels padded by zero. -/
noncomputable section
open LJ Set Filter Topology
open scoped Classical
namespace Orient.Evo.Flow.Far
open Concrete Swap.Jet

variable {a : Params} {U : Correction} {r : Run} {j : ℕ} {p : Period}
  {X Y A : Cloud} {u : Map} {i : Index} {z : Plane} {t : ℝ}

def channel (r : Run) (j : ℕ) (p : Period) (t : ℝ) (z : Plane) (A X : Cloud) (i : Index) (u : Map) :=
  if fits r j X i then r.coeff j p z t (X \ i.1) i.1 i.2 A u else 0

lemma fits_move (ready : Ready p X u) (sub : Y ⊆ X) (hi : fits r j X i) :
    fits r j (Run.move p u Y) (movedIndex r j p u i) ↔ fits r j Y i := by
  rw [← mem_indices,← index_image r j (ready.sub sub),Finset.mem_image,← mem_indices]
  constructor
  · rintro ⟨b,hb,e⟩
    have eq := index_inj r j ready (Mass.indices_mono sub hb) (mem_indices.mpr hi) e
    exact eq ▸ hb
  exact fun h => ⟨i,h,rfl⟩

lemma channel_move (ready : Ready p X u) (sub : Y ⊆ X) (hi : fits r j X i) :
    channel r j p t z A Y i u =
      channel r j p t z A (Run.move p u Y) (movedIndex r j p u i) id := by
  unfold channel
  rw [fits_move ready sub hi]
  by_cases fit : fits r j Y i
  · rw [ite_eq_left fit,ite_eq_left fit]
    have good : Ready p (Y \ i.1 ∪ i.1) u := by
      rw [Finset.sdiff_union_of_subset fit.1]
      exact ready.sub sub
    let f : r.labels j (Y \ i.1) := ⟨_,fit.2⟩
    simp only [movedIndex,← move_diff (ready.sub sub) fit.1]
    exact congrFun (Action.coeff_rebase good f A z t) u |>.trans
      (by rw [Function.comp_apply,rebase_self])
  rw [ite_eq_right fit,ite_eq_right fit]

-- The two unpadded coefficients agree even when some prescribed
-- deletions are absent from Y. In that case locality forces both to vanish.
lemma channel_local (q : FlowLocal.Data a U j p) (hx : (run a U).sectorOK j p X)
    (sub : Y ⊆ X) (ag : Swap.Agree p z (nearRadius a j) X Y) :
    channel (run a U) j p t z A Y i id = channel (run a U) j p t z A X i id := by
  let r := run a U
  unfold channel
  by_cases big : fits r j X i
  case neg =>
    have small : ¬ fits r j Y i := fun h => big (Mass.fits_mono sub h)
    rw [ite_eq_right small,ite_eq_right big]
  have cx := Swap.sector_sub hx (Finset.sdiff_subset (t := i.1))
  have cy := Swap.sector_sub (Swap.sector_sub hx sub) (Finset.sdiff_subset (t := i.1))
  have pair : FlowLocal.Pair a j p z (X \ i.1) (Y \ i.1) := by
    refine ⟨⟨cx.1,fun b m => (cx.2 b m).1⟩,⟨cy.1,fun b m => (cy.2 b m).1⟩,?_⟩
    intro b near
    simp only [Finset.mem_sdiff,ag b near]
  obtain ⟨eq,on'⟩ := pair.coeff q (D := i.1) (fun b hb => (hx.2 b (big.1 hb)).1) big.2 A t
  rw [ite_eq_left big,← eq]
  by_cases small : fits r j Y i
  · rw [ite_eq_left small]
  rw [ite_eq_right small]
  symm
  by_contra active
  obtain ⟨lab,_,near⟩ := on' active
  exact small ⟨fun b hb =>
    (ag b (FlowLocal.within (near b (Finset.mem_union_right _ hb)))).mp (big.1 hb),lab⟩

end Orient.Evo.Flow.Far
