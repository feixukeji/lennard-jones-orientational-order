import Order.FlowFarTransport

/-! The face comparison persists throughout an open chart. For a change
of one coordinate, use the face omitting that coordinate at both tuples. -/
noncomputable section
open LJ Set Filter Topology
open scoped Classical
namespace Orient.Evo.Flow.Far
open Concrete Swap.Jet Thin SectorSpace

variable {a : Params} {U : Correction} {r : Run} {j k : ℕ} {p : Period} {z : Plane}
  {x y : Args k} {σ : Fin k → Bits} {I J : Finset (Fin k)} {l : Fin k}
  {t : ℝ} {i : Index} {A : Cloud}

lemma sep_site (hz : z ∈ p.domain) (w : Plane) :
    sepDist p (p.wrap w) z = sepDist p w z := by
  rw [← p.sep_wrap w z,p.wrap_eq hz]

lemma outer_near (h : outer r j p z x l) : ∀ᶠ y in 𝓝 x, outer r j p z y l := by
  have cont : Continuous fun y : Args k => ‖x l - y l‖ :=
    (continuous_const.sub (continuous_apply l)).norm
  have small : ‖x l - x l‖ < sepDist p (x l) z - nearRadius r.a j := by
    simpa using sub_pos.mpr h
  filter_upwards [cont.continuousAt.eventually (gt_mem_nhds small)] with y hy
  change ‖x l - y l‖ < sepDist p (x l) z - nearRadius r.a j at hy
  unfold outer
  linarith only [hy,p.sep_triangle (x l) (y l) z,p.sep_le_norm (x l) (y l)]

lemma sites_agree (hz : z ∈ p.domain) (sub : J ⊆ I)
    (far : ∀ l ∈ I \ J, outer r j p z y l) (σ : Fin k → Bits) :
    Swap.Agree p z (nearRadius r.a j) (sites p σ y I) (sites p σ y J) := by
  intro b near
  refine ⟨?_,fun hb => Finset.image_mono _ sub hb⟩
  intro hb
  obtain ⟨l,hl,rfl⟩ := Finset.mem_image.mp hb
  refine Finset.mem_image_of_mem _ (show l ∈ J from ?_)
  by_contra out
  have le : sepDist p (p.wrap (y l)) z ≤ nearRadius r.a j := FlowLocal.close_dist near
  rw [sep_site hz] at le
  exact (far l (Finset.mem_sdiff.mpr ⟨hl,out⟩)).not_ge le

lemma delete_at (q : FlowLocal.Data a U j p) (hz : z ∈ p.domain)
    (hx : x ∈ domain (run a U) p k) (hy : y ∈ domain (run a U) p k)
    (col : coloured (run a U) j σ) (sub : J ⊆ I)
    (far : ∀ l ∈ I \ J, outer (run a U) j p z y l) :
    coeffAt (run a U) j p t x σ i z A J y = coeffAt (run a U) j p t x σ i z A I y := by
  let r := run a U
  let u := SectorPartials.record p x y
  have sub' : sites p σ x J ⊆ sites p σ x I := Finset.image_mono _ sub
  change channel r j p t z A (sites p σ x J) i u = channel r j p t z A (sites p σ x I) i u
  by_cases fit : fits r j (sites p σ x I) i
  case neg =>
    have off : ¬ fits r j (sites p σ x J) i := fun h => fit (Mass.fits_mono sub' h)
    rw [channel,channel,ite_eq_right off,ite_eq_right fit]
  have ix := SectorPartials.distinct q.valid.2.2.1 hx
  have iy := SectorPartials.distinct q.valid.2.2.1 hy
  have ready := (record_ready ix iy σ).sub (sites_sub p x σ I)
  rw [channel_move ready sub' fit,channel_move ready (Finset.Subset.refl _) fit,
    sites_move ix,sites_move ix]
  exact channel_local q (sites_ok hy col I) (Finset.image_mono _ sub) (sites_agree hz sub far σ)

lemma delete (q : FlowLocal.Data a U j p) (hz : z ∈ p.domain)
    (hx : x ∈ domain (run a U) p k) (col : coloured (run a U) j σ)
    (sub : J ⊆ I) (far : ∀ l ∈ I \ J, outer (run a U) j p z x l) :
    coeffAt (run a U) j p t x σ i z A J =ᶠ[𝓝 x] coeffAt (run a U) j p t x σ i z A I := by
  have stay := (I \ J).eventually_all.mpr fun l hl => outer_near (far l hl)
  filter_upwards [(domain_open _ _ _).mem_nhds hx,stay] with y hy fy
  exact delete_at q hz hx hy col sub fy

lemma skips (inj : Function.Injective (p.wrap ∘ x)) (out : l ∉ J) (v : Plane) :
    coeffAt r j p t x σ i z A J (Function.update y l v) = coeffAt r j p t x σ i z A J y := by
  let Y := sites p σ x J
  by_cases fit : fits r j Y i
  case neg => simp only [coeffAt,show ¬fits r j (sites p σ x J) i from fit,↓reduceIte]
  let f : r.labels j (Y \ i.1) := ⟨_,fit.2⟩
  have reads := Action.coeff_reads f A i.1 z t p
  rw [Finset.sdiff_union_of_subset fit.1] at reads
  simp only [coeffAt,show fits r j (sites p σ x J) i from fit,↓reduceIte]
  apply reads
  intro w hw
  obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp hw
  obtain ⟨m,hm,rfl⟩ := Finset.mem_image.mp hb
  have ne : m ≠ l := by rintro rfl; exact out hm
  simp only [SectorPartials.record_apply inj,Function.update_of_ne ne]

lemma replace (q : FlowLocal.Data a U j p) (hz : z ∈ p.domain)
    (hx : x ∈ domain (run a U) p k) (col : coloured (run a U) j σ)
    (far : outer (run a U) j p z x l) :
    let g := coeffAt (run a U) j p t x σ i z A
    ∀ᶠ y in 𝓝 x, ∀ᶠ v in 𝓝 (y l), g I (Function.update y l v) = g I y := by
  intro g
  have eq : g (I.erase l) =ᶠ[𝓝 x] g I := by
    refine delete q hz hx col (Finset.erase_subset _ _) fun m hm => ?_
    obtain ⟨mI,out⟩ := Finset.mem_sdiff.mp hm
    have e : m = l := Classical.byContradiction fun ne => out (Finset.mem_erase.mpr ⟨ne,mI⟩)
    rwa [e]
  filter_upwards [eq.eventuallyEq_nhds] with y ey
  have cont : Continuous fun v => Function.update y l v := continuous_const.update l continuous_id
  have lim : Tendsto (fun v => Function.update y l v) (𝓝 (y l)) (𝓝 y) := by
    simpa using cont.tendsto (y l)
  filter_upwards [lim.eventually ey] with v ev
  rw [← ev,← ey.eq_of_nhds]
  exact skips (SectorPartials.distinct q.valid.2.2.1 hx) (Finset.notMem_erase _ _) v

end Orient.Evo.Flow.Far
