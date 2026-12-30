import Order.VolumeRatesDefs
import Order.VolumeSamples

/-! Move the plane index first and project it onto each period afterwards.
The label is transported only on the band; all other entries stay zero. -/
noncomputable section
open LJ Set Filter Topology
open scoped Classical
namespace Orient.Evo.Volume.Aligned
open Concrete Swap.End Swap.Jet Thin Flow

variable {r : Run} {j k : ℕ} {p q : Period} {z : Plane} {t : ℝ}
  {x y : Args k} {σ : Fin k → Bits} {I : Finset (Fin k)} {i : Flow.Index}
  {e : Plane ≃ᵢ Plane} {b : Bool} {X Y A : Cloud}

def base (σ : Fin k → Bits) (x : Args k) (I : Finset (Fin k)) : Cloud :=
  I.image fun l => (x l,σ l)

abbrev full (σ : Fin k → Bits) (x : Args k) := base σ x Finset.univ

lemma base_sub (σ : Fin k → Bits) (x : Args k) (I : Finset (Fin k)) :
    base σ x I ⊆ full σ x := Finset.image_mono _ (Finset.subset_univ _)

lemma base_project (p : Period) (e : Plane ≃ᵢ Plane) (σ : Fin k → Bits)
    (x : Args k) (I : Finset (Fin k)) :
    Run.move p e (base σ x I) = sites p σ (e ∘ x) I := by
  rw [Run.move,base,Finset.image_image]
  rfl

lemma base_down (p : Period) (σ : Fin k → Bits) (x : Args k) (I : Finset (Fin k)) :
    down p (base σ x I) = sites p σ x I :=
  base_project p (IsometryEquiv.refl Plane) σ x I

def replace (x y : Args k) (u : Plane) : Plane :=
  if h : ∃ l, x l = u then y h.choose else u

lemma replace_apply (hx : Function.Injective x) (y : Args k) (l : Fin k) :
    replace x y (x l) = y l := by
  have hit : ∃ m, x m = x l := ⟨l,rfl⟩
  rw [replace,dite_eq_left hit,hx hit.choose_spec]

def updatePoint (x y : Args k) (a : Plane × Bits) := (replace x y a.1,a.2)

def updateIndex (r : Run) (j : ℕ) (x y : Args k) (i : Flow.Index) : Flow.Index :=
  (i.1.image (updatePoint x y),fun v => if v ∈ r.band j then replace x y (i.2 v) else 0)

lemma update_base (hx : Function.Injective x) (y : Args k) (σ : Fin k → Bits) (I) :
    (base σ x I).image (updatePoint x y) = base σ y I := by
  rw [base,Finset.image_image,base]
  exact Finset.image_congr fun l _ => Prod.ext (replace_apply hx y l) rfl

lemma update_inj (hx : Function.Injective x) (hy : Function.Injective y) (σ : Fin k → Bits) :
    InjOn (updatePoint x y) ↑(full σ x) := by
  intro a ha c hc eq
  obtain ⟨m,_,rfl⟩ := Finset.mem_image.mp ha
  obtain ⟨l,_,rfl⟩ := Finset.mem_image.mp hc
  have e := (Prod.mk.inj eq).1
  simp only [replace_apply hx] at e
  rw [hy e]

lemma update_fits (hx : Function.Injective x) (hy : Function.Injective y)
    (h : fits r j (full σ x) i) : fits r j (full σ y) (updateIndex r j x y i) := by
  have inj : InjOn (replace x y) ↑((full σ x).image Prod.fst) := by
    intro u hu v hv eq
    obtain ⟨_,hu',rfl⟩ := Finset.mem_image.mp hu
    obtain ⟨_,hv',rfl⟩ := Finset.mem_image.mp hv
    obtain ⟨m,_,rfl⟩ := Finset.mem_image.mp hu'
    obtain ⟨l,_,rfl⟩ := Finset.mem_image.mp hv'
    simp only [replace_apply hx] at eq
    rw [hy eq]
  have label (v) (m : v ∈ r.band j) : i.2 v ∈ (full σ x).image Prod.fst := by
    obtain ⟨a,ha,eq⟩ := h.2.2.1 _ m
    exact Finset.mem_image.mpr ⟨a,(Finset.mem_sdiff.mp ha).1,eq.symm⟩
  rw [show full σ y = (full σ x).image (updatePoint x y) from
    (update_base hx y σ Finset.univ).symm]
  refine ⟨Finset.image_mono _ h.1,?_,?_,fun _ out => ite_eq_right out⟩
  · intro v hv w hw eq
    simp only [updateIndex,ite_eq_left hv,ite_eq_left hw] at eq
    exact h.2.1 hv hw (inj (label _ hv) (label _ hw) eq)
  intro v hv
  obtain ⟨a,ha,eq⟩ := h.2.2.1 _ hv
  refine ⟨updatePoint x y a,?_,(ite_eq_left hv).trans (congrArg (replace x y) eq)⟩
  simp only [updateIndex]
  rw [← Finset.image_sdiff_of_injOn (update_inj hx hy σ) h.1]
  exact Finset.mem_image_of_mem _ ha

lemma project_update (hx : Function.Injective (p.wrap ∘ (e ∘ x)))
    (h : fits r j (full σ x) i) (b : Bool) (y : Args k) :
    movedIndex r j p (SectorPartials.record p (e ∘ x) (e ∘ y)) (projectIndex r j p e b i) =
      projectIndex r j p e b (updateIndex r j x y i) := by
  have ix : Function.Injective x := fun _ _ eq =>
    hx (congrArg (fun v => p.wrap (e v)) eq)
  have eq (u : Plane) (hu : u ∈ (full σ x).image Prod.fst) :
      p.wrap (SectorPartials.record p (e ∘ x) (e ∘ y) (p.wrap (e u))) =
        p.wrap (e (replace x y u)) := by
    obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hu
    obtain ⟨l,_,rfl⟩ := Finset.mem_image.mp ha
    simp only [replace_apply ix]
    exact record_wrap hx (e ∘ y) l
  refine Prod.ext ?_ (funext fun v => ?_)
  · change Run.move p _ (Run.move p e i.1) = Run.move p e (i.1.image (updatePoint x y))
    rw [Run.move,Run.move,Finset.image_image,Run.move,Finset.image_image]
    exact Finset.image_congr fun a ha => Prod.ext (eq a.1 (Finset.mem_image_of_mem _ (h.1 ha))) rfl
  by_cases hv : v ∈ r.band j
  · have hm : axis b v ∈ r.band j := (band_axis b r.a j v).mpr hv
    obtain ⟨a,ha,ea⟩ := h.2.2.1 _ hm
    simp only [projectIndex,movedIndex,spin,relabel,updateIndex,Function.comp_apply,
      ite_eq_left hv,ite_eq_left hm]
    exact eq _ (Finset.mem_image.mpr ⟨a,(Finset.mem_sdiff.mp ha).1,ea.symm⟩)
  exact (ite_eq_right hv).trans (ite_eq_right hv).symm

lemma move_coeff (hx : Function.Injective (p.wrap ∘ (e ∘ x)))
    (hy : Function.Injective (p.wrap ∘ (e ∘ y))) (hp : fitsAt p z (full σ x))
    (h : fits r j (full σ x) i) (b : Bool) (I : Finset (Fin k)) (A : Cloud) (w : Plane) (t : ℝ) :
    coeffAt r j p t (e ∘ x) σ (projectIndex r j p e b i) w A I (e ∘ y) =
      Far.channel r j p t w A (Run.move p e (base σ y I))
        (projectIndex r j p e b (updateIndex r j x y i)) id := by
  have fit := (Far.fits_move (ready_act hp e) (Finset.Subset.refl _) (spin_fits b h)).mpr
    (spin_fits b h)
  rw [full,base_project] at fit
  change fits r j (sites p σ (e ∘ x) Finset.univ) (projectIndex r j p e b i) at fit
  change Far.channel _ _ _ _ _ _ (sites p σ (e ∘ x) I) _ _ = _
  rw [Far.channel_move (record_ready hx hy σ) (sites_sub p (e ∘ x) σ I) fit,
    sites_move hx,base_project,project_update hx h]

lemma match_channels (rates : matchingRates r j) (lp : r.a.radius j ≤ p.L)
    (lq : r.a.radius j ≤ q.L) (he : handed e b)
    (hp : room p z (X ∪ A)) (hq : room q z (X ∪ A))
    (m : fits r j X i) (s : Y ⊆ X) (t : ℝ) :
    Far.channel r j p t (p.wrap z) (down p A) (down p Y) (movedIndex r j p id i) id =
      Far.channel r j q t (q.wrap (e z)) (down q (act e A)) (Run.move q e Y)
        (projectIndex r j q e b i) id := by
  have a := inj (small (sub hp Finset.subset_union_left))
  have c := ready_act (small (sub hq Finset.subset_union_left)) e
  have fit : fits r j Y (spin b i) ↔ fits r j Y i := by
    refine ⟨fun h => ?_,spin_fits b⟩
    simpa only [spin_spin] using spin_fits b h
  change Far.channel _ _ _ _ _ _ (Run.move p id Y) _ _ = _
  rw [Far.channel,Far.channel,Far.fits_move a s m,projectIndex,Far.fits_move c s (spin_fits b m),fit]
  by_cases hy : fits r j Y i
  · rw [ite_eq_left hy,ite_eq_left hy]
    have lab : i.2 ∈ labels r.a j (Y \ i.1) := hy.2
    have inc : Y \ i.1 ∪ i.1 ∪ A ⊆ X ∪ A := by
      rw [Finset.sdiff_union_of_subset hy.1]
      exact Finset.union_subset_union s (Finset.Subset.refl _)
    rw [wrap_fold,wrap_fold]
    have eq := rates p q lp lq e b he z _ _ A (sub hp inc) (sub hq inc) _ lab t
    rw [← project,← project,← label_eq r j q e b i] at eq
    simp only [movedIndex,spin,← move_diff (a.sub s) hy.1,
      ← move_diff (c.sub s) hy.1]
    exact eq
  rw [ite_eq_right hy,ite_eq_right hy]

end Orient.Evo.Volume.Aligned
