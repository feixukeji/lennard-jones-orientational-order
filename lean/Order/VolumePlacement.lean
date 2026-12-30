import Order.VolumeAlignment

/-! Identify each label, deletion and retained coordinate with its
representative on a period. The reference index set lies in the plane. -/
noncomputable section
open LJ Set Filter Topology
open scoped Classical
namespace Orient.Evo.Volume.Aligned
open Concrete Swap.End Swap.Jet

variable {a : Params} {U : Correction} {j i : ℕ} {p q : Period} {C D A X : Cloud} {z : Plane}
  {e : Plane ≃ᵢ Plane} {b : Bool} {f : Patch} {r : Run}

lemma inj (h : fitsAt p z X) : Ready p X id := by
  intro x hx y hy eq
  obtain ⟨x',hx',rfl⟩ := Finset.mem_image.mp hx
  obtain ⟨y',hy',rfl⟩ := Finset.mem_image.mp hy
  have u := short_lift (p := p) (h x' hx')
  have v := short_lift (p := p) (h y' hy')
  exact add_right_cancel (u.symm.trans ((congrArg (liftAt p (p.fold z)) eq).trans v))

lemma fit_act (e : Plane ≃ᵢ Plane) :
    fitsAt p (e z) (act e X) ↔ fitsAt p z X := by
  constructor
  · intro h x hx
    have g := h (point e x) ((point_mem ..).mpr hx)
    simpa only [point,← dist_eq_norm,e.dist_eq] using g
  intro h x hx
  obtain ⟨u,m,rfl⟩ := Finset.mem_image.mp hx
  simpa only [← dist_eq_norm,e.dist_eq] using h u m

lemma room_act (e : Plane ≃ᵢ Plane) :
    room p (e z) (act e X) ↔ room p z X := by
  constructor
  · intro h x hx
    have g := h (point e x) ((point_mem ..).mpr hx)
    simpa only [point,← dist_eq_norm,e.dist_eq] using g
  intro h x hx
  obtain ⟨u,m,rfl⟩ := Finset.mem_image.mp hx
  simpa only [← dist_eq_norm,e.dist_eq] using h u m

lemma ready_act (h : fitsAt p z X) (e : Plane ≃ᵢ Plane) : Ready p X e := by
  intro x hx y hy eq
  have m {x} (hx : x ∈ X.image Prod.fst) : e x ∈ (act e X).image Prod.fst := by
    obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp hx
    exact Finset.mem_image_of_mem Prod.fst ((point_mem e u X).mpr hu)
  exact e.injective (inj ((fit_act e).mpr h) (m hx) (m hy) eq)

lemma project (p : Period) (e : Plane ≃ᵢ Plane) (X : Cloud) :
    Run.move p e X = down p (act e X) := by
  rw [down_rep,act,Finset.image_image]
  rfl

lemma axis_twice (a : Params) (j : ℕ) (e : Plane ≃ᵢ Plane) (b : Bool)
    {X : Cloud} (h : f ∈ labels a j X) :
    twist a j e.symm b (twist a j e b f) = f := by
  funext v
  by_cases m : v ∈ band a j
  · simp only [twist,ite_eq_left m,ite_eq_left ((band_axis ..).mpr m),StarTransport.axis_inv,
      e.symm_apply_apply]
  exact (ite_eq_right m).trans (h.2.2 _ m).symm

def spin (b : Bool) (i : Flow.Index) : Flow.Index := (i.1,i.2 ∘ axis b)

lemma spin_spin (b : Bool) (i : Flow.Index) : spin b (spin b i) = i := by
  refine Prod.ext rfl (funext fun v => ?_)
  simp [spin,StarTransport.axis_inv]

lemma spin_fits (b : Bool) {i : Flow.Index} (h : Flow.fits r j X i) :
    Flow.fits r j X (spin b i) := by
  have band (v) : axis b v ∈ r.band j ↔ v ∈ r.band j := band_axis b r.a j v
  refine ⟨h.1,fun u hu v hv eq => ?_,fun u hu => h.2.2.1 _ ((band u).mpr hu),
    fun u hu => h.2.2.2 _ (mt (band u).mp hu)⟩
  exact (show Function.Involutive (axis b) from StarTransport.axis_inv b).injective
    (h.2.1 ((band u).mpr hu) ((band v).mpr hv) eq)

lemma spin_image (b : Bool) (r : Run) (j : ℕ) (X : Cloud) :
    (Flow.indices r j X).image (spin b) = Flow.indices r j X := by
  ext i
  rw [Finset.mem_image]
  constructor
  · rintro ⟨i,h,rfl⟩
    exact Flow.mem_indices.mpr (spin_fits b (Flow.mem_indices.mp h))
  exact fun h => ⟨_,Flow.mem_indices.mpr (spin_fits b (Flow.mem_indices.mp h)),spin_spin b i⟩

def projectIndex (r : Run) (j : ℕ) (p : Period) (e : Plane ≃ᵢ Plane) (b : Bool)
    (i : Flow.Index) := Flow.movedIndex r j p e (spin b i)

lemma project_image (r : Run) (j : ℕ) (e : Plane ≃ᵢ Plane) (b : Bool) (h : fitsAt p z X) :
    (Flow.indices r j X).image (projectIndex r j p e b) = Flow.indices r j (down p (act e X)) := by
  rw [← project,← Flow.index_image r j (ready_act h e)]
  conv_rhs => rw [← spin_image b r j X,Finset.image_image]
  rfl

lemma project_inj (r : Run) (j : ℕ) (e : Plane ≃ᵢ Plane) (b : Bool) (h : fitsAt p z X) :
    InjOn (projectIndex r j p e b) ↑(Flow.indices r j X) := by
  intro i hi l hl eq
  have mem {i} (m : i ∈ Flow.indices r j X) : spin b i ∈ Flow.indices r j X :=
    Flow.mem_indices.mpr (spin_fits b (Flow.mem_indices.mp m))
  exact (show Function.Involutive (spin b) from spin_spin b).injective
    (Flow.index_inj r j (ready_act h e) (mem hi) (mem hl) eq)

lemma label_eq (r : Run) (j : ℕ) (p : Period) (e : Plane ≃ᵢ Plane) (b : Bool)
    (i : Flow.Index) :
    (projectIndex r j p e b i).2 = repLabel r.a j p (twist r.a j e b i.2) := by
  funext v
  change (if v ∈ band r.a j then p.wrap (e (i.2 (axis b v))) else 0) = _
  by_cases m : v ∈ band r.a j <;> simp [repLabel,twist,m]

lemma act_diff (e : Plane ≃ᵢ Plane) (X D : Cloud) :
    act e (X \ D) = act e X \ act e D := Finset.image_sdiff _ _ (point_inj e)

lemma unshift_total (h : fitsAt p z X) (a : Params) (l : ℕ → ℝ) (j : ℕ) :
    Concrete.total a l j p (p.fold z) (down p X) =
      ∑ A ∈ X.powerset, ∑' f : labels a j (X \ A),
        Concrete.weight a l j p (channelAt a j p z (X \ A) f.val) (down p A) true := by
  let r := run a 0
  have ready := inj h
  have pinj : InjOn (down p) ↑X.powerset := Finset.image_injOn_powerset_of_injOn ready.pairs
  rw [Concrete.total,show (down p X).powerset = X.powerset.image (down p) from Finset.powerset_image,
    Finset.sum_image pinj]
  refine Finset.sum_congr rfl fun A ha => ?_
  rw [show down p X \ down p A = down p (X \ A) from
    (Flow.move_diff ready (Finset.mem_powerset.mp ha)).symm]
  obtain ⟨E,eq⟩ := move_labels (r := r) (j := j) (ready.sub (C := X \ A) Finset.sdiff_subset)
  change (∑' f : r.labels j (Run.move p id (X \ A)),
    Concrete.weight a l j p (p.fold z,down p (X \ A),f.val) (down p A) true) = _
  rw [← E.tsum_eq]
  exact tsum_congr fun f => by rw [eq]; rfl

end Orient.Evo.Volume.Aligned
