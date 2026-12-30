import Order.VolumeMoving
import Order.VolumeProductDefs
import Order.VolumeSourceGeometry
import Order.ShellBand

/-! Projection commutes with motion on an open neighbourhood of the
labelled cloud. For a deletion we use only the value at its centre. -/
noncomputable section
open LJ Set Filter Topology
open scoped Classical
namespace Orient.Evo.Volume.Aligned
open Concrete Swap.End Swap.Jet Thin Flow

variable {r : Run} {j k : ℕ} {p : Period} {u : Plane} {t : ℝ}
  {x : Args k} {σ : Fin k → Bits} {o : Op k} {i : Flow.Index}
  {d : Disc} {b : Bool} {A : Cloud}

lemma large_right (d : Disc) : 8*d.R ≤ d.q.L :=
  (mul_le_mul_of_nonneg_left d.nested (by norm_num : (0:ℝ) ≤ 8)).trans d.right

lemma close_pair (hp : 8*d.R ≤ p.L) {z w : Plane}
    (hz : z ∈ Metric.closedBall d.z d.R) (hw : w ∈ Metric.closedBall d.z d.R) :
    ‖z-w‖ ≤ p.L/4 := by
  rw [← dist_eq_norm]
  exact (dist_triangle_right z w d.z).trans (by
    linarith only [hp,Metric.mem_closedBall.mp hz,Metric.mem_closedBall.mp hw])

lemma depth_sample (hu : u ∈ common r.a j d) :
    Metric.closedBall u (nearRadius r.a j) ⊆ Metric.closedBall d.z d.R := by
  intro y hy
  refine Metric.mem_closedBall.mpr ((dist_triangle y u d.z).trans ?_)
  have h : dist u d.z ≤ d.R - 2 * nearRadius r.a j := Metric.mem_closedBall.mp hu
  linarith only [Metric.mem_closedBall.mp hy,h,Volume.Source.near_nn r.a j]

lemma short_window (hp : 8*d.R ≤ p.L) (hu : u ∈ common r.a j d) :
    2 * nearRadius r.a j < p.L := by
  have h : dist u d.z ≤ d.R - 2 * nearRadius r.a j := Metric.mem_closedBall.mp hu
  linarith only [hp,h,dist_nonneg (x := u) (y := d.z),p.pos]

lemma deep_room (hp : 8*d.R ≤ p.L) (hu : u ∈ common r.a j d)
    (ha : ∀ a ∈ A, a.1 ∈ Metric.closedBall u (nearRadius r.a j)) :
    room p u A := by
  intro a m
  exact (close_pair hp (depth_sample hu (ha a m))
    (Volume.Source.common_sub _ _ _ hu)).trans (by linarith [p.pos])

lemma move_room (hp : 8*d.R ≤ p.L) (hu : u ∈ common r.a j d)
    (ok : admissible r j d x σ o) :
    ∀ᶠ y in 𝓝 x, room p u (full σ y) := by
  have h : ∀ᶠ y in 𝓝 x, ∀ l, ‖y l-u‖ ≤ 26*p.L/100 := by
    apply eventually_all.mpr
    intro l
    have lt : ‖x l-u‖ < 26*p.L/100 :=
      (close_pair hp (ok.1 l) (Volume.Source.common_sub _ _ _ hu)).trans_lt (by linarith [p.pos])
    have c : Continuous fun y : Args k => ‖y l-u‖ := by fun_prop
    exact (c.continuousAt.eventually (gt_mem_nhds lt)).mono fun _ m => le_of_lt m
  filter_upwards [h] with y h a ha
  obtain ⟨l,_,rfl⟩ := Finset.mem_image.mp ha
  exact h l

lemma outer_iff (hp : 8*d.R ≤ p.L) (hu : u ∈ common r.a j d)
    (ok : admissible r j d x σ o) (e : Plane ≃ᵢ Plane) (l : Fin k) :
    outer r j p (p.wrap (e u)) (e ∘ x) l ↔ nearRadius r.a j < ‖x l-u‖ := by
  have h := close_pair hp (ok.1 l) (Volume.Source.common_sub _ _ _ hu)
  have short : 2*‖e (x l)-e u‖ ≤ p.L := by
    rw [← dist_eq_norm,e.dist_eq,dist_eq_norm]
    linarith [p.pos]
  unfold Flow.outer
  rw [Function.comp_apply,← Far.sep_site (p.wrap_spec _).1,p.sep_wrap,p.sep_symm,
    Rec.short_sep short,← dist_eq_norm,e.dist_eq,dist_eq_norm]

lemma left_index (r : Run) (j : ℕ) (p : Period) (i : Flow.Index) :
    projectIndex r j p (IsometryEquiv.refl Plane) false i = movedIndex r j p id i := rfl

def leftCoeff (r : Run) (j : ℕ) (d : Disc) (t : ℝ) (x : Args k) (σ : Fin k → Bits)
    (i : Flow.Index) (u : Plane) (A : Cloud) (I : Finset (Fin k)) :=
  coeffAt r j d.p t x σ (movedIndex r j d.p id i) (d.p.wrap u) (down d.p A) I

def rightCoeff (r : Run) (j : ℕ) (d : Disc) (t : ℝ) (x : Args k) (σ : Fin k → Bits)
    (i : Flow.Index) (b : Bool) (u : Plane) (A : Cloud) (I : Finset (Fin k)) :=
  coeffAt r j d.q t (d.e ∘ x) σ (projectIndex r j d.q d.e b i) (d.q.wrap (d.e u))
    (down d.q (act d.e A)) I

lemma germ (rates : matchingRates r j) (hp : r.a.radius j ≤ d.p.L)
    (hq : r.a.radius j ≤ d.q.L) (he : handed d.e b) (η : 0 < r.a.η)
    (ok : admissible r j d x σ o) (hu : u ∈ common r.a j d)
    (m : fits r j (full σ x) i) (ha : ∀ a ∈ A, a.1 ∈ Metric.closedBall u (nearRadius r.a j))
    (I : Finset (Fin k)) (t : ℝ) :
    let g := leftCoeff r j d t x σ i u A I
    let g' := rightCoeff r j d t x σ i b u A I
    g x = g' (d.e ∘ x) ∧ mixed [o] (fun y _ => g y) x Finset.univ =
      mixed [o] (fun y _ => g' y) (d.e ∘ x) Finset.univ := by
  intro g g'
  have l : x ∈ SectorSpace.domain r d.p k := Gas.near_sep d.left ok.1 ok.2.1
  have h : d.e ∘ x ∈ SectorSpace.domain r d.q k :=
    Gas.near_sep d.right (Compare.right_ball ok) (Compare.right_sep ok)
  have lg := move_room d.left hu ok
  have rg := move_room (large_right d) hu ok
  have lp := small lg.self_of_nhds
  have rp := small rg.self_of_nhds
  have cx : Continuous fun y : Args k => d.e ∘ y :=
    continuous_pi fun i => d.e.continuous.comp (continuous_apply i)
  have eq : ∀ᶠ y in 𝓝 x, g y = g' (d.e ∘ y) := by
    filter_upwards [lg,rg,(SectorSpace.domain_open ..).mem_nhds l,
      cx.continuousAt.eventually ((SectorSpace.domain_open ..).mem_nhds h)] with y a c ly ry
    have ix := SectorPartials.distinct η l
    have iy := SectorPartials.distinct η ly
    have fit := update_fits (fun _ _ e => ix (congrArg d.p.wrap e))
      (fun _ _ e => iy (congrArg d.p.wrap e)) m
    have l' := move_coeff (e := IsometryEquiv.refl Plane) (x := x) (y := y) ix iy lp m
      false I (down d.p A) (d.p.wrap u) t
    have r' := move_coeff (SectorPartials.distinct η h) (SectorPartials.distinct η ry) rp m
      b I (down d.q (act d.e A)) (d.q.wrap (d.e u)) t
    exact l'.trans ((match_channels rates hp hq he
      (fun w hw => (Finset.mem_union.mp hw).elim (a w) (deep_room d.left hu ha w))
      (fun w hw => (Finset.mem_union.mp hw).elim (c w) (deep_room (large_right d) hu ha w))
      fit (base_sub σ y I) t).trans r'.symm)
  refine ⟨eq.self_of_nhds,?_⟩
  rcases ok.2.2.2 with del|hid
  · obtain ⟨l,_|w⟩ := o
    · simp [mixed]
    cases del
  rw [hid] at eq ⊢
  exact Factor.scalar_congr eq [o] Finset.univ

end Orient.Evo.Volume.Aligned
