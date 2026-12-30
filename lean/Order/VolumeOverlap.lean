import Order.VolumeSide

/-! Each side is now integrated over the same reference measure. The
signed integrand vanishes off the window; the nonnegative majorant
can only lose mass there. -/
noncomputable section
open LJ Set Filter Topology MeasureTheory
open scoped Classical
namespace Orient.Evo.Volume.Side
open Concrete Swap.Jet Thin Flow Aligned

abbrev law (r : Run) (j : ℕ) (u : Plane) :=
  reference (r.a.topBit j+1) (Metric.closedBall u (nearRadius r.a j))

abbrev frame (r : Run) (j : ℕ) (p : Period) (t : ℝ) (e : Plane ≃ᵢ Plane) (b : Bool)
    (u : Plane) {k : ℕ} (x : Args k) (σ : Fin k → Bits) (i : Flow.Index)
    (v : Sample (r.a.topBit j+1)) :=
  Flow.term r j p t (e ∘ x) σ (projectIndex r j p e b i)
    (p.wrap (e u),Samples.project p e v)

def valueAt (r : Run) (j : ℕ) (p : Period) (t : ℝ) (e : Plane ≃ᵢ Plane) (b : Bool)
    (u : Plane) {k : ℕ} (x : Args k) (σ : Fin k → Bits) (o : Op k) (i : Flow.Index)
    (v : Sample (r.a.topBit j+1)) :=
  mixed [o] (frame r j p t e b u x σ i v) (e ∘ x) Finset.univ

def amountAt (r : Run) (j : ℕ) (p : Period) (t : ℝ) (e : Plane ≃ᵢ Plane) (b : Bool)
    (u : Plane) {k : ℕ} (x : Args k) (σ : Fin k → Bits) (o : Op k) (i : Flow.Index)
    (v : Sample (r.a.topBit j+1)) :=
  cover r j p t (p.wrap (e u)) (e ∘ x) σ [o] (projectIndex r j p e b i)
    (cloud (Samples.project p e v))

variable {r : Run} {j k : ℕ} {d : Disc} {u : Plane} {t Q : ℝ}
  {x : Args k} {σ : Fin k → Bits} {o : Op k}
  {p : Period} {e : Plane ≃ᵢ Plane} {b : Bool}

lemma amount_nn (r : Run) (j : ℕ) (p : Period) (t : ℝ) (e : Plane ≃ᵢ Plane) (b : Bool)
    (u : Plane) (x : Args k) (σ : Fin k → Bits) (o : Op k) (i : Flow.Index)
    (v : Sample (r.a.topBit j+1)) :
    0 ≤ amountAt r j p t e b u x σ o i v := cover_nn ..

lemma project_indices (r : Run) (j : ℕ) (e : Plane ≃ᵢ Plane) (b : Bool)
    (h : fitsAt p u (full σ x)) :
    (indices r j (full σ x)).image (projectIndex r j p e b) =
      indices r j (sites p σ (e ∘ x) Finset.univ) := by
  rw [project_image r j e b h,← Aligned.project,full,base_project]

theorem integrals (data : Volume.Source.Data r j p t Q) (split : decomposes r j p t)
    (hp : 8*d.R ≤ p.L) (ok : admissible r j d x σ o) (hu : u ∈ common r.a j d)
    (e : Plane ≃ᵢ Plane) (b : Bool) (hx : e ∘ x ∈ SectorSpace.domain r p k) :
    let I := indices r j (full σ x)
    let μ := law r j u
    let G := valueAt r j p t e b u x σ o
    let W := amountAt r j p t e b u x σ o
    (∀ i, Integrable (G i) μ ∧ Integrable (W i) μ) ∧
      Flow.atCentre r j p t (e ∘ x) σ [o] (p.wrap (e u)) = (∑ i ∈ I, ∫ v, G i v ∂μ) ∧
      (∑ i ∈ I, ∫ v, W i v ∂μ) ≤ chargeCount * r.a.δ j := by
  intro I μ G W
  let J := projectIndex r j p e b
  let z := p.wrap (e u)
  let ν := reference (r.a.topBit j+1) p.domain
  let H (i : Flow.Index) (v : Sample (r.a.topBit j+1)) :=
    mixed [o] (Flow.term r j p t (e ∘ x) σ i (z,v)) (e ∘ x) Finset.univ
  let C (i : Flow.Index) (v : Sample (r.a.topBit j+1)) :=
    cover r j p t z (e ∘ x) σ [o] i (cloud v)
  have fit := Aligned.small (move_room hp hu ok).self_of_nhds
  have inj := project_inj r j e b fit
  have col := ok.2.2.1
  have hi : ∀ i, Integrable (H i) ν := (data.formula k _ σ o hx col).1 z
  obtain ⟨ci,total⟩ := cover_bound (data.mass z (p.wrap_spec _).1) data.sc.dn hx col
    (one_legal o) (by simp)
  have sz := Samples.ball_small (z := u) e (short_window hp hu)
  have a (i) : Integrable (G i) μ ∧ (∫ v, G i v ∂μ) = ∫ v, H (J i) v ∂ν := by
    obtain ⟨ig,eg⟩ := Samples.transport p e measurableSet_closedBall sz (hi (J i))
    refine ⟨ig,eg.trans (setIntegral_eq_integral_of_forall_compl_eq_zero ?_)⟩
    exact fun _ out => outside_image split data.sc.rn hx col (J i) o out
  have c (i) : Integrable (W i) μ ∧ (∫ v, W i v ∂μ) ≤ ∫ v, C (J i) v ∂ν := by
    obtain ⟨iw,ew⟩ := Samples.transport p e measurableSet_closedBall sz (ci (J i))
    refine ⟨iw,ew.trans_le (setIntegral_le_integral (ci (J i)) ?_)⟩
    exact ae_of_all _ fun _ => cover_nn ..
  refine ⟨fun i => ⟨(a i).1,(c i).1⟩,?_,?_⟩
  · rw [Flow.atCentre,← project_indices r j e b fit,Finset.sum_image inj]
    exact Finset.sum_congr rfl fun i _ => (a i).2.symm
  refine (Finset.sum_le_sum fun i _ => (c i).2).trans ?_
  change (∑ i ∈ indices r j (full σ x), ∫ v, C (projectIndex r j p e b i) v ∂ν) ≤ _
  rw [← Finset.sum_image (f := fun i => ∫ v, C i v ∂ν) inj,project_indices r j e b fit]
  exact total

end Orient.Evo.Volume.Side
