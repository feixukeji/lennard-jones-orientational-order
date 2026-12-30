import Order.CornerSupport
import Order.OpenTriangle
import Order.TriangleMass

/-! In the periodic lift an interior point belongs to at most one
unordered good face. The first two vertices of an ordering determine
both its translation and the remaining vertex. -/
noncomputable section
open LJ LJ.Local MeasureTheory Finset
open scoped Classical
namespace Orient.Faces

def inside (t : Triple) := openTriangle t.1.1 t.2.1 t.2.2

def firstPoint (p : Period) (j : Triple × Lattice) := j.1.1.1+p.shift j.2
def secondPoint (p : Period) (j : Triple × Lattice) := j.1.2.1+p.shift j.2
def thirdPoint (p : Period) (j : Triple × Lattice) := j.1.2.2+p.shift j.2
def faceSet (p : Period) (j : Triple × Lattice) :=
  corners (firstPoint p j) (secondPoint p j) (thirdPoint p j)

lemma inside_shift {p : Period} {z : Plane} {j : Triple × Lattice}
    (h : z-p.shift j.2 ∈ inside j.1) :
    z ∈ openTriangle (firstPoint p j) (secondPoint p j) (thirdPoint p j) := by
  obtain ⟨a,b,ha,hb,sum,e⟩ := h
  refine ⟨a,b,ha,hb,sum,?_⟩
  unfold firstPoint secondPoint thirdPoint
  rw [add_sub_add_right_eq_sub,add_sub_add_right_eq_sub,← sub_sub,sub_right_comm]
  exact e

variable {l q η : ℝ} {p : Period} {Y : Cloud}

theorem face_multiplicity (hl : 0 < l) (hq : q ≤ 1/100) (he : 0 ≤ η)
    (sep : separated p η Y) (dom : ∀ i ∈ Y, i.1 ∈ p.domain)
    (z : Plane) (I : Finset (Triple × Lattice))
    (hit : ∀ j ∈ I, j.1.1 ∈ Y ∧ valid l q (p.lift (points Y)) j.1.1.1 j.1.2.1 j.1.2.2 ∧
      z-p.shift j.2 ∈ inside j.1) :
    I.card ≤ 6 := by
  rcases I.eq_empty_or_nonempty with rfl|⟨s,hs⟩
  · simp
  have face (j) (hj : j ∈ I) :
      valid l q (p.lift (points Y)) (firstPoint p j) (secondPoint p j) (thirdPoint p j) :=
    (hit j hj).2.1.translated j.2
  have same (j) (hj : j ∈ I) : faceSet p j = faceSet p s := by
    obtain ⟨a,b,ha,hb,hc,e⟩ := inside_shift (hit j hj).2.2
    obtain ⟨u,v,hu,hv,hw,f⟩ := inside_shift (hit s hs).2.2
    exact common_support hl hq (face j hj) (face s hs) ha hb hc e hu hv hw f
  let f (j) := (firstPoint p j,secondPoint p j)
  have range (j) (hj : j ∈ I) : f j ∈ (faceSet p s).offDiag := by
    rw [← same j hj]
    exact mem_offDiag.mpr ⟨by simp [faceSet,corners,f],by simp [faceSet,corners,f],
      (face j hj).2.2.2.1.1.symm⟩
  have inj : Set.InjOn f ↑I := by
    intro i hi j hj eq
    obtain ⟨h₁,h₂⟩ := Prod.mk.inj eq
    have h₃ : thirdPoint p i = thirdPoint p j := by
      have m : thirdPoint p i ∈ faceSet p j := by
        rw [same j hj,← same i hi]
        simp [faceSet,corners]
      simp only [faceSet,corners,mem_insert,mem_singleton,← h₁,← h₂] at m
      exact (m.resolve_left (face i hi).2.2.2.2.1.1).resolve_left (face i hi).2.2.2.2.2.1
    have base (t) (ht : t ∈ I) : firstPoint p t - p.shift t.2 ∈ p.domain := by
      rw [firstPoint,add_sub_cancel_right]
      exact dom _ (hit t ht).1
    have left := base i hi
    rw [h₁] at left
    have shift := ((p.mem_shift_iff _ _).mp left).trans ((p.mem_shift_iff _ _).mp (base j hj)).symm
    unfold firstPoint at h₁
    unfold secondPoint at h₂
    unfold thirdPoint at h₃
    rw [shift] at h₁ h₂ h₃
    exact Prod.ext (Prod.ext (p.separated_proj he sep (hit i hi).1 (hit j hj).1
      (add_right_cancel h₁)) (Prod.ext (add_right_cancel h₂) (add_right_cancel h₃))) shift
  refine (card_le_card_of_injOn f range inj).trans ?_
  rw [offDiag_card,show (faceSet p s).card = 3 from (face s hs).corners_card]

theorem covered_le (hl : 0 < l) (hq : q ≤ 1/100) (he : 0 ≤ η)
    (sep : separated p η Y) (dom : ∀ i ∈ Y, i.1 ∈ p.domain)
    {M : ℝ} (hp : p.L = M*l) : covered p l q Y ∅ ≤ M^2 := by
  obtain ⟨R,hR⟩ := (Y.finite_toSet.image (fun i => ‖i.1‖ + 13/10*l)).bddAbove
  have hr : ∀ i ∈ Y, ‖i.1‖ + 13/10*l ≤ R := fun i hi => hR (Set.mem_image_of_mem _ hi)
  let I := list l q (p.lift (points Y)) Y R
  have bound := triangle_mass p I inside (fun t => (open_triangle ..).1) fun z S mem =>
    face_multiplicity hl hq he sep dom z S fun j hj =>
      ⟨((triple_mem hr _).mp (mem j hj).1).1,((triple_mem hr _).mp (mem j hj).1).2,(mem j hj).2⟩
  have area (t : Triple) : volume.real (inside t) = weight t := by
    rw [measureReal_def,inside,(open_triangle ..).2,ENNReal.toReal_ofReal (by positivity)]
    rfl
  simp_rw [area] at bound
  rw [covered_sum hr,div_le_iff₀ (by positivity)]
  exact bound.trans_eq (by rw [Period.area,hp]; ring)

end Orient.Faces
