import Orient.Rec.Fibre.MarkEvents
import Orient.Rec.Agreement

noncomputable section
open LJ LJ.Local Set MeasureTheory
open scoped Classical
namespace Orient.Rec.Fibre
open Concrete Code

variable {Ω ι : Type} [MeasurableSpace Ω] [Countable ι] {r : Run} {j : ℕ} {p : Period}
  {X : Ω → Cloud}

lemma binM (d : ℝ) {f : Ω → Plane × Plane} (m : Measurable f) :
    Disc fun u => bin d (f u) := (roundM _ m.fst).pair (roundM _ m.snd)

def fineAt (a : Params) (u : ℝ) (_p : Period) (d : Lattice × ℤ) (X : Patch) :=
  grad X (fineSide u) (fineOrigin a u d)

lemma fineM (a : Params) (u : ℝ) (p : Period) (d : Lattice × ℤ) {P : Ω → Patch}
    (m : PatchM P) : Measurable fun x => fineAt a u p d (P x) :=
  gradM m _ _

def field (r : Run) (j : ℕ) (p : Period) (X : Cloud) (Q : Cell) :=
  if Q ∈ occupied r j p X then forward r j p Q X else (0:Patch)

def saved (r : Run) (γ : ℝ) (j : ℕ) (p : Period) (X : Cloud) (Q : Cell) :=
  let d := prediction r j p Q X
  let V := field r j p X Q
  let u := side (r.a.M j) Q
  (d,bin (γ/u) (fineAt r.a u p d V))

lemma saved_eq {Y : Cloud} {Q} (m : Q ∈ occupied r j p Y) (γ : ℝ) :
    saved r γ j p Y Q = leafData r γ j p Y Q := by
  simp only [saved,field,ite_eq_left m]; rfl

structure Labelled (r : Run) (j : ℕ) (p : Period) (X : Ω → Cloud) (ι : Type)
    extends Sector r j p X ι where
  admissible : ∀ u, r.admissible j p (X u)
  pred : ∀ u, Predictions r j p (X u)
  ok : ∀ u, AtlasOK r j p (X u)

namespace Labelled
variable (h : Labelled r j p X ι)
include h

lemma fieldM (Q : Cell) : PatchM fun u => field r j p (X u) Q := by
  intro i
  let T := fun u => localSet p Q (support p (X u))
  let v := fun u => Code.atlas r j p Q (X u)
  have D := h.localM Q
  let P := fun u y => Q ∈ occupied r j p (X u) ∧
    (if y ∈ T u then v u y else (0:Lattice)) = i
  apply D.fam.plane_pick (P := P)
  · intro f m
    exact (h.occupiedM.test (Q ∈ ·)).and (h.atlasM Q m i)
  · rintro u y hy ⟨m,e⟩
    have a : y ∈ T u := (D.fin u).mem_toFinset.mp hy
    rw [ite_eq_left a] at e
    have b : ∃ z ∈ T u, v u z = i := ⟨y,a,e⟩
    obtain ⟨l,k,_⟩ := Finset.mem_filter.mp m
    have inj := (prediction_ok (h.pred u) (Q := Q) ⟨l,k⟩ ⟨_,a⟩).1
    change field _ _ _ _ _ _ = _
    rw [field,ite_eq_left m,forward]
    unfold T v at b
    dsimp only
    rw [dite_eq_left b]
    exact inj b.choose_spec.1 a (b.choose_spec.2.trans e.symm)
  intro u n
  change field _ _ _ _ _ _ = _
  rw [field]
  split
  next m =>
    dsimp only [forward]
    rw [dite_eq_right]
    rintro ⟨z,hz,e⟩
    exact n ⟨z,(D.fin u).mem_toFinset.mpr hz,m,(ite_eq_left (show z ∈ T u from hz)).trans e⟩
  rfl

lemma savedM (γ : ℝ) (Q : Cell) : Disc fun u => saved r γ j p (X u) Q := by
  let l := side (r.a.M j) Q
  let V := fun u => field r j p (X u) Q
  let g := fun u d => (d,bin (γ/l) (fineAt r.a l p d (V u)))
  exact disc_glue.bind (g := g) (h.predictionM Q) fun d => (Disc.const d).pair
    (binM _ (fineM _ _ _ _ (h.fieldM Q)))

lemma infoM (γ : ℝ) :
    Disc fun u => (occupied r j p (X u)).image fun Q => (Q,leafData r γ j p (X u) Q) := by
  let g := fun u Q => (Q,saved r γ j p (X u) Q)
  have t := ((Family.of_disc h.occupiedM).img (F := g) fun _ m =>
    disc_glue.bind (g := g) m fun Q => (Disc.const Q).pair (h.savedM γ Q)).discrete
  convert t using 1
  funext u
  exact Finset.image_congr fun _ m => Prod.ext rfl (saved_eq m γ).symm

end Labelled
end Orient.Rec.Fibre
