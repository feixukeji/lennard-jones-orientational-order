import Order.GuardEstimate
import Order.PhysicalPairs
import Order.PairDirection

/-! Split the common pair lists at a distance proportional to the
length of the individual offset. A pair of pinned endpoints has zero
displacement in both fields. -/
noncomputable section
open LJ LJ.Local Real Finset Filter MeasureTheory
open scoped Classical
namespace Orient.Vib.Pinned.Net
open Concrete FinVol

variable {b : Record} {p : Period} {y : b.Space} {l q : ℝ} (G : Net b p y l q)

def pairDeep (s : G.Sites) (v : Lattice) := 500*‖pt v‖ ≤ G.distance s

def touches (s : G.Sites) (v : Lattice) :=
  s.1 ∈ G.ext.active ∨ (move G.frame v s).1 ∈ G.ext.active

def pairCharge (θ : G.Angles) (s : G.Sites) (v : Lattice) :=
  if G.pairDeep s v then G.patchBill θ s (hex v)
  else if G.touches s v then ‖pt v‖^2 else 0

def pairFactor (θ : G.Angles) (s : G.Sites) (v : Lattice) :=
  if G.pairDeep s v then ‖G.chartError θ s v‖ / ‖pt v‖ else 1

def pairSize (θ : G.Angles) (s : G.Sites) (v : Lattice) (x : InputVec b) :=
  (G.pairFactor θ s v * ‖G.naturalRead s x v‖)^2 + ‖G.shiftRead θ s x v‖^2

def pairDrift (a : Params) (θ : G.Angles) (s : G.Sites) (v : Lattice) (x : InputVec b) :=
  if G.pairDeep s v then
    fderiv ℝ (Mod.pairJoint a) (triPoint l v,G.naturalRead s x v)
      (G.chartError θ s v,G.shiftRead θ s x v)
  else 0

def pairChange (a : Params) (θ : G.Angles) (s : G.Sites) (v : Lattice) (x : InputVec b) :=
  G.movedPair a θ s v x - G.pairTerm a s v x

def pairScore {a : Params} (G : Net b p y l a.analytic) (θ : G.Angles) (s : G.Sites)
    (v : Lattice) (x : InputVec b) : InputVec b →L[ℝ] ℝ :=
  (fderiv ℝ (pair a (triPoint l v)) (G.naturalRead s x v)).comp (G.tiltMap θ s v)

lemma pairCharge_nn (θ : G.Angles) (s : G.Sites) (v : Lattice) :
    0 ≤ G.pairCharge θ s v := by
  unfold pairCharge
  split
  · exact G.patchBill_nn ..
  split <;> positivity

lemma pairSize_nn (θ : G.Angles) (s : G.Sites) (v : Lattice) (x : InputVec b) :
    0 ≤ G.pairSize θ s v x := add_nonneg (sq_nonneg _) (sq_nonneg _)

lemma pair_inactive (θ : G.Angles) (s : G.Sites) (v : Lattice) (miss : ¬G.touches s v)
    (x : InputVec b) : G.naturalRead s x v = 0 ∧ G.movedRead θ s x v = 0 ∧
      G.shiftRead θ s x v = 0 := by
  obtain ⟨i,j⟩ := not_or.mp miss
  have zero (phys : Bool) (u : b.Space) : G.diff phys u s v = 0 := by
    rw [G.diff_eq,G.active _ _ _ j,G.active _ _ _ i,sub_zero]
  have h : G.naturalRead s x v = 0 := zero _ _
  have e : G.movedRead θ s x v = 0 := by
    rw [G.moved_read,Function.comp_apply,zero,map_zero]
  exact ⟨h,e,by rwa [movedRead,Pi.add_apply,h,zero_add] at e⟩

lemma deep_length {s : G.Sites} {v : Lattice} (h : G.pairDeep s v) :
    12*(hex v:ℝ) ≤ G.distance s := by
  unfold pairDeep at h
  linarith only [h,route_length v,norm_nonneg (pt v)]

lemma deep_routed (hl : 0 < l) (pin : b.K.Nonempty)
    (fixed : b.K = univ.image (fun j => p.wrap (b.pin j)))
    {s : G.Sites} {v : Lattice} (h : G.pairDeep s v) : G.routed s v := by
  have : Nonempty ↥b.K := ⟨⟨pin.choose,pin.choose_spec⟩⟩
  intro bad
  obtain ⟨z,hz,near⟩ := (mem_filter.mp bad).2
  have le : G.distance s*l ≤ sepDist p (G.ext.layout.lift s.1) z := by
    rw [distance,depth,div_mul_cancel₀ _ hl.ne']
    exact ciInf_le (Finite.bddBelow_range _) (⟨z,G.fixed_subset fixed hz⟩ : ↥b.K)
  exact near.not_ge ((mul_le_mul_of_nonneg_right
    (le_trans (by linarith only [norm_nonneg (pt v)] : 50*‖pt v‖ ≤ 500*‖pt v‖) h)
    hl.le).trans le)

end Orient.Vib.Pinned.Net
