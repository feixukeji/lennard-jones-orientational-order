import Order.NormalizerBounds
import Order.SectorOperator
import Orient.Evo.Attempt
import Orient.Evo.Value

noncomputable section
open LJ Set MeasureTheory Filter Topology
open scoped Classical ENNReal
namespace Orient.Evo
open Concrete Swap.Jet

abbrev ChangeSample (r : Run) (j : ℕ) := Plane × Sample (r.a.topBit j+1)

-- `Evo.changes` already counts the symmetric difference of two sets of sites.
namespace ActionMeasure

def changes (r : Run) (j : ℕ) (p : Period) : Measure (ChangeSample r j) :=
  (volume.restrict p.domain).prod (reference (r.a.topBit j+1) p.domain)

end ActionMeasure
local notation "changes" => ActionMeasure.changes

def actionTerm (r : Run) (j : ℕ) (p : Period) (t : ℝ) (w : Cloud → ℝ)
    (C D : Cloud) (f : Patch) (x : ChangeSample r j) :=
  if x.1 ∈ p.domain then
    |r.coeff j p x.1 t C D f (cloud x.2) id| *
      Real.exp (r.smooth j p (C ∪ cloud x.2) - r.smooth j p (C ∪ D)) * w (C ∪ cloud x.2)
  else 0

def signedAction (r : Run) (j : ℕ) (p : Period) (t : ℝ) (w : Cloud → ℝ) (X : Cloud) :=
  if r.sectorOK j p X then
    (∑ D ∈ X.powerset, ∑' f : r.labels j (X \ D),
      ∫ x, actionTerm r j p t w (X \ D) D f.val x ∂changes r j p) / (r.a.R j:ℝ)^2
  else 0

namespace ActionMeasure

structure Data (a : Params) (U : Correction) (j : ℕ) (p : Period) : Prop where
  valid : a.Valid
  input : (run a U).Input j
  radius : 0 < a.R j
  tau : a.τ ≤ 1/100
  low : a.minL j ≤ p.L

def energy (r : Run) (p : Period) (V : Correction) (X : Cloud) :=
  -r.a.β*p.energy r.a.w.m r.a.w.n (points X) + V p X

def contribution (r : Run) (j : ℕ) (p : Period) (t : ℝ) (V : Correction)
    (w : Cloud → ℝ) (C D : Cloud) (f : Patch) (z : Plane) (A : Cloud) :=
  |r.coeff j p z t C D f A id| *
    Real.exp (energy r p V (C ∪ A) - energy r p V (C ∪ D)) * w (C ∪ A)

def mass (r : Run) (j : ℕ) (p : Period) (t : ℝ) (V : Correction)
    (w : Cloud → ℝ) (C D : Cloud) (f : Patch) (z : Plane) :=
  integrate (r.a.topBit j+1) p.domain
    (fun A => ENNReal.ofReal (contribution r j p t V w C D f z A))

variable {r : Run} {j : ℕ} {p : Period} {z : Plane} {C D A X : Cloud} {t : ℝ}
  {f : Patch} {w : Cloud → ℝ}

lemma incoming_sum (r : Run) (j : ℕ) (p : Period) (t : ℝ) (V : Correction)
    (X : Cloud) (z : Plane) :
    r.incoming j p z t X [] V =
      ∑ D ∈ X.powerset, ∑' f : r.labels j (X \ D), mass r j p t V 1 (X \ D) D f.val z := by
  unfold Run.incoming
  refine Finset.sum_congr rfl fun D hD => tsum_congr fun f => ?_
  simp only [mass,contribution,energy,Run.partials,Pi.one_apply,mul_one,
    Finset.sdiff_union_of_subset (Finset.mem_powerset.mp hD)]

lemma weighted_sum (r : Run) (j : ℕ) (p : Period) (t : ℝ) (w : Cloud → ℝ)
    (X : Cloud) (z : Plane) :
    weighted r j p z t X w =
      ∑ D ∈ X.powerset, ∑' f : r.labels j (X \ D), mass r j p t (r.U j) w (X \ D) D f.val z := by
  unfold weighted
  refine Finset.sum_congr rfl fun D hD => tsum_congr fun f => ?_
  simp only [mass,contribution,energy,Run.smooth,
    Finset.sdiff_union_of_subset (Finset.mem_powerset.mp hD)]

lemma term_eq (hz : z ∈ p.domain) (x : Sample (r.a.topBit j+1)) :
    actionTerm r j p t w C D f (z,x) = contribution r j p t (r.U j) w C D f z (cloud x) :=
  ite_eq_left hz

lemma term_nonneg (hw : ∀ X, 0 ≤ w X) (x : ChangeSample r j) :
    0 ≤ actionTerm r j p t w C D f x := by
  unfold actionTerm
  split
  · exact mul_nonneg (mul_nonneg (abs_nonneg _) (Real.exp_pos _).le) (hw _)
  exact le_rfl

lemma sample_colours {k : ℕ} (x : Sample k) :
    ∀ b ∈ cloud x, ∀ i ∈ b.2, i < k := by
  intro b hb i hi
  obtain ⟨s,_,rfl⟩ := Finset.mem_image.mp hb
  obtain ⟨c,_,rfl⟩ := Finset.mem_image.mp hi
  exact c.isLt

lemma sector_of_coeff (hc : Central r j p) (hx : r.sectorOK j p (C ∪ D)) (hd : Disjoint C D)
    (col : ∀ b ∈ A, ∀ i ∈ b.2, i < r.a.topBit j+1)
    (on' : r.coeff j p z t C D f A id ≠ 0) : r.sectorOK j p (C ∪ A) := by
  have e := Finset.union_sdiff_cancel_right hd
  have h := Evo.support (D := D) (f := f) (z := z) (t := t) hc hx col (by rwa [e])
  rwa [e] at h

end ActionMeasure
end Orient.Evo
