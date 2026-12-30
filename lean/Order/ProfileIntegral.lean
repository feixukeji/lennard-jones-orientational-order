import Order.IntegrateRank
import Order.RankProfiles
import Order.RootLine

/-! The bottom scale is unpaired. At this scale the zero-probability
profile contributes a constant independent of the relative positions. -/
noncomputable section
open LJ hiding phi
open Finset
open MeasureTheory hiding average
open scoped Classical
namespace Orient.Vib.Mod
open Concrete

def rankTerm (U : Correction) (V : Finset Lattice) (k : ℕ) (z : Patch) (b : Bool) :=
  rankedLaw V (cutoffAt k b z) (rootDiff U z)

lemma rank_eq (U : Correction) (V : Finset Lattice) (k : ℕ) (z : Patch) :
    phi U V k z = (rankTerm U V k z false - rankTerm U V k z true) +
      (if k = 0 then U none {(0,∅)}-U none ∅ else 0) := by
  have e : rankTerm U V k z false = insertion U V (2^k) z := rfl
  rw [e,phi]
  by_cases h : k = 0
  · have t : rankTerm U V k z true = U none {(0,∅)}-U none ∅ := by
      have p (u) : retain (cutoffAt k true z) u = fun _ => 0 := by
        funext i; simp [retain,cutoffAt,h]
      simp only [rankTerm,rankedLaw,p,average_zero]
      rw [setIntegral_const,Real.volume_real_Icc]
      simp [rootDiff,listed]
    rw [t,ite_eq_left h,ite_eq_left h]
    ring
  have t : rankTerm U V k z true = insertion U V (2^k/2) z := by
    rw [rankTerm,show cutoffAt k true z =
      (fun i => fall (2^k/2/2) (2^k/2) ‖z i‖) by funext i; simp [cutoffAt,h]]
    rfl
  rw [t,ite_eq_right h,ite_eq_right h,add_zero]

lemma rank_variations {η L : ℝ} {U : Correction} {V : Finset Lattice} {z v : Patch}
    (h : Regular η L U) (sep : Apart η z (insert 0 V))
    (hz : z 0 = 0) (hv : v 0 = 0) (hV : 0 ∉ V)
    (k : ℕ) (d e : Bool → Lattice → ℝ)
    (hp : ∀ b i, Line (fun t : ℝ => cutoffAt k b (z+t • v) i) (d b i) (e b i))
    (J T : ℝ)
    (bound : ∀ u ∈ Set.Icc (0:ℝ) 1,
      let p := fun b => retain (cutoffAt k b z) u
      let A := fun b => coeffG V (rootDiff U z) (rootG U V z v) (p b) (retain (d b) u)
      let B := fun b => coeffH V (rootDiff U z) (rootG U V z v) (rootH U V z v) (p b)
        (retain (d b) u) (retain (e b) u)
      |A false-A true| ≤ J ∧ |B false-B true| ≤ T) :
    ∃ a b, Line (fun t : ℝ => phi U V k (z+t • v)) a b ∧ |a| ≤ J ∧ |b| ≤ T := by
  let p := fun b (t : ℝ) => cutoffAt k b (z+t • v)
  let F := fun t : ℝ => rootDiff U (z+t • v)
  have w := integrate_change V p F d e (rootG U V z v) (rootH U V z v)
    (fun b i _ => hp b i) (fun _ s => root_line h sep hz hv hV s) J T
    (fun u hu => by simp only [F,p,zero_smul,add_zero]; exact bound u hu)
  obtain ⟨a,b,line,m,n⟩ := w
  have g := line.add (Line.const (if k = 0 then U none {(0,∅)}-U none ∅ else 0))
  rw [add_zero,add_zero] at g
  exact ⟨a,b,g.congr (.of_forall fun _ => rank_eq ..),m,n⟩

end Orient.Vib.Mod
