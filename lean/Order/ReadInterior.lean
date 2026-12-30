import Order.Frame

/-! A variation supported well inside a chart only changes the terms
rooted in its interior. No extension or boundary condition is assumed
for the field being varied. -/
noncomputable section
open LJ Real Finset
open scoped Classical
namespace Orient.Vib.Block
open Concrete FinVol

variable {D : Finset Lattice} {M L : ℕ} {ζ : Lattice → ℝ} {R : ℝ}

def Reads (R : ℝ) (F : Patch → ℝ) :=
  ∀ P Q, (∀ b, distance 0 b ≤ R → P b = Q b) → F P = F Q

namespace Frame

variable (p : Frame D M)

def Supported (ζ : Lattice → ℝ) (v : Field M) :=
  ∀ j, p.lift ζ j = 0 → v j = 0

lemma misses (h : Protected D R ζ) {T : Field M} (ht : p.Supported ζ T)
    {i : Sites M} (ho : i ∉ (interior D R).image p.atSite) {b} (hb : distance 0 b ≤ R) :
    periodic T i b = 0 := by
  rw [reindex p.pos]
  exact ht _ (by by_contra hz; exact ho (p.root h i hb hz))

lemma variation {F : Patch → ℝ} (f : Reads R F) (h : Protected D R ζ)
    (Y T : Field M) (ht : p.Supported ζ T) (s : ℝ) :
    (∑ i, F (periodic (Y+s • T) i)) - (∑ i, F (periodic Y i)) =
      ∑ v ∈ interior D R,
        (F (periodic (Y+s • T) (p.atSite v)) - F (periodic Y (p.atSite v))) := by
  let G (i : Sites M) := F (periodic (Y+s • T) i) - F (periodic Y i)
  rw [← sum_sub_distrib]
  change (∑ i, G i) = ∑ v ∈ interior D R, G (p.atSite v)
  rw [← sum_image p.inj_inner]
  symm
  refine sum_subset (subset_univ _) ?_
  intro i _ ho
  refine sub_eq_zero.mpr (f _ _ ?_)
  intro b hb
  have e := p.misses h ht ho hb
  rw [reindex p.pos] at e
  simp only [reindex p.pos,Pi.add_apply,Pi.smul_apply,e,smul_zero,add_zero]

lemma patches {q : Frame D L} {Y : Field M} {Z : Field L}
    (e : ∀ v ∈ D, Y (p.atSite v) = Z (q.atSite v)) {v} (hv : v ∈ interior D R)
    (b) (hb : distance 0 b ≤ R) :
    periodic Y (p.atSite v) b = periodic Z (q.atSite v) b := by
  rw [reindex p.pos,reindex q.pos,p.shift,q.shift]
  exact e _ ((mem_filter.mp hv).2 b hb)

lemma common_variation (q : Frame D L) {F : Patch → ℝ} (f : Reads R F)
    (h : Protected D R ζ) {Y T : Field M} {Z V : Field L}
    (ht : p.Supported ζ T) (hv : q.Supported ζ V)
    (y : ∀ v ∈ D, Y (p.atSite v) = Z (q.atSite v))
    (t : ∀ v ∈ D, T (p.atSite v) = V (q.atSite v)) (s : ℝ) :
    (∑ i, F (periodic (Y+s • T) i)) - (∑ i, F (periodic Y i)) =
      (∑ i, F (periodic (Z+s • V) i)) - (∑ i, F (periodic Z i)) := by
  rw [p.variation f h _ _ ht,q.variation f h _ _ hv]
  have combined : ∀ v ∈ D, (Y+s • T) (p.atSite v) = (Z+s • V) (q.atSite v) := by
    intro v m
    simp only [Pi.add_apply,Pi.smul_apply,y v m,t v m]
  exact sum_congr rfl fun _ m => congrArg₂ (· - ·)
    (f _ _ (p.patches combined m)) (f _ _ (p.patches y m))

end Frame
end Orient.Vib.Block
