import Order.StitchMiddle
import Order.StitchSites

noncomputable section
open LJ LJ.Local Finset Real
open scoped Classical ENNReal
namespace Orient.Swap.Str.Stitch
open Concrete

variable {a : Params} {U : Correction} {j : ℕ} {p q : Period} {ν : Channel}
    {x y : Seam} {Z : Patch} (s : Stitch a U j p q ν x y Z)
include s

theorem joined_bits (ref : End.referenceSeam (run a U) j p q ν) (br : End.bitRange a j)
    (d : a.c ∈ Set.Ioc (0:ℝ) (1/100)) :
    let r := run a U
    let X := joined r j p q ν x Z
    0 < r.bits j q X X := by
  intro r X
  have nn : 0 ≤ r.bits j q X X := (bits_range (a := a) (U := U) j q X X).1
  refine lt_of_le_of_ne nn (Ne.symm (prod_ne_zero_iff.mpr fun b hb =>
    prod_ne_zero_iff.mpr fun k hk => ?_))
  have level : k ≤ a.topBit j := Nat.lt_succ_iff.mp (mem_range.mp hk)
  rw [show X = joined r j p q ν x Z from rfl,joined_eq,wrapped_labels] at hb
  rcases mem_union.mp hb with h|h
  · obtain ⟨v,hv,rfl⟩ := mem_image.mp h
    rcases lt_or_ge (2*rad v) (3*a.R j) with low|low
    · exact s.low_bits br hv low k level
    rcases lt_or_ge (4*rad v) (19*a.R j) with high|high
    · exact s.band_bits br d ⟨low,high⟩ k level
    exact s.outer_bits ref br hv high k level
  obtain ⟨t,ht,rfl⟩ := mem_image.mp h
  have coord := (s.core s.source (mem_image_of_mem Prod.fst ht)).2
  exact s.inner_bits br (b := t) (mem_union_right _ ht)
    (coord.trans (mul_le_mul_of_nonneg_right (by norm_num) s.lp.le)) k level

theorem old_periodic (ref : End.referenceSeam (run a U) j p q ν) (br : End.bitRange a j)
    (d : a.c ∈ Set.Ioc (0:ℝ) (1/100))
    (col : ∀ b ∈ x.core, ∀ k ∈ b.2, k ≤ a.topBit j) (persist : Persists (run a U) j) :
    let r := run a U
    outputSeam r j p q ν true true x.core Z ∈ r.seams j p ν := by
  intro r
  let X := joined r j p q ν x Z
  obtain ⟨sew,ok⟩ := s.old_sewing ref col
  have start := s.source.1
  rw [s.coreFlag,s.fixed] at start
  have h := s.source.2.2
  simp only [s.coreFlag,s.fixed,Bool.false_eq_true,↓reduceIte] at h
  have bad := persist p s.hp ν x.physical h.2 q s.ref s.angle_eq x.core x.field Z X
    start sew (fun _ hb => (ok.2 _ hb).1)
  have pos : 0 < r.W j q X :=
    mul_pos (mul_pos (Real.exp_pos _) (hard_positive s.η ok.1)) (s.joined_bits ref br d)
  refine ⟨sew,rfl,?_⟩
  change let b := torus a j (r.spacing j) p ν
         r.sectorOK j b X ∧ r.bad j b X ∧ 0 < r.W j b X
  erw [torus_eq (r := r) (ν := ν) (p := p) s.ref s.angle_eq]
  exact ⟨ok,bad,pos⟩

end Orient.Swap.Str.Stitch
