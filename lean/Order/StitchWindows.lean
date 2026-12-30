import Order.StitchGeometry

noncomputable section
open LJ LJ.Local Finset Real
open scoped Classical
namespace Orient.Swap.Str
open Concrete

variable {a : Params} {U : Correction} {j : ℕ} {p q : Period} {ν : Channel}
  {x y : Seam} {Z : Patch} {v : Lattice} {b : Plane × Bits}

def innerCloud (r : Run) (j : ℕ) (p : Period) (ν : Channel) (x : Seam) :=
  End.sites (seamField r j p ν x) (End.inner (r.a.R j)) ∪ x.core

lemma bit_in_window {X W : Cloud} {k : ℕ} {P : Period}
    (c : End.Context a U j p q ν) (br : End.bitRange a j)
    (big : End.RateCloud (End.length (run a U) j) (centre (a.R j) p ν) W P)
    (mb : b ∈ W) (sub : End.down P W ⊆ X)
    (gap : ∀ u ∈ X, u ∉ End.down P W → End.width a j ≤ sepDist P u.1 (P.wrap b.1))
    (hk : k ≤ a.topBit j) :
    let r := run a U
    r.bit P X (End.rep P b) k =
      End.siteBit a (r.spacing (birth a k)) k ↑(W.image Prod.fst) b.1 b.2 := by
  intro r
  obtain ⟨pos,dist⟩ := c.bit_reach br hk
  have ag : Agree P (P.wrap b.1) (End.width a j/4) X (End.down P W) := by
    rintro u ⟨v,hv⟩
    rw [add_sub_right_comm] at hv
    refine ⟨fun hu => by
      by_contra off
      linarith only [gap u hu off,(P.sep_le u.1 (P.wrap b.1) v).trans hv,c.η,c.bounds.1],@sub u⟩
  refine End.bit_local pos c.test.τ.1 br.1 (S := support P X) (x := P.wrap b.1) ?_ _
  intro t ht
  have h : ‖t‖ ≤ End.width a j/4 := ht.trans dist
  exact (ag.support_iff (close_zero (by rw [add_sub_cancel_right]; exact h))).trans
    (big.trigger_view mb (by linarith only [h,c.bounds.2,c.lp]))

namespace Stitch
variable (s : Stitch a U j p q ν x y Z)
include s

lemma inner_lift (hb : b ∈ innerCloud (run a U) j p ν x) :
    ‖b.1-centre (a.R j) p ν‖ ≤ 9*End.length (run a U) j := by
  rcases mem_union.mp hb with h|h
  · obtain ⟨i,hi,rfl⟩ := mem_image.mp h
    obtain ⟨_,lo,high⟩ := End.band_mem.mp hi
    change rad i < 2*a.R j at high
    exact s.near_centre s.source (in_supplied lo (by omega)) (by omega)
  exact (s.core s.source (mem_image_of_mem Prod.fst h)).1

lemma inner_prescribed :
    End.down p (innerCloud (run a U) j p ν x) ⊆ x.physical := by
  rw [s.prescribed,innerCloud,End.down_union]
  refine union_subset_union (image_mono _ (image_mono _ ?_)) (Subset.refl _)
  intro i hi
  obtain ⟨_,lo,high⟩ := End.band_mem.mp hi
  change rad i < 2*a.R j at high
  exact annulus_mem.mpr ⟨lo,by omega⟩

lemma inner_joined :
    End.down q (innerCloud (run a U) j p ν x) ⊆ joined (run a U) j p q ν x Z := by
  rw [joined_eq,innerCloud,End.down_union]
  refine union_subset_union (image_mono _ ?_) (Subset.refl _)
  intro b hb
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hb
  obtain ⟨_,lo,high⟩ := End.band_mem.mp hi
  exact mem_image.mpr ⟨i,in_supplied lo (by omega),Prod.ext (s.from_source high) rfl⟩

lemma inner_bits (br : End.bitRange a j) (hb : b ∈ innerCloud (run a U) j p ν x)
    (low : End.coord a j p ν b.1 ≤ 1.51*End.length (run a U) j) :
    let r := run a U
    ∀ k ≤ a.topBit j, r.bit q (joined r j p q ν x Z) (End.rep q b) k ≠ 0 := by
  intro r k hk
  let W := innerCloud r j p ν x
  let X := joined r j p q ν x Z
  let S := ν.2.1 ∪ x.physical
  have short := s.inner_lift hb
  have hP : End.RateCloud (End.length r j) (centre (a.R j) p ν) W p :=
    ⟨s.lp,s.long_p,fun _ h => s.inner_lift h⟩
  have hQ : End.RateCloud (End.length r j) (centre (a.R j) p ν) W q :=
    ⟨s.lp,s.long_q,hP.near⟩
  have src : End.rep p b ∈ x.physical := s.inner_prescribed (mem_image_of_mem _ hb)
  have farP (u) (hu : u ∈ S) (out : u ∉ End.down p W) :
      End.width a j ≤ sepDist p u.1 (p.wrap b.1) := by
    rcases mem_union.mp hu with he|he
    · have pr := End.prescribed s.source s.fixed
      exact s.far_fixed short (by linarith only [low,s.lp]) (pr.2.2.1 _ src) (pr.2.2.2 u he)
    rw [s.prescribed,wrapped_labels] at he
    rw [show W = innerCloud r j p ν x from rfl,innerCloud,End.down_union,mem_union] at out
    obtain ⟨v,hv,rfl⟩ := mem_image.mp ((mem_union.mp he).resolve_right (not_or.mp out).2)
    obtain ⟨lo,hi⟩ := annulus_mem.mp hv
    have large : 2*a.R j ≤ rad v := by
      by_contra! small
      apply (not_or.mp out).1
      exact mem_image.mpr ⟨_,mem_image.mpr ⟨v,End.band_mem.mpr
        ⟨(mem_filter.mp hv).1,lo,small⟩,rfl⟩,rfl⟩
    have mv : v ∈ supplied (a.R j) x.oldCore x.periodic := in_supplied lo hi
    have up := s.low s.source mv (by exact_mod_cast large : (2:ℝ)*a.R j ≤ rad v)
    have g := s.far_shift x short (seam_range s.toBandSize s.cold s.source mv)
      (by linarith only [low,up,s.lp,s.bounds.2])
    simp only [seamPeriod,s.fixed,Bool.false_eq_true,↓reduceIte] at g
    exact End.away_wrap g
  have farQ (u) (hu : u ∈ X) (out : u ∉ End.down q W) :
      End.width a j ≤ sepDist q u.1 (q.wrap b.1) := by
    rw [show X = joined r j p q ν x Z from rfl,joined_eq,wrapped_labels] at hu
    rw [show W = innerCloud r j p ν x from rfl,innerCloud,End.down_union,mem_union] at out
    obtain ⟨v,hv,rfl⟩ := mem_image.mp ((mem_union.mp hu).resolve_right (not_or.mp out).2)
    have large : 2*a.R j ≤ rad v := by
      by_contra! small
      apply (not_or.mp out).1
      have lo : a.R j ≤ rad v := (mem_filter.mp hv).2.1.resolve_left (by decide)
      exact mem_image.mpr ⟨_,mem_image.mpr ⟨v,End.band_mem.mpr
        ⟨(mem_filter.mp hv).1,lo,small⟩,rfl⟩,Prod.ext (congrArg q.wrap (s.from_source small).symm) rfl⟩
    have up := s.low' hv (by exact_mod_cast large : (2:ℝ)*a.R j ≤ rad v)
    exact s.far_q short (s.bound hv) (by linarith only [low,up,s.lp,s.bounds.2])
  have eq := bit_in_window s.toContext br hP hb (s.inner_prescribed.trans subset_union_right) farP hk
  rw [bit_in_window s.toContext br hQ hb s.inner_joined farQ hk,← eq]
  have supp := s.source.2.2
  simp only [s.fixed,Bool.false_eq_true,↓reduceIte] at supp
  have pos : 0 < r.gamma j p ν x.physical := supp.1
  rw [Run.gamma] at pos
  split at pos
  · exact prod_ne_zero_iff.mp (prod_ne_zero_iff.mp (right_ne_zero_of_mul pos.ne') _
      (mem_union_left _ src)) _ (mem_range.mpr (Nat.lt_succ_of_le hk))
  exact (lt_irrefl _ pos).elim

end Stitch
end Orient.Swap.Str
