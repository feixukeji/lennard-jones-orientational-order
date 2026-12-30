import Order.StitchWindows

noncomputable section
open LJ LJ.Local Finset Real
open scoped Classical
namespace Orient.Swap.Str
open Concrete

variable {a : Params} {U : Correction} {j : ℕ} {p q : Period} {ν : Channel}
    {x y : Seam} {Z : Patch} {v : Lattice}

lemma hard_positive {X : Cloud} {η : ℝ} (pos : 0 < η) (sep : separated q η X) :
    0 < hardFactor η q X := by
  apply Real.sqrt_pos.mpr
  refine prod_pos fun u hu => prod_pos fun b hb => ?_
  obtain ⟨ne,hb⟩ := mem_erase.mp hb
  have gap := div_pos (sub_pos.mpr (sep u hu b hb ne.symm)) pos
  have first : 0 < stepFn ((sepDist q u.1 b.1 - η)/η) := by
    rw [stepFn,ite_eq_left gap]
    exact Real.exp_pos _
  have second : ∀ t : ℝ, 0 ≤ stepFn t := by
    intro t
    rw [stepFn]
    split <;> positivity
  exact div_pos first (add_pos_of_pos_of_nonneg first (second _))

namespace Stitch
variable (s : Stitch a U j p q ν x y Z)
include s

omit s in
lemma band_subset :
    let r := run a U
    End.down q (bandCloud r j p ν Z) ⊆ joined r j p q ν x Z := by
  intro r
  rw [joined_eq]
  exact (image_mono _ (image_mono _ ring_subset)).trans subset_union_left

lemma band_void (mid : midRoot (a.R j) v) :
    let r := run a U
    let W := bandCloud r j p ν Z
    let Y := placed r j p ν Z
    ∀ b ∈ joined r j p q ν x Z, b ∉ End.down q W →
      End.width a j ≤ sepDist q b.1 (q.wrap (Y v)) := by
  intro r W Y b hb off
  have hv : v ∈ Ring (a.R j) := annulus_mem.mpr (by unfold midRoot at mid; omega)
  have lo : 3*(a.R j:ℝ) ≤ 2*rad v := by exact_mod_cast mid.1
  have hi : 4*(rad v:ℝ) < 19*a.R j := by exact_mod_cast mid.2
  rw [joined_eq,wrapped_labels] at hb
  rcases mem_union.mp hb with h|h
  · obtain ⟨w,hw,rfl⟩ := mem_image.mp h
    have far : 5*a.R j ≤ rad w := by
      by_contra! high
      have mw : w ∈ Ring (a.R j) := annulus_mem.mpr
        ⟨(mem_filter.mp hw).2.1.resolve_left (by decide),high⟩
      exact off (mem_image.mpr ⟨_,mem_image.mpr ⟨w,mw,rfl⟩,rfl⟩)
    have out := s.low' hw (by exact_mod_cast far : (5:ℝ)*a.R j ≤ rad w)
    have inside := s.high' hv (by linarith only [hi] : (rad v:ℝ) ≤ 4.75*a.R j)
    exact s.far_q (s.near hv) (s.bound hw) (by linarith only [out,inside,s.lp,s.bounds.2])
  obtain ⟨t,ht,rfl⟩ := mem_image.mp h
  obtain ⟨near,coord⟩ := s.core s.source (mem_image_of_mem Prod.fst ht)
  have low := s.low' (ring_subset hv) (by linarith only [lo] : (1.5:ℝ)*a.R j ≤ rad v)
  rw [q.sep_symm]
  exact s.far_q near (s.bound (ring_subset hv)) (by
    simp only [id_eq]
    linarith only [low,coord,s.lp,s.bounds.2])

theorem band_bits (br : End.bitRange a j) (d : a.c ∈ Set.Ioc (0:ℝ) (1/100))
    (mid : midRoot (a.R j) v) :
    let r := run a U
    let Y := placed r j p ν Z
    ∀ k ≤ a.topBit j, r.bit q (joined r j p q ν x Z) (q.wrap (Y v),∅) k ≠ 0 := by
  intro r Y k hk
  have hv : v ∈ Ring (a.R j) := annulus_mem.mpr (by unfold midRoot at mid; omega)
  have mem : (Y v,∅) ∈ bandCloud r j p ν Z := mem_image.mpr ⟨v,hv,rfl⟩
  have eq := bit_in_window s.toContext br s.band_small mem band_subset (s.band_void mid) hk
  have chart := placed_chart s.toContext s.fit d mid hk
  have row : scaled a Z v k =
      (lengths (fun w => Y (v+w)) 0 k).map (fun t => √(2^k)*t/a.b) := by
    rw [scaled_physical (j := j) (r.spacing j) p ν]
    simp only [lengths,zero_add]
    rfl
  have pass := s.strict v mid k hk
  rw [row] at pass
  exact (eq.trans (annulus_probability (s.bit_reach br hk).1 s.test.τ.1 br.1 chart pass)).trans_ne
    (Real.exp_pos _).ne'

lemma low_bits (br : End.bitRange a j) (hv : v ∈ ringSet (a.R j))
    (lo : 2*rad v < 3*a.R j) :
    let r := run a U
    let Y := placed r j p ν Z
    ∀ k ≤ a.topBit j, r.bit q (joined r j p q ν x Z) (q.wrap (Y v),∅) k ≠ 0 := by
  intro r Y
  have start : a.R j ≤ rad v := (mem_filter.mp hv).2.1.resolve_left (by decide)
  have low : (rad v:ℝ) ≤ 1.5*a.R j := by
    have t : 2*(rad v:ℝ) < 3*a.R j := by exact_mod_cast lo
    linarith only [t]
  have small : rad v < 2*a.R j := by omega
  have mem : (Y v,∅) ∈ innerCloud r j p ν x := mem_union_left _ (mem_image.mpr
    ⟨v,End.band_mem.mpr ⟨(mem_filter.mp hv).1,start,small⟩,Prod.ext (s.from_source small).symm rfl⟩)
  have upper := s.high' (annulus_mem.mpr ⟨start,by omega⟩) low
  exact s.inner_bits br mem (upper.trans (mul_le_mul_of_nonneg_right (by norm_num) s.lp.le))

end Stitch
end Orient.Swap.Str
