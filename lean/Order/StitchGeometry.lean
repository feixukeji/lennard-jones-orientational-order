import Order.OutputBand

/-! Inner and outer data needed for the periodic seam with an old core.
The inner witness always refers to the original prescribed seam, even
on the second pass. -/
noncomputable section
open LJ LJ.Local Finset Real
open scoped Classical
namespace Orient.Swap.Str
open Concrete

structure Stitch (a : Params) (U : Correction) (j : ℕ) (p q : Period) (ν : Channel)
    (x y : Seam) (Z : Patch) : Prop extends End.Context a U j p q ν where
  source : x ∈ (run a U).seams j p ν
  coreFlag : x.oldCore = true
  fixed : x.periodic = false
  exterior : y ∈ (run a U).seams j p ν
  periodic : y.periodic = true
  insideEq : ∀ i, rad i < 2*a.R j → Z i = x.field i
  outsideEq : ∀ i, 9*a.R j ≤ 2*rad i → Z i = y.field i
  fit : fitField a j ((run a U).spacing j) true true Z
  strict : middleStrict a j Z

def wrappedSites (b : Period) (Y : Patch) (V : Finset Lattice) := End.down b (End.sites Y V)

lemma wrapped_labels (b : Period) (Y : Patch) (V : Finset Lattice) :
    wrappedSites b Y V = V.image fun i => (b.wrap (Y i),(∅:Bits)) := by
  rw [wrappedSites,End.down_rep,End.sites,image_image]
  rfl

lemma wrapped_union (b : Period) (Y : Patch) (V W : Finset Lattice) :
    wrappedSites b Y (V ∪ W) = wrappedSites b Y V ∪ wrappedSites b Y W := by
  rw [wrapped_labels,wrapped_labels,wrapped_labels,image_union]

def joined (r : Run) (j : ℕ) (p q : Period) (ν : Channel) (x : Seam) (Z : Patch) :=
  (outputSeam r j p q ν true true x.core Z).physical

lemma joined_eq (r : Run) (j : ℕ) (p q : Period) (ν : Channel) (x : Seam) (Z : Patch) :
    joined r j p q ν x Z =
      wrappedSites q (placed r j p ν Z) (ringSet (r.a.R j)) ∪ End.down q x.core := rfl

variable {a : Params} {U : Correction} {j : ℕ} {p q : Period} {ν : Channel}
    {x y : Seam} {Z : Patch} {v : Lattice}

lemma ring_subset {R : ℕ} : Ring R ⊆ ringSet R :=
  fun _ m => in_supplied (annulus_mem.mp m).1 (annulus_mem.mp m).2

lemma ring_outer {R : ℕ} {o : Bool} (h : v ∈ ringSet R) :
    v ∈ supplied R o true := by
  obtain ⟨box,lo,_⟩ := mem_filter.mp h
  exact mem_filter.mpr ⟨box,Or.inr (lo.resolve_left (by decide)),Or.inl rfl⟩

namespace Stitch
variable (s : Stitch a U j p q ν x y Z)
include s

lemma from_source (hv : rad v < 2*a.R j) :
    placed (run a U) j p ν Z v = seamField (run a U) j p ν x v := by
  simp only [placed,seamField,physical,s.insideEq v hv]

lemma from_end (hv : 9*a.R j ≤ 2*rad v) :
    placed (run a U) j p ν Z v = seamField (run a U) j p ν y v := by
  simp only [placed,seamField,physical,s.outsideEq v hv]

lemma prescribed :
    x.physical = wrappedSites p (seamField (run a U) j p ν x) (Ring (a.R j)) ∪
      End.down p x.core := by
  have h := End.physical_eq s.ref s.angle_eq s.source
  simpa only [wrappedSites,seamPeriod,s.fixed,s.coreFlag,Bool.false_eq_true,↓reduceIte] using h

lemma periodic_eq :
    y.physical = wrappedSites q (seamField (run a U) j p ν y)
      (supplied (a.R j) y.oldCore true) ∪ End.down q y.core := by
  have h := End.physical_eq s.ref s.angle_eq s.exterior
  simpa only [wrappedSites,seamPeriod,s.periodic,↓reduceIte] using h

lemma long_p : 100*End.length (run a U) j ≤ p.L := by
  simpa only [seamPeriod,s.fixed,Bool.false_eq_true,↓reduceIte] using s.long x

lemma long_q : 100*End.length (run a U) j ≤ q.L := by
  simpa only [seamPeriod,s.periodic,↓reduceIte] using s.long y

lemma far_q {b d : Plane}
    (hb : ‖b-centre (a.R j) p ν‖ ≤ 9*End.length (run a U) j)
    (hd : ‖d-centre (a.R j) p ν‖ ≤ 88*End.length (run a U) j)
    (gap : End.coord a j p ν b + 2*End.width a j ≤ End.coord a j p ν d) :
    End.width a j ≤ sepDist q (q.wrap d) (q.wrap b) := by
  apply End.away_wrap
  simpa only [seamPeriod,s.periodic,↓reduceIte] using s.far_shift y hb hd gap

lemma near (hv : v ∈ Ring (a.R j)) :
    ‖placed (run a U) j p ν Z v-centre (a.R j) p ν‖ ≤ 9*End.length (run a U) j := by
  have b := (annulus_mem.mp hv).2.le
  exact (motion_upper s.toBandSize (placed_near s.toContext s.fit (ring_subset hv))
    (by exact_mod_cast b : (rad v:ℝ) ≤ 5*a.R j)).trans (mul_le_mul_of_nonneg_right
      (by norm_num) s.lp.le)

lemma bound (hv : v ∈ ringSet (a.R j)) :
    ‖placed (run a U) j p ν Z v-centre (a.R j) p ν‖ ≤ 88*End.length (run a U) j := by
  have b : rad v ≤ 50*a.R j := by
    have m := (mem_filter.mp hv).1
    simp only [Concrete.square,mem_product,mem_Ico] at m
    unfold rad
    omega
  exact (motion_upper s.toBandSize (placed_near s.toContext s.fit hv)
    (by exact_mod_cast b : (rad v:ℝ) ≤ 50*a.R j)).trans (mul_le_mul_of_nonneg_right
      (by norm_num) s.lp.le)

lemma position' (hv : v ∈ ringSet (a.R j)) :
    let r := run a U
    |End.coord a j p ν (placed r j p ν Z v)-r.spacing j*rad v| ≤ End.length r j/500 := by
  intro r
  let T := motion (a.R j) (r.spacing j) p ν v
  let Y := placed r j p ν Z v
  let f := End.coord a j p ν
  have e : r.spacing j*rad v = f T := (End.rho_motion s.pos ..).symm
  have g : ‖Y-T‖ ≤ End.length r j/1000 := placed_near s.toContext s.fit hv
  have h₁ : f Y ≤ f T + 2*‖Y-T‖ := End.rho_le ..
  have h₂ : f T ≤ f Y + 2*‖T-Y‖ := End.rho_le ..
  rw [norm_sub_rev] at h₂
  rw [e]
  exact abs_le.mpr ⟨by change _ ≤ f _ - _; linarith,by change f _ - _ ≤ _; linarith⟩

lemma low' (hv : v ∈ ringSet (a.R j)) {t : ℝ} (h : t*a.R j ≤ rad v) :
    (t-0.002)*End.length (run a U) j ≤ End.coord a j p ν (placed (run a U) j p ν Z v) := by
  have b := (abs_le.mp (s.position' hv)).1
  simp only [End.length,show (run a U).a = a from rfl] at b ⊢
  linarith only [b,mul_le_mul_of_nonneg_left h s.pos.le]

lemma high' (hv : v ∈ Ring (a.R j)) {t : ℝ} (h : (rad v:ℝ) ≤ t*a.R j) :
    End.coord a j p ν (placed (run a U) j p ν Z v) ≤ (t+0.002)*End.length (run a U) j := by
  have b := (abs_le.mp (s.position' (ring_subset hv))).2
  simp only [End.length,show (run a U).a = a from rfl] at b ⊢
  linarith only [b,mul_le_mul_of_nonneg_left h s.pos.le]

lemma band_small : End.RateCloud (End.length (run a U) j) (centre (a.R j) p ν)
    (bandCloud (run a U) j p ν Z) q := by
  refine ⟨s.lp,s.long_q,?_⟩
  intro b hb
  obtain ⟨v,hv,rfl⟩ := mem_image.mp hb
  exact s.near hv

end Stitch
end Orient.Swap.Str
