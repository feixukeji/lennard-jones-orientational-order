import Order.SpokeChart

noncomputable section
open LJ Real Finset
open scoped Classical
namespace Orient.Vib.Pinned.Net
open Concrete

variable {b : Record} {p : Period} {y : b.Space} {l q R : ℝ}
    (G : Net b p y l q) {s : G.Sites} {M : ℕ} {D : Finset Lattice}
    {ζ : Lattice → ℝ} {w : InputVec b}

def innerSpokes (s : G.Sites) (D : Finset Lattice) (R : ℝ) :=
  (Block.interior D R ×ˢ univ).image (G.oriented s)

lemma sample_miss (chart : G.chartAt s M) (size : narrow D M) (hr : 2*R ≤ M)
    (safe : Block.Protected D R ζ)
    (supp : G.supported s D ζ ((flatten b).symm w))
    {i : G.Sites} (outside : i ∉ G.innerSpokes s D R) {v : Lattice} (hv : (hex v:ℝ) ≤ R) :
    G.sampleMap false i v w = 0 := by
  let u := (flatten b).symm w
  have vanish (x : Lattice) (hx : (hex x:ℝ) ≤ R) :
      G.components false u (move G.frame x i) = 0 := by
    have zero : G.lift u (move G.frame x i).1 = 0 := by
      by_contra live
      exact outside (G.sees_root chart size hr safe supp (i := i) hx live)
    rw [components, zero, map_zero]
  have h0 : (hex (0:Lattice):ℝ) ≤ R := (Nat.cast_le.mpr (Nat.zero_le (hex v))).trans hv
  have start := vanish 0 h0
  rw [move_zero] at start
  change G.diff false u i v = 0
  rw [G.diff_eq, vanish v hv, start, sub_zero]

lemma inner_sum (chart : G.chartAt s M) (size : narrow D M)
    (J : Finset G.Sites) (F : G.Sites → ℝ)
    (includeAll : ∀ x ∈ Block.interior D R, ∀ h, G.oriented s (x,h) ∈ J)
    (off : ∀ i ∈ J, i ∉ G.innerSpokes s D R → F i = 0) :
    ∑ i ∈ J, F i = ∑ x ∈ Block.interior D R, ∑ h : Fin 6, F (G.oriented s (x,h)) := by
  have sub : G.innerSpokes s D R ⊆ J := by
    unfold innerSpokes
    exact image_subset_iff.mpr fun a ha => includeAll a.1 (mem_product.mp ha).1 a.2
  have room : Block.interior D R ⊆ ball M := (filter_subset _ _).trans size.sub
  rw [← sum_subset sub off, innerSpokes, sum_image (G.oriented_inj chart room), sum_product]

end Orient.Vib.Pinned.Net
