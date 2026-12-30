import Order.GraphLongWall
import Order.ChosenLayer
import Order.LayerCoercive
import Order.LongPairs

/-! Short and long forces on intrinsic differences use the same
coordinates. A single-site test can affect at most twelve oriented
roots for any given offset. -/
noncomputable section
open LJ Real Finset MeasureTheory
open scoped Classical
namespace Orient.Vib.Pinned.Net
open Concrete

variable {b : Record} {p : Period} {y : b.Space} {l q : ℝ} (G : Net b p y l q)

def atFree (i : Fin b.free) : Finset G.Sites := {G.ext.map i} ×ˢ univ

def ends (i : Fin b.free) (v : Lattice) :=
  G.atFree i ∪ (G.atFree i).image (move G.frame v).symm

lemma ends_card (i : Fin b.free) (v : Lattice) : ((G.ends i v).card:ℝ) ≤ 12 := by
  have six : (G.atFree i).card = 6 := by simp [atFree]
  exact_mod_cast (show (G.ends i v).card ≤ 12 by
    refine (card_union_le _ _).trans ?_
    rw [card_image_of_injective _ (move G.frame v).symm.injective,six])

lemma component_off {i : Fin b.free} {z : InputVec b} (h : singleSite i z)
    (s : G.Sites) (miss : s ∉ G.atFree i) :
    G.components false ((flatten b).symm z) s = 0 := by
  by_cases active : s.1 ∈ G.ext.active
  · obtain ⟨j,_,e⟩ := mem_image.mp active
    have ne : i ≠ j := fun eq => miss (mem_product.mpr
      ⟨mem_singleton.mpr (e.symm.trans (congrArg G.ext.map eq.symm)),mem_univ _⟩)
    rw [components,← e,G.at_map,h _ ne,map_zero]
  exact G.active _ _ s active

lemma sample_off {i : Fin b.free} {z : InputVec b} (h : singleSite i z)
    {s : G.Sites} {v : Lattice} (miss : s ∉ G.ends i v) : G.sampleMap false s v z = 0 := by
  have a : s ∉ G.atFree i := fun h => miss (mem_union_left _ h)
  have b : move G.frame v s ∉ G.atFree i := fun h =>
    miss (mem_union_right _ (mem_image.mpr ⟨_,h,Equiv.symm_apply_apply _ _⟩))
  change G.diff false ((flatten _).symm z) s v = 0
  rw [diff_eq,G.component_off h _ b,G.component_off h _ a,sub_zero]

def pairTerm (a : Params) (s : G.Sites) (v : Lattice) (z : InputVec b) :=
  pair a (triPoint l v) (G.sampleMap false s v z)

def rootDrive (a : Params) (J : Finset G.Sites) (v : Lattice) (z w : InputVec b) :=
  (∑ s ∈ J, fderiv ℝ (G.pairTerm a s v) z w) / 12

lemma pair_deriv {a : Params} (mar : Margin a l) (s : G.Sites)
    {v : Lattice} (hv : v ≠ 0) (z w : InputVec b) :
    fderiv ℝ (G.pairTerm a s v) z w =
      fderiv ℝ (pair a (triPoint l v)) (G.sampleMap false s v z) (G.sampleMap false s v w) := by
  have sm := (pair_smooth mar (Mod.tri_le hv l)).differentiable (by norm_num)
  exact congrArg (fun h : InputVec b →L[ℝ] ℝ => h w)
    (((sm _).hasFDerivAt.comp z (G.sampleMap false s v).hasFDerivAt).fderiv)

end Orient.Vib.Pinned.Net
