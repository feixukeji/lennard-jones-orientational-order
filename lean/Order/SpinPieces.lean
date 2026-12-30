import Order.RotationTest
import Order.LatticeThird

noncomputable section
open LJ Real Finset MeasureTheory
open scoped Classical
namespace Orient.Vib.Pinned.Net
open Concrete FinVol

variable {b : Record} {p : Period} {y : b.Space} {l q : ℝ} {a : Params}

def deepSet (G : Net b p y l q) (v : Lattice) :=
  univ.filter fun s => G.pairDeep s v

def pairRotation (G : Net b p y l a.analytic) (θ : G.Angles) (V : Finset Lattice)
    (z : InputVec b) :=
  ∑ v ∈ V, ∑ s ∈ G.deepSet v, G.pairScore θ s v z z

def pairOffset (G : Net b p y l q) (a : Params) (θ : G.Angles) (s : G.Sites) (v : Lattice)
    (z : InputVec b) :=
  fderiv ℝ (Mod.pairJoint a) (triPoint l v,G.naturalRead s z v) (G.chartError θ s v,0)

def offsetPairs (G : Net b p y l q) (a : Params) (θ : G.Angles) (V : Finset Lattice)
    (z : InputVec b) :=
  ∑ v ∈ V, ∑ s ∈ G.deepSet v, G.pairOffset a θ s v z

def listOffset (G : Net b p y l q) (a : Params) (U : Correction) (θ : G.Angles) (k : ℕ)
    (s : G.Sites) (z : InputVec b) :=
  Mod.listDrift a U (offsets (listRadius a*2^k)) k (triPoint l)
    (G.naturalRead s z) (G.chartError θ s) 0

def offsetLists (G : Net b p y l q) (a : Params) (U : Correction) (θ : G.Angles) (n : ℕ)
    (z : InputVec b) :=
  ∑ k ∈ range n, ∑ s ∈ G.core (listRadius a) k, G.listOffset a U θ k s z

variable (G : Net b p y l a.analytic)

lemma deep_active (hl : 0 < l) (fixed : b.K = univ.image (fun i => p.wrap (b.pin i)))
    (card : (b.placed p y).card = b.fixed+b.free) {v : Lattice} (hv : v ≠ 0) :
    G.deepSet v ⊆ G.activeSpokes := by
  intro s hs
  have h : 0 < ‖pt v‖ := zero_lt_one.trans_le (Mod.tri_le hv 1)
  exact mem_product.mpr ⟨G.positive_active hl fixed card s
    (lt_of_lt_of_le (by positivity : 0 < 500*‖pt v‖) (mem_filter.mp hs).2),mem_univ _⟩

lemma pair_split_drift (hl : 0 < l) (pin : b.K.Nonempty)
    (fixed : b.K = univ.image (fun i => p.wrap (b.pin i)))
    (θ : G.Angles) (R : ℝ) {V : Finset Lattice}
    (reg : ∀ v ∈ V, ∀ q : Plane, ContDiffAt ℝ 2 (Mod.pairJoint a) (triPoint l v,q)) (z : InputVec b) :
    G.routedDrift a θ R V z = G.offsetPairs a θ V z + G.pairRotation θ V z := by
  rw [routedDrift,offsetPairs,pairRotation,← sum_add_distrib]
  refine sum_congr rfl fun v hv => ?_
  have sub : G.deepSet v ⊆ G.pairRoots R v := fun s hs =>
    mem_filter.mpr ⟨mem_univ _,.inr (G.deep_routed hl pin fixed (mem_filter.mp hs).2)⟩
  have eq : (G.pairRoots R v).filter (fun s => G.pairDeep s v) = G.deepSet v :=
    Subset.antisymm (fun s hs => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hs).2⟩)
      (fun s hs => mem_filter.mpr ⟨sub hs,(mem_filter.mp hs).2⟩)
  simp only [pairDrift,← sum_filter,eq,← sum_add_distrib]
  refine sum_congr rfl fun s _ => ?_
  rw [show (G.chartError θ s v,G.shiftRead θ s z v) =
    (G.chartError θ s v,(0:Plane))+(0,G.shiftRead θ s z v) by simp,map_add,
    Mod.pair_gradient _ (reg v hv _),pairScore,ContinuousLinearMap.comp_apply,G.tiltMap_apply]
  rfl

lemma list_split_drift {U : Correction} {L : ℝ} (mar : Margin a (l/2)) (reg : Regular a.η L U)
    (θ : G.Angles) (n : ℕ) (z : InputVec b) :
    G.driftTotal a U θ n z = G.offsetLists a U θ n z + G.totalScore a U θ n z z := by
  have hl : 0 < l := by linarith only [mar.gap,mar.eta]
  simp only [driftTotal,offsetLists,totalScore,_root_.sum_apply,← sum_add_distrib]
  refine sum_congr rfl fun k _ => sum_congr rfl fun s _ => ?_
  rw [G.listScore_eval mar reg]
  exact Mod.listDrift_add mar reg (by simp [offsets_iff]) (tri_apart (half_lt_self hl) _)
    (triPoint_zero _) (G.natural_zero ..) (G.chartError_zero ..) (G.shift_zero ..) _

end Orient.Vib.Pinned.Net
