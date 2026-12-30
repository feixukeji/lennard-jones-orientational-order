import Order.FittingSites
import Order.StripMembers
import Order.TrialAngle

/-! Conditional tests for the actual fit. Only singletons, the four
fitting blocks, and the rectangles read by the old selection are needed. -/
noncomputable section
open LJ LJ.Local Real Finset
open scoped Classical
namespace Orient.Rec
open Concrete

abbrev Observation := Finset Lattice × ℕ

def singles (R : ℕ) : Finset Observation :=
  (extend (patch R true)).image fun v => ({v},1)

def fits (R : ℕ) : Finset Observation :=
  fitDirs.image fun v => (fitBox R v,R)

def stripReads (a : Params) (R k : ℕ) : Finset Observation :=
  (rectangles a R k).toFinset.image fun D => (D,mesh a R k)

def windows (a : Params) (i : ℕ) : Finset Observation :=
  let n := a.R i
  singles n ∪ fits n ∪ (Icc 1 (12*Nat.clog 2 n)).biUnion (stripReads a n)

def relativeSize (R h : ℕ) := (R:ℝ)/h

def readings (a : Params) (i : ℕ) (W : Patch) (e : ℝ) :=
  ∀ m ∈ windows a i, ‖mean m.1 W‖ ≤ e*(relativeSize (a.R i) m.2)^(1/8:ℝ)

variable {a : Params} {i : ℕ} {W : Patch} {e : ℝ}

lemma read_single (h : readings a i W e) (v : Lattice) (hv : v ∈ extend (patch (a.R i) true)) :
    ‖W v‖ ≤ e*(a.R i:ℝ)^(1/8:ℝ) := by
  have m : (({v},1) : Observation) ∈ windows a i := mem_union_left _ (mem_union_left _
    (mem_image.mpr ⟨v,hv,rfl⟩))
  simpa [mean,relativeSize] using h _ m

lemma read_fit (hr : 0 < a.R i) (h : readings a i W e) (v) (hv : v ∈ fitDirs) :
    ‖mean (fitBox (a.R i) v) W‖ ≤ e := by
  have m : (fitBox (a.R i) v,a.R i) ∈ windows a i := mem_union_left _
    (mem_union_right _ (mem_image.mpr ⟨v,hv,rfl⟩))
  simpa [relativeSize,(Nat.cast_pos (α := ℝ) |>.mpr hr).ne'] using h _ m

lemma read_strip (h : readings a i W e) {k : ℕ} (hk : k ∈ Icc 1 (12*Nat.clog 2 (a.R i)))
    {D : Finset Lattice} (hd : D ∈ rectangles a (a.R i) k) :
    ‖mean D W‖ ≤ e*((a.R i:ℝ)/mesh a (a.R i) k)^(1/8:ℝ) :=
  h (D,mesh a (a.R i) k) (mem_union_right _ (mem_biUnion.mpr
    ⟨k,hk,mem_image.mpr ⟨D,List.mem_toFinset.mpr hd,rfl⟩⟩))

lemma window_range (hr : 64 ≤ a.R i)
    (meshPos : ∀ k ∈ Icc 1 (12*Nat.clog 2 (a.R i)), 0 < mesh a (a.R i) k)
    {m : Observation} (hm : m ∈ windows a i) :
    0 < m.2 ∧ m.2 ≤ a.R i ∧ m.1 ⊆ extend (patch (a.R i) true) := by
  rcases mem_union.mp hm with h|h
  · rcases mem_union.mp h with h|h
    · obtain ⟨v,hv,rfl⟩ := mem_image.mp h
      exact ⟨one_pos,by dsimp; omega,singleton_subset_iff.mpr hv⟩
    obtain ⟨v,hv,rfl⟩ := mem_image.mp h
    exact ⟨by dsimp; omega,le_rfl,fun _ hw => Swap.in_extended
      (collar_patch (fit_inside hr hv hw))⟩
  obtain ⟨k,hk,h⟩ := mem_biUnion.mp h
  obtain ⟨D,hD,rfl⟩ := mem_image.mp h
  exact ⟨meshPos k hk,(Swap.Str.mesh_le a (a.R i) k).trans (Nat.div_le_self _ _),
    fun _ m => Swap.in_extended ((strip_members (mem_Icc.mp hk).1
      (meshPos k hk) (List.mem_toFinset.mp hD)).1 m)⟩

end Orient.Rec
