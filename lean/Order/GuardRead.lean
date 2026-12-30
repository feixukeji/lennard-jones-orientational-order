import Order.GuardTable
import Order.AngleTrace
import Order.ScaleSeries

/-! Both displacement fields in a single choice of output axes. -/
noncomputable section
open LJ Real Filter Finset
open scoped Classical
namespace Orient.Vib.Pinned.Net
open Concrete

variable {b : Record} {p : Period} {y : b.Space} {l q B : ℝ}
    (G : Net b p y l q) {k : ℕ} {s : G.Sites}

def naturalRead (s : G.Sites) (z : InputVec b) : Patch := fun i => G.sampleMap false s i z

def shiftRead (θ : G.Angles) (s : G.Sites) (z : InputVec b) : Patch :=
  fun i => G.misalignment θ s i z

def movedRead (θ : G.Angles) (s : G.Sites) (z : InputVec b) : Patch :=
  G.naturalRead s z + G.shiftRead θ s z

lemma natural_read (s : G.Sites) (z : InputVec b) :
    G.naturalRead s z = G.diff false ((flatten b).symm z) s := rfl

lemma moved_read (θ : G.Angles) (s : G.Sites) (z : InputVec b) :
    G.movedRead θ s z = G.localAxes θ s ∘ G.diff true (axesBack (G.toFrames θ) z) s := by
  funext v
  simp only [movedRead,naturalRead,shiftRead,Pi.add_apply,misalignment,
    Function.comp_apply,add_sub_cancel]

lemma moved_zero (θ : G.Angles) (s : G.Sites) (z : InputVec b) :
    G.movedRead θ s z 0 = 0 := by rw [moved_read,Function.comp_apply,diff_zero,map_zero]

lemma natural_zero (s : G.Sites) (z : InputVec b) : G.naturalRead s z 0 = 0 :=
  G.diff_zero ..

lemma shift_zero (θ : G.Angles) (s : G.Sites) (z : InputVec b) :
    G.shiftRead θ s z 0 = 0 := by
  have h := G.moved_zero θ s z
  rwa [movedRead,Pi.add_apply,G.natural_zero,zero_add] at h

lemma moved_sep (hl : 0 < l) (hb : 5 ≤ B) (tc : TightCoverage q)
    (fixed : b.K = univ.image (fun j => p.wrap (b.pin j))) (hq : q ≤ 1/100)
    (θ : G.Angles) (m : s ∈ G.core B k) :
    Apart (l/2) (triPoint l + G.chartError θ s) (insert 0 (offsets (B*2^k))) := by
  have good (i) : Good l q (lifted b p y) (p.wrap (y i)) := by
    rw [← G.ext.positions i]
    exact G.ext.good _
  have sep := (G.core_geometry hl hb tc fixed good hq m true).2
  rw [chartError,add_sub_cancel]
  intro i hi j hj ne
  rw [Function.comp_apply,Function.comp_apply,← map_sub,LinearIsometryEquiv.norm_map]
  exact sep _ hi _ hj ne

def driftList (a : Params) (U : Correction) (θ : G.Angles) (k : ℕ) (s : G.Sites) (z : InputVec b) :=
  Mod.listDrift a U (offsets (listRadius a*2^k)) k (triPoint l)
    (G.naturalRead s z) (G.chartError θ s) (G.shiftRead θ s z)

def changeList (a : Params) (U : Correction) (θ : G.Angles) (k : ℕ) (s : G.Sites) (z : InputVec b) :=
  let V := offsets (listRadius a*2^k)
  Mod.listDifference a U V k (triPoint l + G.chartError θ s) (G.movedRead θ s z) -
    Mod.listDifference a U V k (triPoint l) (G.naturalRead s z)

def motionSize (θ : G.Angles) (T : ℝ) (s : G.Sites) (z : InputVec b) :=
  G.patchBill θ s (listWidth T) +
    ((insert 0 (offsets T)).sup' (insert_nonempty _ _) (fun v => ‖G.shiftRead θ s z v‖^2))

lemma shift_cost (θ : G.Angles) (T : ℝ) (s : G.Sites) (z : InputVec b)
    (v : Lattice) (hv : v ∈ insert 0 (offsets T)) :
    ‖G.shiftRead θ s z v‖^2 ≤ G.motionSize θ T s z :=
  (le_sup' (fun v => ‖G.shiftRead θ s z v‖^2) hv).trans
    (le_add_of_nonneg_left (G.patchBill_nn ..))

lemma motionSize_nn (θ : G.Angles) (T : ℝ) (s : G.Sites) (z : InputVec b) :
    0 ≤ G.motionSize θ T s z :=
  (sq_nonneg _).trans (G.shift_cost θ T s z 0 (mem_insert_self ..))

lemma movement_size (θ : G.Angles) (T : ℝ) (s : G.Sites) (z : InputVec b) :
    let D := √(G.motionSize θ T s z)
    (∀ v ∈ insert 0 (offsets T), ‖G.chartError θ s v‖ ≤ D) ∧
    (∀ v ∈ insert 0 (offsets T), ‖G.shiftRead θ s z v‖ ≤ D) := by
  intro D
  refine ⟨fun v hv => le_sqrt_of_sq_le ((G.patch_offset θ s (list_distance hv)).trans ?_),
    fun v hv => le_sqrt_of_sq_le (G.shift_cost θ T s z v hv)⟩
  exact le_add_of_nonneg_right ((sq_nonneg _).trans (le_sup'
    (fun v => ‖G.shiftRead θ s z v‖^2) (mem_insert_self (0:Lattice) (offsets T))))

end Orient.Vib.Pinned.Net
