import Order.ScoreMoment
import Order.TestFamily
import Order.TestTrace
import Order.ForceGap
import Order.PhysicalHessian

/-! Physical axes expressed in the lattice coordinates at a given
spoke. The column field lives on the set of directed spokes. -/
noncomputable section
open LJ LJ.Local Real Finset
open scoped Classical
namespace Orient.Vib.Pinned.Net
open Concrete Wedge

variable {b : Record} {p : Period} {y : b.Space} {l q : ℝ} (G : Net b p y l q)

def localAxes (a : G.Angles) (s : G.Sites) :=
  (rotP (a s.1)).trans (G.axes false s)

def columnsAt (a : G.Angles) (s : G.Sites) : Patch :=
  fun v => Fans.direction a (move G.frame v s)

def chartError (a : G.Angles) (s : G.Sites) : Patch :=
  (G.localAxes a s ∘ offset G.frame s) - triPoint l

def siteTurn (a : G.Angles) (s t : G.Sites) :=
  principalTurn (Fans.direction a s) (Fans.direction a t)

lemma local_normal (a : G.Angles) (s : G.Sites) (z : Plane) :
    G.localAxes a s (rotJ z) = rotJ (G.localAxes a s z) := by
  obtain ⟨t,eq⟩ := spin_angle s.2
  simp only [localAxes,axes, Bool.false_eq_true,↓reduceIte,
    LinearIsometryEquiv.trans_apply,← eq,normal_turn]

lemma local_turn (a : G.Angles) (s : G.Sites) (z : Plane) (t : ℝ) :
    G.localAxes a s (rotP t z) = rotP t (G.localAxes a s z) := by
  rw [expand_turn,map_add,map_smul,map_smul,G.local_normal,← expand_turn]

lemma local_direction (a : G.Angles) (s : G.Sites) (k : Fin 6) :
    G.localAxes a s (Fans.direction a (adjust G.ext.layout k s)) = pt (eu k) := by
  change (symmetry s.2 false).Q.symm (rotP (a s.1)
    ((rotP (a s.1)).symm (pt (eu (s.2+k))))) = _
  rw [LinearIsometryEquiv.apply_symm_apply]
  apply (symmetry s.2 false).Q.injective
  rw [LinearIsometryEquiv.apply_symm_apply,symmetry_eu]
  rfl

lemma local_first (a : G.Angles) (s : G.Sites) :
    G.localAxes a s (Fans.direction a s) = pt (eu 0) := by
  simpa only [show adjust G.ext.layout 0 s = s from Prod.ext rfl (add_zero _)] using
    G.local_direction a s 0

lemma local_root (a : G.Angles) (i : Fin b.free) :
    G.localAxes a (G.root i) = G.toFrames a i := by
  have eq : (symmetry 0 false).Q = LinearIsometryEquiv.refl ℝ Plane := by
    ext1 x
    refine congrFun (ext_direction (A := (symmetry 0 false).Q) (B := id)
      (d := pt (eu 0)) (Rigid.unit_norm 0) ?_ ?_ ?_ ?_) x
    · simp [symmetry_eu,indexDir]
    · simp [symmetry_normal,signed,symmetry_eu,indexDir]
    all_goals intros; simp only [id,map_add,map_smul]
  ext1 x
  change (symmetry 0 false).Q.symm ((G.toFrames a i) x) = _
  rw [eq]
  rfl

lemma axes_relation (a : G.Angles) (s t : G.Sites) (x : Plane) :
    G.localAxes a s x = rotP (G.siteTurn a s t) (G.localAxes a t x) := by
  let d := Fans.direction a s
  have hd : ‖d‖ = 1 := by simp [d,Fans.direction,Rigid.unit_norm]
  have along : G.localAxes a s d = rotP (G.siteTurn a s t) (G.localAxes a t d) := by
    have turn : rotP (G.siteTurn a s t) d = Fans.direction a t :=
      (principal_spec hd (by simp [Fans.direction,Rigid.unit_norm])).1
    rw [← G.local_turn,turn,G.local_first,G.local_first]
  have normal : G.localAxes a s (rotJ d) =
      rotP (G.siteTurn a s t) (G.localAxes a t (rotJ d)) := by
    rw [G.local_normal,G.local_normal,along,normal_turn]
  refine congrFun (ext_direction (A := G.localAxes a s)
    (B := fun z => rotP (G.siteTurn a s t) (G.localAxes a t z)) hd along normal ?_ ?_) x
  all_goals intros; simp only [map_add,map_smul]

lemma turn_le (a : G.Angles) (s t : G.Sites) :
    |G.siteTurn a s t| ≤ 2*‖Fans.direction a t-Fans.direction a s‖ :=
  (principal_spec (by simp [Fans.direction,Rigid.unit_norm])
    (by simp [Fans.direction,Rigid.unit_norm])).2

end Orient.Vib.Pinned.Net
