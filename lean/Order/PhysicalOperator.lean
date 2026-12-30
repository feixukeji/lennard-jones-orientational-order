import Order.WallFrame
import Order.GraphPressure

/-! Both operators use the axes at the root for the output. In the
actual operator the input is first returned to physical coordinates. -/
noncomputable section
open LJ Real Finset MeasureTheory
open scoped Classical ENNReal
namespace Orient.Vib.Pinned.Net
open Concrete

variable {b : Record} {p : Period} {y : b.Space} {l q : ℝ} (G : Net b p y l q) {m : ℕ}

def physicalFee (a : Params) (d : TestIndex b m) (x : b.Space) :=
  let k := d.2.1.val
  wall (√(2^k) * frob ((tests (2^k)).get d.2.2 (G.physicalPatch d.1 x)) / a.b)

def testCoords (d : TestIndex b m) : Patch →ₗ[ℝ] Vec 4 :=
  fourCoords.comp (testMap (List.get_mem _ d.2.2))

def wallBase (A : Frames b) (a : Params) (d : TestIndex b m) :=
  (√(2^d.2.1.val)/a.b) • testCoords d (A d.1 ∘ offset G.frame (G.root d.1))

lemma diff_scale (phys : Bool) (t : ℝ) (x : b.Space) (s : G.Sites) (v : Lattice) :
    G.diff phys (t • x) s v = t • G.diff phys x s v := by
  have zero : G.diff phys 0 s v = 0 := by
    simpa only [one_smul,add_zero,left_eq_add] using G.diff_linear phys 0 0 1 s v
  simpa only [zero,zero_add] using G.diff_linear phys 0 x t s v

def inFrame (A : Frames b) (i : Fin b.free) : InputVec b →ₗ[ℝ] Patch where
  toFun z := A i ∘ G.diff true (axesBack A z) (G.root i)
  map_add' x y := by
    funext v
    simp only [map_add,Function.comp_apply,Pi.add_apply]
    have e := G.diff_linear true (axesBack A x) (axesBack A y) 1 (G.root i) v
    simp only [one_smul] at e
    rw [e,map_add]
  map_smul' t x := by
    funext v
    simp only [map_smul,Function.comp_apply,Pi.smul_apply,RingHom.id_apply,G.diff_scale]

def physicalOp (A : Frames b) (a : Params) (d : TestIndex b m) :
    InputVec b →L[ℝ] Vec 4 :=
  (√(2^d.2.1.val)/(a.b*√a.β)) •
    ((testCoords d).comp (G.inFrame A d.1)).toContinuousLinearMap

def movingTest (A : Frames b) (a : Params) (n : ℕ) (d : TestIndex b m) :=
  moving n (G.wallBase A a d) (G.physicalOp A a d) (G.operator a d)

lemma physical_eval (A : Frames b) {a : Params} (hb : 0 < a.b) (hβ : 0 < a.β)
    (d : TestIndex b m) (Q : Measure b.Space) (hy : y = ∫ z, z ∂Q) (x : b.Space) :
    G.physicalFee a d x = wall ‖G.wallBase A a d + G.physicalOp A a d (toInput b A a.β Q x)‖ := by
  let k := d.2.1.val
  let P := G.physicalPatch d.1 x
  let O := A d.1 ∘ offset G.frame (G.root d.1)
  let X := A d.1 ∘ G.diff true (x-y) (G.root d.1)
  have eq : A d.1 ∘ P = O + X := by
    funext v
    simp only [P,O,X,physicalPatch,Function.comp_apply,Pi.add_apply,map_add]
  have input : G.inFrame A d.1 (toInput b A a.β Q x) = √a.β • X := by
    funext v
    change A d.1 (G.diff true (axesBack A (toInput b A a.β Q x)) (G.root d.1) v) = _
    rw [axes_input,← hy,G.diff_scale,map_smul]
    rfl
  have scale : √(2^k)/(a.b*√a.β)*√a.β = √(2^k)/a.b := by
    have := sqrt_pos.mpr hβ
    field_simp
  change wall _ = wall ‖(√(2^k)/a.b) • testCoords d O +
    (√(2^k)/(a.b*√a.β)) • testCoords d (G.inFrame A d.1 (toInput b A a.β Q x))‖
  rw [input,map_smul,smul_smul,scale,← smul_add,← map_add,← eq,norm_smul,
    Real.norm_of_nonneg (by positivity)]
  have e : ‖testCoords d (A d.1 ∘ P)‖ = frob ((tests (2^k)).get d.2.2 P) := by
    change ‖fourCoords ((tests (2^k)).get d.2.2 (A d.1 ∘ P))‖ = _
    rw [fourCoords_norm,test_isometry _ _ (List.get_mem _ d.2.2)]
    simp only [k,frob,LinearIsometryEquiv.norm_map]
  rw [e,div_mul_eq_mul_div]

end Orient.Vib.Pinned.Net
