import Orient.External
import Mathlib.Analysis.Convex.Gauge

/-! Radial geometry of an open convex set containing zero.
The outer layer is sent inward by a map expanding area, while each segment
of travel stays at depth comparable to that of its starting point. -/
open LJ Metric Set
noncomputable section
namespace Orient.Rigid

def depth (D : Set Plane) (x : Plane) := 1 - gauge D x
def factor (D : Set Plane) (x : Plane) := 1 - 16*depth D x
def outer (D : Set Plane) := D ∩ {x | depth D x ≤ 1/32}
def inward (D : Set Plane) (x : Plane) := factor D x • x
def destination (D : Set Plane) (x : Plane) := if depth D x ≤ 1/32 then inward D x else 0

structure Body (D : Set Plane) : Prop where
  bdd : Bornology.IsBounded D
  op : IsOpen D
  conv : Convex ℝ D
  origin : (0:Plane) ∈ D

namespace Body
variable {D : Set Plane} (h : Body D) {x y : Plane}

include h

lemma pos_iff : 0 < depth D x ↔ x ∈ D := by
  rw [depth, sub_pos]
  exact Set.ext_iff.mp (setOfPred_gauge_lt_one_eq_self_of_isOpen h.conv h.origin h.op) x

lemma pos (hx : x ∈ D) : 0 < depth D x := h.pos_iff.mpr hx

lemma lip : ∃ K, LipschitzWith K (depth D) := by
  obtain ⟨K,hK⟩ := h.conv.lipschitz_gauge (h.op.mem_nhds h.origin)
  exact ⟨_,(LipschitzWith.const (1:ℝ)).sub hK⟩

lemma cont : Continuous (depth D) := h.lip.choose_spec.continuous

lemma outer_meas : MeasurableSet (outer D) :=
  h.op.measurableSet.inter (isClosed_le h.cont continuous_const).measurableSet

lemma outer_factor (hx : x ∈ outer D) : 1/2 ≤ factor D x ∧ factor D x ≤ 1 := by
  have he : depth D x ≤ 1/32 := hx.2
  unfold factor
  constructor <;> linarith [h.pos hx.1]

lemma inward_mem (hx : x ∈ outer D) : inward D x ∈ D := by
  obtain ⟨l,r⟩ := h.outer_factor hx
  have t := h.conv h.origin hx.1 (sub_nonneg.mpr r)
    (by linarith : 0 ≤ factor D x) (by ring : 1 - factor D x + factor D x = 1)
  simpa [inward] using t

lemma inward_inj : InjOn (inward D) (outer D) := by
  intro x hx y hy e
  have ex : depth D x ≤ 1/32 := hx.2
  have ey : depth D y ≤ 1/32 := hy.2
  have hl : 0 < factor D x := by linarith [(h.outer_factor hx).1]
  have hr : 0 < factor D y := by linarith [(h.outer_factor hy).1]
  have g := congrArg (gauge D) e
  unfold inward at g e
  rw [gauge_smul_of_nonneg hl.le,gauge_smul_of_nonneg hr.le,smul_eq_mul,smul_eq_mul] at g
  have a : 17 - 16*(depth D x + depth D y) ≠ 0 := by linarith
  have de : depth D x = depth D y := by
    apply sub_eq_zero.mp
    apply (mul_eq_zero.mp (show (depth D x-depth D y)*(17-16*(depth D x+depth D y)) = 0 from
      by unfold factor at g; unfold depth at g ⊢; linarith)).resolve_right a
  have he : factor D y = factor D x := by rw [factor,factor,de]
  rw [he] at e
  exact smul_right_injective Plane hl.ne' e

lemma segment_depth (hx : x ∈ D) {p : Plane} (hp : p ∈ segment ℝ x (destination D x)) :
    depth D x ≤ depth D p ∧ depth D p ≤ 32*depth D x := by
  have gu : 0 ≤ gauge D x := gauge_nonneg _
  have gf : gauge D x ≤ 1 := gauge_le_one_of_mem hx
  have dp := h.pos hx
  obtain ⟨a,b,ha,hb,hab,rfl⟩ := hp
  unfold destination
  split
  next he =>
    have f := h.outer_factor (show x ∈ outer D from ⟨hx,he⟩)
    rw [inward, smul_smul, ← add_smul, depth, depth,
      gauge_smul_of_nonneg (by have := f.1; nlinarith : 0 ≤ a + b * factor D x),smul_eq_mul]
    have eq : a+b*factor D x = 1-b*(16*depth D x) := by unfold factor; linarith
    rw [eq]
    have m : 0 ≤ b*gauge D x := mul_nonneg hb gu
    have n : b*gauge D x ≤ 1 := (mul_le_of_le_one_left gu (by linarith)).trans gf
    change _ ∧ _ ≤ 32 * (1 - gauge D x)
    unfold depth at *
    constructor <;> linarith [mul_le_mul_of_nonneg_right n dp.le,mul_nonneg m dp.le]
  next he =>
    rw [smul_zero, add_zero, depth,depth,gauge_smul_of_nonneg ha,smul_eq_mul]
    unfold depth at he
    constructor <;> nlinarith

lemma constants : ∃ a R : ℝ, 0 < a ∧ a ≤ 1 ∧ 1 ≤ R ∧
    (∀ x ∈ D, dist x (destination D x) ≤ R * depth D x) ∧
    ∀ p y : Plane, dist y p ≤ 6*(a * depth D p) →
      |depth D y - depth D p| ≤ depth D p / 2 := by
  obtain ⟨K,hK⟩ := h.lip
  obtain ⟨R,hR,hb⟩ := h.bdd.subset_closedBall_lt 1 0
  let a : ℝ := (12*(K+1:ℝ))⁻¹
  have ka : 12*((K:ℝ)+1)*a = 1 := mul_inv_cancel₀ (by positivity)
  have ha : 0 < a := by unfold a; positivity
  refine ⟨a,32*R,ha,by nlinarith [K.coe_nonneg],by linarith,?_,?_⟩
  · intro x hx
    have hx' := mem_closedBall_zero_iff.mp (hb hx)
    have dx := h.pos hx
    unfold destination
    split
    · rw [inward,dist_eq_norm]
      rw [show x - factor D x • x = (16*depth D x) • x by
        rw [factor,sub_smul,one_smul]; abel,norm_smul,Real.norm_of_nonneg (by positivity)]
      linarith [mul_le_mul_of_nonneg_left hx' dx.le,mul_pos (by linarith : 0 < R) dx]
    · rw [dist_zero_right]; nlinarith
  · intro p y d
    have dm : 0 ≤ depth D p := nonneg_of_mul_nonneg_right
      (nonneg_of_mul_nonneg_right (dist_nonneg.trans d) (by norm_num : (0:ℝ)<6)) ha
    rw [← Real.dist_eq]
    refine (hK.dist_le_mul _ _).trans ?_
    linarith [mul_le_mul_of_nonneg_left d K.coe_nonneg,congrArg (· * depth D p) ka,
      mul_nonneg ha.le dm]

end Body
end Orient.Rigid
