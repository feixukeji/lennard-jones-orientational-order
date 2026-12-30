import Order.InsertionHessian
import Orient.Swap.Str.Smooth

/-! The plane correction on a finite set of labelled sites. The two
velocity factors carry the same physical scale. -/
noncomputable section
open LJ Finset
open scoped Classical
namespace Orient.Swap.Str
open Concrete

variable {η L δ l h : ℝ} {U : Correction} {S : Finset Lattice} {X : S → Plane}

def ringPosition (l h : ℝ) (S : Finset Lattice) (X : S → Plane) : Patch :=
  triPoint l + h • extendByZero S X

def ringCorrection (U : Correction) (l h : ℝ) (S : Finset Lattice) (X : S → Plane) :=
  Vib.listed U (ringPosition l h S X) S

lemma ring_correction_smooth (reg : Regular η L U)
    (sep : Vib.Apart η (ringPosition l h S X) S) :
    ContDiffAt ℝ 2 (ringCorrection U l h S) X := by
  refine (Vib.listed_smooth (z := ringPosition l h S) reg sep ?_).of_le (by norm_num)
  intro i hi
  simp only [ringPosition,Pi.add_apply,Pi.smul_apply,extendByZero,LinearMap.coe_mk,
    AddHom.coe_mk,dite_eq_left hi]
  exact contDiffAt_const.add ((contDiff_apply ℝ Plane (⟨i,hi⟩ : S)).contDiffAt.const_smul _)

def patchForm (U : Correction) (z : Patch) (S : Finset Lattice) (v w : Patch) :=
  ∑ i ∈ S, ∑ d, ∑ j ∈ S, ∑ b, v i d * w j b * Vib.secondAt U z S i d j b

lemma ring_correction_hessian (reg : Regular η L U)
    (sep : Vib.Apart η (ringPosition l h S X) S) (v : S → Plane) :
    Hess (ringCorrection U l h S) X v v =
      h^2*patchQuadratic U (ringPosition l h S X) (extendByZero S v) S := by
  have p := Vib.listed_line reg sep (h • extendByZero S v)
  have e : (fun t : ℝ => ringPosition l h S X + t • (h • extendByZero S v)) =
      fun t => ringPosition l h S (X+t • v) := by
    funext t
    simp only [ringPosition,map_add,map_smul]
    module
  simp_rw [congrFun e] at p
  have q := Vib.Mod.Line.along (ring_correction_smooth reg sep) v
  refine (q.second.unique p.second).trans ?_
  simp only [patchQuadratic,Pi.smul_apply,PiLp.smul_apply,smul_eq_mul,mul_sum]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_congr rfl fun _ _ =>
    sum_congr rfl fun _ _ => by ring

private lemma patch_add (U : Correction) (z : Patch) (S : Finset Lattice) (v w : Patch) :
    patchQuadratic U z (v+w) S =
      patchQuadratic U z v S + patchQuadratic U z w S +
        (patchForm U z S v w + patchForm U z S w v) := by
  simp only [patchQuadratic,patchForm,Pi.add_apply,PiLp.add_apply,← sum_add_distrib]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_congr rfl fun _ _ =>
    sum_congr rfl fun _ _ => by ring

private lemma patch_atom {z : Patch} (norm : PlaneNorm η U δ) (sep : Vib.Apart η z S)
    (v : S → Plane) (i j : S) :
    |patchForm U z S (extendByZero S (atom v i)) (extendByZero S (atom v j))| ≤
    4*δ*sixth (z i) (z j)*‖v i‖*‖v j‖ := by
  have eq (k : S) (a : Lattice) (ma : a ∈ S) :
      extendByZero S (atom v k) a = if a = k.val then v k else 0 := by
    simp [extendByZero,atom,ma,Subtype.ext_iff]
  have sum : patchForm U z S (extendByZero S (atom v i)) (extendByZero S (atom v j)) =
      ∑ d, ∑ b, v i d * v j b * Vib.secondAt U z S i d j b := by
    rw [patchForm,sum_eq_single_of_mem i.val i.property,eq i _ i.property,ite_eq_left rfl]
    · refine sum_congr rfl fun d _ => ?_
      rw [sum_eq_single_of_mem j.val j.property,eq j _ j.property,ite_eq_left rfl]
      intro a ma ne
      simp [eq j a ma,ne]
    intro a ma ne
    simp [eq i a ma,ne]
  have b (d e : Fin 2) :
      |v i d*v j e*Vib.secondAt U z S i d j e| ≤
      ‖v i‖*‖v j‖*(δ*sixth (z i) (z j)) := by
    have q := plane_entry norm sep i.property j.property d e
    rw [mark_pair] at q
    rw [abs_mul,abs_mul]
    exact mul_le_mul (mul_le_mul (by rw [← Real.norm_eq_abs]; exact PiLp.norm_apply_le _ _)
      (by rw [← Real.norm_eq_abs]; exact PiLp.norm_apply_le _ _) (abs_nonneg _) (norm_nonneg _))
      q (abs_nonneg _) (by positivity)
  rw [sum,Fin.sum_univ_two,Fin.sum_univ_two,Fin.sum_univ_two]
  refine (abs_add_le _ _).trans ((add_le_add (abs_add_le _ _) (abs_add_le _ _)).trans ?_)
  linarith only [b 0 0,b 0 1,b 1 0,b 1 1]

theorem ring_correction_block (reg : Regular η L U) (norm : PlaneNorm η U δ)
    (sep : Vib.Apart η (ringPosition l h S X) S) (v : S → Plane) (i j : S) :
    let z := ringPosition l h S X
    |block (ringCorrection U l h S) X v i j| ≤
      4*h^2*δ*sixth (z i) (z j)*‖v i‖*‖v j‖ := by
  intro z
  let F := ringCorrection U l h S
  let a := atom v i
  let b := atom v j
  let E := extendByZero S
  have sym : Hess F X b a = Hess F X a b :=
    (ring_correction_smooth reg sep).isSymmSndFDerivAt (by simp) b a
  have eq : 2*Hess F X a b = h^2 * (patchForm U z S (E a) (E b) +
      patchForm U z S (E b) (E a)) := by
    have pol : Hess F X (a+b) (a+b) =
        Hess F X a a + Hess F X b b + 2*Hess F X a b := by
      simp only [Hess,map_add,add_apply] at sym ⊢
      linarith only [sym]
    unfold F at pol
    rw [ring_correction_hessian reg sep,ring_correction_hessian reg sep,
      ring_correction_hessian reg sep,map_add,patch_add] at pol
    unfold z E
    linarith only [pol]
  have p := patch_atom norm sep v i j
  have q := patch_atom norm sep v j i
  rw [show sixth (z j) (z i) = sixth (z i) (z j) by unfold sixth; rw [norm_sub_rev],
    mul_right_comm _ ‖v j‖ ‖v i‖] at q
  have w := congrArg abs eq
  rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2),abs_mul (h^2),abs_of_nonneg (sq_nonneg h)] at w
  apply le_of_mul_le_mul_left _ (by norm_num : (0:ℝ) < 2)
  rw [show block F X v i j = Hess F X a b from rfl,w]
  exact (mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans (add_le_add p q))
    (sq_nonneg h)).trans_eq (by unfold z; ring)

end Orient.Swap.Str
