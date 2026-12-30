import Order.MeanGap
import Order.TrialAngle

/-! Discrete rigidity for the two families of triangles touching a
translated lattice square. The displacement remains in physical units. -/
noncomputable section
open LJ LJ.Local Finset Real
open scoped Classical
namespace Orient.Rec
open Concrete Fibre Fibre.Mesh

def gridMeasured (P : Patch) (l : ℝ) (v : Lattice) (n : ℕ) (E : ℝ) :=
  ∃ e : Lattice → ℝ, (∀ x ∈ gridBox v (n+1), Defect P l x (e x)) ∧
    (∑ x ∈ gridBox v (n+1), e x ^ 2) ≤ E

def unitPatch (P : Patch) (l : ℝ) := Mesh.sample P l 0 false

lemma unit_patch (P : Patch) (l : ℝ) (x : Lattice) :
    unitPatch P l x = l⁻¹ • P x := by
  simp [unitPatch,Mesh.sample,turn_id,Mesh.scaled,mirror]

def gridFaces (P : Patch) (v : Lattice) (n : ℕ) (f : Rigid.Op → ℝ) :=
  sumFaces (2*n+1) (window P (v + Mesh.origin n)) f

lemma grid_faces (P : Patch) (v : Lattice) (n : ℕ) (f : Rigid.Op → ℝ) :
    gridFaces P v n f = faceSum n (window P v) f := by
  have h : window P (v + Mesh.origin n) = window (window P v) (Mesh.origin n) := by
    funext x; simp only [window,add_assoc]
  rw [gridFaces,faceSum,h]

variable {v : Lattice} {n : ℕ} {P : Patch} {l C E : ℝ}

theorem grid_strain (hl : 0 < l) (meas : gridMeasured P l v n E) :
    gridFaces (unitPatch P l) v n strain ≤ 288*E := by
  obtain ⟨e,m,cost⟩ := meas
  let a := v + Mesh.origin n
  let A := fun i : ℕ × ℕ => a+lo i.1 i.2
  let D := fun i : ℕ × ℕ => a+hi i.1 i.2
  let I := Mesh.square (2*n+1)
  have lower (i) (h : i ∈ I) : A i ∈ gridBox v (n+1) := by
    obtain ⟨_,_⟩ := index.mp h
    simp only [A,a,Mesh.origin,lo,gridBox,mem_product,mem_Icc,Prod.fst_add,Prod.snd_add]
    omega
  have upper (i) (h : i ∈ I) : D i ∈ gridBox v (n+1) := by
    obtain ⟨_,_⟩ := index.mp h
    simp only [D,a,Mesh.origin,hi,gridBox,mem_product,mem_Icc,Prod.fst_add,Prod.snd_add]
    omega
  have total (f : ℕ × ℕ → Lattice) (inj : Function.Injective f)
      (sub : ∀ i ∈ I, f i ∈ gridBox v (n+1)) :
      ∑ i ∈ I, e (f i)^2 ≤ E := by
    refine le_trans (b := ∑ x ∈ I.image f, e x ^ 2) ?_ (le_trans ?_ cost)
    · rw [sum_image inj.injOn]
    exact sum_le_sum_of_subset_of_nonneg (image_subset_iff.mpr sub) fun _ _ _ => sq_nonneg _
  have ai : Function.Injective A := by
    intro i k h; simpa [A,lo,Prod.ext_iff] using h
  have di : Function.Injective D := by
    intro i k h; simpa [D,hi,Prod.ext_iff] using h
  refine le_trans (b := ∑ i ∈ I, (144*e (A i)^2+144*e (D i)^2)) ?_ ?_
  · refine sum_le_sum fun i h => ?_
    rw [face_window,reverse_window]
    exact add_le_add (strain_low hl (by rw [turn_id]; exact m _ (lower i h)))
      (strain_high hl (by rw [turn_id]; exact m _ (upper i h)))
  rw [sum_add_distrib,← mul_sum,← mul_sum]
  linarith only [total A ai lower,total D di upper]

lemma grid_axis (hl : 0 < l) (θ : ℝ) :
    gridEnergy (P-idealMotion 0 θ l) v n ≤
      l^2*(2*gridFaces (unitPatch P l) v n (Mesh.loss (Rigid.Q θ))) := by
  rw [grid_faces]
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left
    (fit_edges (window (unitPatch P l) v) n (Rigid.Q θ)) (sq_nonneg _))
  let W : Patch := fun x => unitPatch P l (v+x) - rotP θ (triPoint 1 x)
  let Y : Patch := fun x => (P-idealMotion 0 θ l) (v+x)
  have eq (x) : Y x = l • W x - rotP θ (triPoint l v) := by
    simp only [Y,W,Pi.sub_apply,idealMotion,zero_add,triPoint_add,map_add,unit_patch,
      smul_sub,smul_inv_smul₀ hl.ne']
    rw [triPoint_smul l x,map_smul]
    abel
  have scale (x d : Lattice) : ‖Vib.edge Y d x‖^2 = l^2*‖Vib.edge W d x‖^2 := by
    rw [Vib.edge,eq,eq,sub_sub_sub_cancel_right,← smul_sub,norm_smul,
      Real.norm_of_nonneg hl.le,mul_pow]
    rfl
  change Vib.Mod.localEdges n Y = l^2 * Vib.Mod.localEdges n W
  simp only [Vib.Mod.localEdges,scale,mul_sum,mul_add]

theorem grid_fit (hc : 0 < C) (rig : DiscreteRigidity C)
    (hl : 0 < l) (le : l ≤ 1) (he : 0 ≤ E) (meas : gridMeasured P l v n E) :
    ∃ θ, gridFaces (unitPatch P l) v n (Mesh.loss (Rigid.Q θ)) ≤ 288*C*E ∧
      gridEnergy (P-idealMotion 0 θ l) v n ≤ (√(576*C)*√E)^2 := by
  obtain ⟨θ,fit⟩ := rig (2*n+1) (by omega) (window (unitPatch P l) (v+Mesh.origin n))
  have cap : gridFaces (unitPatch P l) v n (Mesh.loss (Rigid.Q θ)) ≤ 288*C*E :=
    fit.trans ((mul_le_mul_of_nonneg_left (grid_strain hl meas) hc.le).trans_eq (by ring))
  refine ⟨θ,cap,(grid_axis hl θ).trans ?_⟩
  rw [mul_pow,Real.sq_sqrt (by positivity),Real.sq_sqrt he]
  have nn : 0 ≤ gridFaces (unitPatch P l) v n (Mesh.loss (Rigid.Q θ)) := by
    rw [grid_faces]; exact face_nn _ _ _
  have h := mul_le_of_le_one_left (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) nn)
    (pow_le_one₀ hl.le le (n := 2))
  linarith only [h,cap]

end Orient.Rec
