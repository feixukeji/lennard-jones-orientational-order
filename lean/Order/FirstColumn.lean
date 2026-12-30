import Order.FrameTransport
import Order.OptimalStars

noncomputable section
open LJ LJ.Local Real Finset
namespace Orient.Vib.Pinned
open Concrete Rec.Fibre Mesh

lemma centres (n : ℕ) (P : Patch) (B : Rigid.Op) :
    (∑ v ∈ ball n, ‖Mesh.face P v - B‖^2) ≤ faceSum n P (Mesh.loss B) := by
  let r := fun v : Lattice => ((v.1+n).toNat,(v.2+n).toNat)
  have loc (v) (hv : v ∈ ball n) :
      r v ∈ Mesh.square (2*n+1) ∧ Mesh.origin n + lo (r v).1 (r v).2 = v := by
    have e := in_ball.mp hv
    unfold hex rad at e
    constructor
    · simp only [r,Mesh.index]; omega
    exact Prod.ext (by simp only [Mesh.origin,lo,r,Prod.fst_add]; omega)
      (by simp only [Mesh.origin,lo,r,Prod.snd_add]; omega)
  have inj : Set.InjOn r ↑(ball n) := by
    intro u hu v hv h
    exact (loc u hu).2.symm.trans (by rw [h,(loc v hv).2])
  unfold faceSum sumFaces
  refine sum_le_sum_of_injOn r inj (image_subset_iff.mpr fun i hi => (loc i hi).1)
    (fun i hi => ?_) (fun _ _ _ => add_nonneg (sq_nonneg _) (sq_nonneg _))
  rw [face_window,(loc i hi).2]
  exact le_add_of_nonneg_right (sq_nonneg _)

namespace Net
variable {b : Record} {p : Period} {y : b.Space} {l q : ℝ} (G : Net b p y l q)

def Close (a : Fin G.ext.layout.free → ℝ) :=
  ∀ s, G.fans.mismatch a s ^ 2 ≤ 49*G.costAt s

lemma rough (hl : 0 < l) (hq : q ≤ 1/100) :
    ∃ a, G.Close a := by
  choose a fit using fun i => (G.fans i).fit hl ((G.tol i).trans (hq.trans (by norm_num)))
  refine ⟨a,fun s => ?_⟩
  have h := pow_le_pow_left₀ dist_nonneg (fit s.1 s.2) 2
  rw [dist_eq_norm,mul_pow] at h
  rw [Fans.mismatch,← (rotP (a s.1)).norm_map,map_sub,Fans.direction,
    LinearIsometryEquiv.apply_symm_apply]
  exact h.trans_eq (by unfold costAt; ring)

def scatter (s : G.Sites) (a : Fin G.ext.layout.free → ℝ) (z : Plane) :=
  ∑ v ∈ ball (5*G.width s), ‖Fans.direction a (move G.frame v s)-z‖^2

lemma column_fit (hl : 0 < l) (hq : q ≤ 1/100) (tc : DiscCoverage q)
    (fixed : b.K = univ.image (fun i => p.wrap (b.pin i))) (s : G.Sites)
    (h : 2 ≤ G.width s) {a} (ha : G.Close a) (P : Patch)
    (eq : ∀ v, P v = l⁻¹ • offset G.frame s v) (θ : ℝ) :
    G.scatter s a (rotP θ Rigid.E) ≤
      98*G.nearby s + 2*faceSum (5*G.width s) P (Mesh.loss (Rigid.Q θ)) := by
  let n := 5*G.width s
  let D := fun v => ‖Mesh.face P v - Rigid.Q θ‖^2
  have bound (v) (hv : v ∈ ball n) :
      ‖Fans.direction a (move G.frame v s)-rotP θ Rigid.E‖^2 ≤
        98*G.costAt (move G.frame v s)+2*D v := by
    let j := move G.frame v s
    have e : Mesh.face P v Rigid.E = l⁻¹ • G.fans.step j := by
      unfold j
      rw [Mesh.face,op_E,eq,eq,← smul_sub,← G.step_column hl hq tc fixed s h v (in_ball.mp hv)]
      rfl
    have t := (Mesh.face P v - Rigid.Q θ).le_opNorm Rigid.E
    rw [sub_apply,e,Rigid.norm_E,mul_one] at t
    have f := norm_sub_le_norm_sub_add_norm_sub (Fans.direction a j) (l⁻¹ • G.fans.step j)
      (rotP θ Rigid.E)
    rw [norm_sub_rev (Fans.direction a j) (l⁻¹ • G.fans.step j)] at f
    have g : ‖Fans.direction a j - rotP θ Rigid.E‖ ≤
        G.fans.mismatch a j + ‖Mesh.face P v - Rigid.Q θ‖ := f.trans (add_le_add le_rfl t)
    unfold D
    change ‖Fans.direction a j - _‖^2 ≤ 98*G.costAt j + _
    linarith only [ha j,pow_le_pow_left₀ (norm_nonneg _) g 2,
      sq_nonneg (G.fans.mismatch a j - ‖Mesh.face P v - Rigid.Q θ‖)]
  have incl : ball n ⊆ ball (12*G.width s) :=
    fun _ hv => in_ball.mpr ((in_ball.mp hv).trans (by unfold n; omega))
  refine (sum_le_sum bound).trans ?_
  rw [sum_add_distrib,← mul_sum,← mul_sum]
  exact add_le_add (mul_le_mul_of_nonneg_left
    (sum_le_sum_of_subset_of_nonneg incl fun _ _ _ => G.cost_nn _) (by norm_num))
    (mul_le_mul_of_nonneg_left (centres ..) (by norm_num))

end Net
end Orient.Vib.Pinned
