import Order.JointPairJet

noncomputable section
open LJ Real Filter Topology
namespace Orient.Vib.Mod
open Concrete

lemma joint_cross {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : E → ℝ} {x : E} (sm : ContDiffAt ℝ 2 F x)
    {B D H : ℝ} (hb : 0 ≤ B) (hd : 0 ≤ D) (hh : 0 ≤ H)
    (u v : E)
    (diag : ∀ a b : ℝ, |D₂ F x (a • u+b • v) (a • u+b • v)| ≤
      B*(|a| * D+|b| * H)^2) :
    |D₂ F x u v| ≤ 2*B*D*H := by
  have sym : D₂ F x v u = D₂ F x u v := sm.isSymmSndFDerivAt (by simp) v u
  let f (ε : ℝ) := 2*B*(D+ε)*(H+ε)
  have cont : Continuous f := by unfold f; fun_prop
  rw [show 2*B*D*H = f 0 by simp [f]]
  apply ge_of_tendsto (cont.continuousWithinAt (x := 0) (s := Set.Ioi 0))
  filter_upwards [self_mem_nhdsWithin] with ε hε
  have ep : 0 < ε := hε
  let S := H+ε
  let T := D+ε
  have sp : 0 < S := add_pos_of_nonneg_of_pos hh ep
  have tp : 0 < T := add_pos_of_nonneg_of_pos hd ep
  have pol : D₂ F x (S • u+T • v) (S • u+T • v) -
      D₂ F x (S • u+(-T) • v) (S • u+(-T) • v) = 4*S*T * D₂ F x u v := by
    simp only [map_add,map_smul,add_apply,smul_apply,smul_eq_mul,sym]
    ring
  have bound (b : ℝ) (eq : |b| = T) :
      |D₂ F x (S • u+b • v) (S • u+b • v)| ≤ B*(S*T+T*S)^2 := by
    refine (diag S b).trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) ?_ 2) hb)
    rw [abs_of_pos sp,eq]
    exact add_le_add (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right ep.le) sp.le)
      (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right ep.le) tp.le)
  have est := (abs_sub _ _).trans (add_le_add (bound T (abs_of_pos tp))
    (bound (-T) (by rw [abs_neg,abs_of_pos tp])))
  have pos : 0 < 4*S*T := by positivity
  rw [pol,abs_mul,abs_of_pos pos] at est
  change |D₂ F x u v| ≤ 2*B*T*S
  exact le_of_mul_le_mul_left (est.trans_eq (by ring)) pos

theorem pair_bilinear (w : Window) {r : ℝ} (hr : 0 < r) :
    ∃ A > 0, ∀ᶠ a in table w, ∀ z : Plane, r ≤ ‖z‖ → ∀ q u v : Plane,
      |D₂ (pairJoint a) (z,q) (u,0) (0,v)| ≤ A/‖z‖^8 * (‖u‖/‖z‖*‖q‖) * ‖v‖ := by
  obtain ⟨A,ha,jet⟩ := pair_jet w hr
  refine ⟨2*A,by positivity,?_⟩
  filter_upwards [jet] with a step
  intro z hz q u v
  obtain ⟨sm,_,bound⟩ := step z hz q
  rw [mul_div_assoc]
  refine joint_cross sm (by positivity) (by positivity) (norm_nonneg v) (u,0) (0,v) ?_
  intro b c
  have eq : b • (u,(0:Plane))+c • ((0:Plane),v) = (b • u,c • v) := by
    ext1 <;> simp
  rw [eq]
  refine (bound (b • u) (c • v)).2.trans_eq ?_
  simp only [norm_smul,Real.norm_eq_abs]
  ring

end Orient.Vib.Mod
