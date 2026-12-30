import Order.RealizeSample
import Order.SelectEnergy
import Order.ItemForce

/-! A list can be placed on a temporary torus to evaluate its first
variation. No periodic extension of the entire graph is used. -/
noncomputable section
open LJ Real Finset Filter Topology
open scoped Classical
namespace Orient.Vib.Pinned.Net
open Concrete FinVol Cpl

variable {b : Record} {p : Period} {y : b.Space} {l q H A : ℝ}
    (G : Net b p y l q) {a : Params} {U : Correction} {k : ℕ}

def itemAt (a : Params) (U : Correction) (k : ℕ) (s : G.Sites) (z : InputVec b) :=
  G.item false a U k s ((flatten b).symm z)

lemma relative_item (a : Params) (U : Correction) (k : ℕ) (s : G.Sites) :
    ∃ M : ℕ, ∃ i : Vib.Sites M, ∃ L : InputVec b →L[ℝ] Field M,
      G.itemAt a U k s = Mod.item a U l k i ∘ L ∧
      ∀ w, ∀ v ∈ Mod.listSites (listRadius a) k,
        relative i (L w) v = G.sampleMap false s v w := by
  obtain ⟨M,i,L,eq⟩ := G.realize_sample s (Mod.listSites (listRadius a) k) (mem_insert_self ..)
  refine ⟨M,i,L,?_,eq⟩
  funext z
  rw [itemAt,item,show G.reference false s = triPoint l from rfl,extended_ideal]
  exact Mod.remainder_agree _ _ _ k fun v hv => (eq z v hv).symm

lemma itemAt_smooth (mar : Margin a l) (reg : Regular a.η H U) (k : ℕ) (s : G.Sites) :
    ContDiff ℝ 2 (G.itemAt a U k s) := by
  obtain ⟨_,i,L,eq,_⟩ := G.relative_item a U k s
  rw [eq]
  exact ((correction_smooth mar reg k i).of_le (m := 2) (by norm_num)).comp L.contDiff

lemma select_force (mar : Margin a l) (reg : Regular a.η H U) (ha : 0 ≤ A)
    (hess : ∀ {M : ℕ} (i : Vib.Sites M) (u v : Field M),
      ∃ d ∈ Mod.listSites (listRadius a) k,
        |Mod.D₂ (Mod.item a U l k i) u v v| ≤ A*‖relative i v d‖^2)
    (s : G.Sites) (z w : InputVec b) {R : ℝ} (hr : 0 < R)
    (left : ∀ d ∈ Mod.listSites (listRadius a) k, ‖G.sampleMap false s d z‖^2 ≤ R) :
    ∃ d ∈ Mod.listSites (listRadius a) k,
      |fderiv ℝ (G.itemAt a U k s) z w| ≤ 2*A*√R*‖G.sampleMap false s d w‖ := by
  let V := Mod.listSites (listRadius a) k
  obtain ⟨M,i,L,eq,agree⟩ := G.relative_item a U k s
  obtain ⟨d,hd,maxi⟩ := V.exists_max_image (fun v => ‖G.sampleMap false s v w‖)
    (insert_nonempty ..)
  refine ⟨d,hd,?_⟩
  have sm : Differentiable ℝ (Mod.item a U l k i) :=
    (correction_smooth mar reg k i).differentiable (by norm_num)
  rw [eq,fderiv_comp z (sm _) L.differentiableAt,L.fderiv,ContinuousLinearMap.comp_apply]
  let T := ‖G.sampleMap false s d w‖
  have cont : Continuous (fun t => 2*A*√R*t) := by fun_prop
  apply ge_of_tendsto (cont.continuousWithinAt (x := T) (s := Set.Ioi T))
  filter_upwards [self_mem_nhdsWithin] with t ht
  have high : T < t := ht
  refine Mod.item_force mar reg ha i (hess i) _ _ _ _ (sqrt_pos.mpr hr)
    ((norm_nonneg _).trans_lt high) ?_ ?_
  · intro v hv
    rw [agree z _ hv]
    exact le_sqrt_of_sq_le (left _ hv)
  intro v hv
  rw [agree w _ hv]
  exact (maxi v hv).trans high.le

def itemDrive (a : Params) (U : Correction) (k : ℕ) (J : Finset G.Sites)
    (z : InputVec b) : InputVec b →L[ℝ] ℝ :=
  (6:ℝ)⁻¹ • ∑ s ∈ J, fderiv ℝ (G.itemAt a U k s) z

theorem drive_squared (mar : Margin a l) (reg : Regular a.η H U) (ha : 0 ≤ A)
    (hess : ∀ {M : ℕ} (i : Vib.Sites M) (u v : Field M),
      ∃ d ∈ Mod.listSites (listRadius a) k,
        |Mod.D₂ (Mod.item a U l k i) u v v| ≤ A*‖relative i v d‖^2)
    (J : Finset G.Sites) (z w : InputVec b) (R : G.Sites → ℝ)
    (hr : ∀ s ∈ J, 0 < R s ∧ ∀ d ∈ Mod.listSites (listRadius a) k,
      ‖G.sampleMap false s d z‖^2 ≤ R s) :
    (G.itemDrive a U k J z w)^2 ≤
      96*A^2 * (Mod.listSites (listRadius a) k).card * (∑ s ∈ J, R s) * ‖w‖^2 := by
  choose! v mem fee using fun s hs =>
    G.select_force mar reg ha hess s z w (hr s hs).1 (hr s hs).2
  let Y (s : G.Sites) := ‖G.sampleMap false s (v s) w‖
  have nn : 0 ≤ ∑ s ∈ J, R s := sum_nonneg fun i hi => (hr i hi).1.le
  have point : |G.itemDrive a U k J z w| ≤ 2*A*∑ s ∈ J, √(R s)*Y s := by
    rw [itemDrive,smul_apply,smul_eq_mul,_root_.sum_apply,abs_mul,abs_of_pos (by norm_num :
      (0:ℝ) < 6⁻¹)]
    refine (mul_le_of_le_one_left (abs_nonneg _) (by norm_num)).trans
      ((abs_sum_le_sum_abs _ _).trans ((sum_le_sum fee).trans_eq ?_))
    simp only [Y,mul_sum,mul_assoc]
  have cs := sum_mul_sq_le_sq_mul_sq J (fun s => √(R s)) Y
  rw [sum_congr rfl (show ∀ s ∈ J, √(R s)^2 = R s from
    fun s hs => sq_sqrt (hr s hs).1.le)] at cs
  rw [← sq_abs]
  refine (pow_le_pow_left₀ (abs_nonneg _) point 2).trans ?_
  rw [mul_pow]
  exact (mul_le_mul_of_nonneg_left (cs.trans (mul_le_mul_of_nonneg_left
    (G.select_energy w J _ v mem) nn)) (sq_nonneg _)).trans_eq (by ring)

end Orient.Vib.Pinned.Net
