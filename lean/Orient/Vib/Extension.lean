import Orient.Vib.Shield
import Orient.Vib.Confinement

/-! (A.2)–(A.6). Global regularity of the extended smooth energy as
a function of the field at every fixed finite period and spacing. -/
noncomputable section
open LJ hiding phi
open LJ.Low Filter Topology Orient.Concrete
namespace Orient.Vib

variable {a : Params} {l L : ℝ} {U : Correction} {M : ℕ}

private lemma linear_term {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → ℝ} (h : DifferentiableAt ℝ f 0) (u : E) :
    deriv (fun t : ℝ => f (t • u)) 0 = fderiv ℝ f 0 u := by
  have d : HasDerivAt (fun t : ℝ => t • u) u 0 := by
    simpa using (hasDerivAt_id' (0:ℝ)).smul_const u
  have p : HasFDerivAt f (fderiv ℝ f 0) ((0:ℝ) • u) := by rw [zero_smul]; exact h.hasFDerivAt
  exact (p.comp_hasDerivAt 0 d).deriv

private lemma potential (m n : ℝ) (z : Plane) {w : Plane} (hw : z+w ≠ 0) :
    ContDiffAt ℝ 6 (fun q => Gen.V m n ‖z+q‖) w := by
  have a : ContDiffAt ℝ 6 (fun q => ‖z+q‖) w :=
    (contDiffAt_const.add contDiffAt_id).norm ℝ hw
  have b := (norm_pos_iff.mpr hw).ne'
  unfold Gen.V
  exact ((contDiffAt_const.mul (a.rpow_const_of_ne b)).sub
    (contDiffAt_const.mul (a.rpow_const_of_ne b))).div_const _

lemma pair_smooth (m : Margin a l) {z : Plane} (hz : l ≤ ‖z‖) :
    ContDiff ℝ 6 (pair a z) := by
  have z0 : 0 < ‖z‖ := by linarith [m.eta,m.gap]
  have h := norm_pos_iff.mp z0
  let V := fun q => Gen.V a.w.m a.w.n ‖z+q‖
  let A := fun q => bf (HV a.w.m a.w.n z) q q/2
  let s := (Real.sqrt a.β)⁻¹
  let t := a.pairTol * Real.sqrt a.β * ‖z‖
  let W := fun q => a.β*(V (s • q)-V 0-s*fderiv ℝ V 0 q)-A q
  have v0 : DifferentiableAt ℝ V 0 :=
    (potential _ _ _ (by simpa using h : z+0 ≠ 0)).differentiableAt (by norm_num)
  have e : pair a z = fun q => A q + cap t ‖q‖ * W q := by
    funext q
    simp only [pair,pair_second _ _ h,zero_smul,add_zero,A,W,t,s]
    rw [← linear_term v0]
    simp only [V,add_zero]
  rw [e,contDiff_iff_contDiffAt]
  intro q
  have d : ContDiffAt ℝ 6 A q := by unfold A bf; fun_prop
  have ht : 0 < t := mul_pos (mul_pos m.tol (Real.sqrt_pos.mpr m.beta)) z0
  apply d.add
  by_cases near : z+s • q = 0
  · have u : 2*t < ‖q‖ := m.outside hz (by rw [show z+_ = 0 from near,norm_zero]; exact m.eta.le)
    apply (contDiffAt_const (c := (0:ℝ))).congr_of_eventuallyEq
    filter_upwards [continuous_norm.continuousAt.eventually (lt_mem_nhds u)] with w hw
    rw [cap,fall_zero (by linarith) hw.le,zero_mul]
  have w : ContDiffAt ℝ 6 (fun y => V (s • y)) q :=
    (potential _ _ z near).comp q (f := fun y => s • y) (by fun_prop)
  have b : ContDiffAt ℝ 6 W q :=
    (contDiffAt_const.mul ((w.sub contDiffAt_const).sub
      (contDiffAt_const.mul (fderiv ℝ V 0).contDiff.contDiffAt))).sub d
  exact (cap_smooth ht contDiffAt_id).mul b

def relative (i : Sites M) (u : Field M) : Patch := fun v => periodic u i v-u i

lemma relative_smul (i : Sites M) (u : Field M) (t : ℝ) :
    relative i (t • u) = t • relative i u := by
  funext v
  have h := (Nat.zero_le _).trans_lt i.1.isLt
  simp only [relative,periodic,h,↓reduceDIte,Pi.smul_apply,smul_sub]

lemma relative_smooth (i : Sites M) (v : Lattice) :
    ContDiff ℝ 6 (fun u => relative i u v) := by
  have h := (Nat.zero_le _).trans_lt i.1.isLt
  simp only [relative,periodic,h,↓reduceDIte]
  fun_prop

lemma correction_smooth (m : Margin a l) (h : Regular a.η L U)
    (k : ℕ) (i : Sites M) :
    ContDiff ℝ 6 (fun u => remainder a U l k (relative i u)) := by
  let V := offsets (listRadius a * 2^k)
  let z := triPoint l
  let s := (Real.sqrt a.β)⁻¹
  let F := fun u => phi U V k (z+relative i u)
  have hv : 0 ∉ V := by simp [V,offsets_iff]
  have r (u : Field M) (g : Apart a.η (z+relative i u) (insert 0 V)) :
      ContDiffAt ℝ 6 F u := by
    have q (w) : (z+relative i w) 0 = 0 := by
      have : z 0 = 0 := by ext d; fin_cases d <;> simp [z,triPoint]
      simp [this,relative,at_zero]
    exact phi_smooth h m.eta.le q hv g
      (fun j => contDiffAt_const.add (relative_smooth i j).contDiffAt) k
  have e0 : relative i 0 = 0 := by
    simpa using relative_smul i 0 0
  have d := (r 0 (by rw [e0,add_zero]; exact m.apart _)).differentiableAt (by norm_num)
  have eq (u : Field M) : remainder a U l k (relative i u) =
      F 0 + s*fderiv ℝ F 0 u - shield a V z (relative i u) * F (s • u) := by
    rw [← linear_term d u]
    simp only [F,relative_smul,e0,zero_smul,remainder,V,s,z]
  simp_rw [eq]
  rw [contDiff_iff_contDiffAt]
  intro u
  apply (contDiffAt_const.add (contDiffAt_const.mul (fderiv ℝ F 0).contDiff.contDiffAt)).sub
  by_cases g : Apart a.η (z+s • relative i u) (insert 0 V)
  · rw [← relative_smul] at g
    exact (shield_smooth m V (q := relative i)
      (fun j => (relative_smooth i j).contDiffAt)).mul
        ((r _ g).comp u (f := fun v => s • v) (by fun_prop))
  have w := shield_off m V (x := u) (q := relative i)
    (fun j => (relative_smooth i j).continuous.continuousAt) g
  apply (contDiffAt_const (c := (0:ℝ))).congr_of_eventuallyEq
  filter_upwards [w] with y hy
  exact mul_eq_zero_of_left hy _

theorem smooth_energy (m : Margin a l) (h : Regular a.η L U) (M : ℕ) :
    ContDiff ℝ 6 (fun u : Field M => smoothEnergy a U l u) := by
  rw [contDiff_iff_contDiffAt]
  intro u
  unfold smoothEnergy
  refine ContDiffAt.sum fun i _ => ContDiffAt.add (ContDiffAt.div_const
    (ContDiffAt.sum fun v hv => ?_) _) (ContDiffAt.sum fun k _ =>
      (correction_smooth m h k i).contDiffAt)
  have ne := ((offsets_iff _ _).mp hv).1
  have b : l ≤ ‖triPoint l v‖ := by
    apply le_of_sq_le_sq _ (norm_nonneg _)
    rw [norm_triPoint_sq]
    exact le_mul_of_one_le_right (sq_nonneg _) (one_le_hexNat ⟨_,ne⟩)
  exact ((pair_smooth m b).comp (relative_smooth i v)).contDiffAt

end Orient.Vib
