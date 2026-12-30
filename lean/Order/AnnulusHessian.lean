import Order.RingCorrection
import Order.DecayRow
import Order.AnnulusPairs

/-! Comparison with the zero extension on the ambient torus. Only the
second moment of the lattice kernel is needed for the form estimate. -/
noncomputable section
open LJ Finset
open scoped Classical
namespace Orient.Swap.Str
open Concrete

lemma latticeMoment_nn : 0 ≤ latticeMoment :=
  tsum_nonneg fun v => by unfold decayKernel; positivity

lemma decay_nn (v : Lattice) : 0 ≤ decayKernel v := by unfold decayKernel; positivity

lemma decay_row (S : Finset Lattice) (i : Lattice) :
    ∑ j ∈ S, decayKernel (j-i) ≤ latticeMoment := by
  refine le_trans (sum_le_sum fun j _ => ?_) (moment_row S i)
  exact le_mul_of_one_le_left (decay_nn _) (one_le_pow₀ (le_add_of_nonneg_right (norm_nonneg _)))

def formLoss (D : ℝ) := 16000*(D*latticeMoment)*(D*(4*latticeMoment))

lemma formLoss_nn {D : ℝ} (hd : 0 ≤ D) : 0 ≤ formLoss D := by
  have := latticeMoment_nn
  unfold formLoss
  positivity

variable {η L δ l h D : ℝ} {U : Correction} {S : Finset Lattice} {X : S → Plane}

def Spatial (D : ℝ) (z : Patch) (S : Finset Lattice) :=
  ∀ i ∈ S, ∀ j ∈ S, sixth (z i) (z j) ≤ D*decayKernel (j-i)

lemma spatial_form {M : ℕ} (hm : 0 < M) (sub : S ⊆ Concrete.square M)
    (reg : Regular η L U) (norm : PlaneNorm η U δ) (hd : 0 ≤ δ) (hD : 0 ≤ D)
    (sep : Vib.Apart η (ringPosition l h S X) S)
    (loc : Spatial D (ringPosition l h S X) S) (V : S → Plane) :
    |Hess (ringCorrection U l h S) X V V| ≤
      h^2*δ*formLoss D*Vib.Mod.edges (Run.periodField M (extendByZero S V)) := by
  let z := ringPosition l h S X
  let v := extendByZero S V
  have row (i) (mi : i ∈ S) : ∑ j ∈ S, sixth (z i) (z j) ≤ D*latticeMoment := by
    refine (sum_le_sum fun j mj => loc i mi j mj).trans ?_
    rw [← mul_sum]
    exact mul_le_mul_of_nonneg_left (decay_row S i) hD
  have dirs : (∑ i ∈ S, directCost z v i S) ≤
      D*(4*latticeMoment*Vib.Mod.edges (Run.periodField M v)) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (edge_row hm sub v) hD)
    rw [mul_sum]
    refine sum_le_sum fun i mi => ?_
    rw [directCost,mul_sum]
    exact sum_le_sum fun j mj => by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (loc i mi j mj) (sq_nonneg _)
  have nn := latticeMoment_nn
  have q := plane_quadratic reg norm hd sep (mul_nonneg hD nn) row v
  rw [ring_correction_hessian reg sep,abs_mul,abs_of_nonneg (sq_nonneg h)]
  exact (mul_le_mul_of_nonneg_left (q.trans (mul_le_mul_of_nonneg_left dirs (by positivity)))
    (sq_nonneg h)).trans_eq (by unfold formLoss v; ring)

def ringEnergy (a : Params) (U : Correction) (l : ℝ) (S : Finset Lattice) (X : S → Plane) :=
  ringPairs a l S X - ringCorrection U l (Real.sqrt a.β)⁻¹ S X

private lemma difference_hess {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f g : E → ℝ} {x : E} (hf : ContDiffAt ℝ 2 f x) (hg : ContDiffAt ℝ 2 g x)
    (u v : E) :
    Hess (fun z => f z - g z) x u v = Hess f x u v - Hess g x u v := by
  have near : (fderiv ℝ fun z => f z - g z) =ᶠ[nhds x] fun z => fderiv ℝ f z - fderiv ℝ g z := by
    filter_upwards [hf.eventually (by simp),hg.eventually (by simp)] with z a b
    exact (a.differentiableAt (by norm_num)).hasFDerivAt.sub
      (b.differentiableAt (by norm_num)).hasFDerivAt |>.fderiv
  have a := (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have b := (hg.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  rw [Hess,near.fderiv_eq]
  erw [(a.hasFDerivAt.sub b.hasFDerivAt).fderiv]
  rfl

variable {a : Params} {B : ℝ}

lemma ring_energy_hessian (m : Vib.Margin a l) (reg : Regular a.η L U)
    (sep : Vib.Apart a.η (ringPosition l (Real.sqrt a.β)⁻¹ S X) S) (V W : S → Plane) :
    Hess (ringEnergy a U l S) X V W = Hess (ringPairs a l S) X V W -
      Hess (ringCorrection U l (Real.sqrt a.β)⁻¹ S) X V W :=
  difference_hess (ring_smooth m S).contDiffAt (ring_correction_smooth reg sep) V W

lemma pair_eighth {v : Lattice} (ne : v ≠ 0) (hb : 0 < B) :
    2*B/‖Vib.pt v‖^8 ≤ 128*B*decayKernel v := by
  have low : 1 ≤ ‖Vib.pt v‖ := Vib.Mod.tri_le ne 1
  have pos := zero_lt_one.trans_le low
  have e := pow_le_pow_left₀ (by positivity : 0 ≤ 1+‖Vib.pt v‖)
    (by linarith : 1+‖Vib.pt v‖ ≤ 2*‖Vib.pt v‖) 6
  rw [mul_pow] at e
  rw [decayKernel,← div_eq_mul_inv,div_le_div_iff₀ (by positivity) (by positivity)]
  have t := pow_le_pow_right₀ low (by decide : 6 ≤ 8)
  linarith only [mul_le_mul_of_nonneg_left e hb.le,mul_le_mul_of_nonneg_left t hb.le]

theorem ring_energy_block (m : Vib.Margin a l) (reg : Regular a.η L U)
    (norm : PlaneNorm a.η U δ) (small : (Real.sqrt a.β)⁻¹^2*δ ≤ 1)
    (hb : 0 < B)
    (decay : ∀ v : Lattice, v ≠ 0 → ∀ q b : Plane,
      |Vib.Mod.D₂ (pair a (triPoint l v)) q b b| ≤ B/‖Vib.pt v‖^8*‖b‖^2)
    (sep : Vib.Apart a.η (ringPosition l (Real.sqrt a.β)⁻¹ S X) S)
    (loc : Spatial D (ringPosition l (Real.sqrt a.β)⁻¹ S X) S)
    (V : S → Plane) (i j : S) (ne : i ≠ j) :
    |block (ringEnergy a U l S) X V i j| ≤
      (128*B+4*D)*decayKernel (j.val-i.val)*‖V i‖*‖V j‖ := by
  have lo := pair_eighth (sub_ne_zero.mpr (show j.val ≠ i.val from
    fun e => ne (Subtype.ext e.symm))) hb
  have u := ring_block m hb decay X V i j ne
  have t := ring_correction_block reg norm sep V i j
  have p := loc _ i.property _ j.property
  have nn := sixth_nn (ringPosition l (Real.sqrt a.β)⁻¹ S X i)
    (ringPosition l (Real.sqrt a.β)⁻¹ S X j)
  have s := mul_le_mul_of_nonneg_right small nn
  rw [block,ring_energy_hessian m reg sep]
  refine (abs_sub _ _).trans ((add_le_add u t).trans ?_)
  rw [← add_mul,← add_mul]
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  linarith only [lo,p,s]

end Orient.Swap.Str
