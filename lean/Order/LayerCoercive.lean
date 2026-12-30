import Order.ExitSquare
import Order.CoerciveTest

/-! Coercivity on a collar with the weighted mean removed. Translating
the cutoff field out of its support pays for its absolute square. -/
noncomputable section
open LJ Real Finset
open scoped Classical
namespace Orient.Vib.Block
open Concrete FinVol Cpl

variable {M L a b N d e : ℕ} {t A c Q : ℝ} {ζ : Lattice → ℝ}

lemma layer_coercive (hm : 16 ≤ M) (le : M ≤ L) (half : 2*b ≤ patchSize M)
    (ab : a ≤ b) (p : Frame (enlarged (patchSize M) b) L)
    (one : ∀ v ∈ enlarged (patchSize M) a, ζ v = 1)
    (f : Lattice → Fin N) (U : Law d (N*2)) (V : Law e (N*2))
    (z : Sample d e) (ha : 2 ≤ A) (ac : 48 ≤ A*c) (pt : 0 < t) :
    let S := enlarged (patchSize M) a
    let D := enlarged (patchSize M) b
    let m := √(2*t)
    let P := testPatch D M m ζ (field f (gap U V z))
    let u := components D P
    let h := cutoff D ζ
    let B := Cpl.weight M m
    c*Mod.edges (p.lift ζ • p.extend P) ≤ Q →
    (region S f).total U V M m z + B * normSq (h*u) ≤ A*Q + A*m^2*normSq (h*u) := by
  intro S D m P u h B low
  have mp : 0 < M := by omega
  have inc : S ⊆ D := enlarge ab
  rcases le_or_gt 1 (m*M) with mass|mass
  · have eq : P = field f (gap U V z) := ite_eq_left mass
    rw [box_totals S f U V z mass,← eq]
    exact coercive_test p inc one P ha (by linarith only [ac] : 6 ≤ A*c)
      mp ((mass_iff mp pt).mpr mass) pt low
  let Z := p.lift ζ • p.extend P
  let X := field f (gap U V z)
  have Xn : 0 ≤ Swap.Str.gradient S X := sum_nonneg fun _ _ => sq_nonneg _
  have Zn := Mod.edges_nn Z
  have h0 := (scale_bounds hm).1
  have side : ((patchSize M:ℝ)+2*b)^2 ≤ (M:ℝ)^2 := by
    exact_mod_cast Nat.pow_le_pow_left (show patchSize M+2*b ≤ M by omega) 2
  have side' : ((patchSize M:ℝ)+2*a)^2 ≤ (M:ℝ)^2 := by
    exact_mod_cast Nat.pow_le_pow_left (show patchSize M+2*a ≤ M by omega) 2
  have grad : Swap.Str.gradient S X ≤ 6*Mod.edges Z := by
    have eq : P = relativeField D ζ X := ite_eq_right mass.not_ge
    have h' := (lifted_mass p inc one P).2.2.1
    change Swap.Str.gradient S P ≤ 6*Mod.edges Z at h'
    rwa [eq,center_gradient] at h'
  have scale : B = 1/(M:ℝ)^2 := by
    unfold B Cpl.weight
    rw [max_eq_left mass.le,one_pow]
  have size : B * normSq (h*u) ≤ 8*Mod.edges Z := by
    rw [scale,one_div,inv_mul_le_iff₀ (by positivity)]
    refine (exit_square p (by omega) (size_pos M) P ζ).trans ?_
    rw [mul_left_comm ((M:ℝ)^2),mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right side Zn) (by norm_num : (0:ℝ) ≤ 8)
  have scatter : B * Swap.Str.mass₂ S (fun v => X v-Concrete.mean S X) ≤
      4*Swap.Str.gradient S X := by
    rw [scale,one_div,inv_mul_le_iff₀ (by positivity)]
    refine (collar_scatter (h := a) (size_pos M) X).trans ?_
    rw [mul_left_comm ((M:ℝ)^2),mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right side' Xn) (by norm_num : (0:ℝ) ≤ 4)
  have ap : 0 < A := by linarith
  have core : 48*Mod.edges Z ≤ A*Q :=
    (mul_le_mul_of_nonneg_right ac Zn).trans (by
      rw [mul_assoc]; exact mul_le_mul_of_nonneg_left low ap.le)
  have nn : 0 ≤ normSq (h*u) := sum_nonneg fun _ _ => sq_nonneg _
  rw [centered_total S f U V z mass]
  refine le_add_of_le_of_nonneg ?_ (by positivity)
  change Swap.Str.gradient S X + B * Swap.Str.mass₂ S (fun v => X v-Concrete.mean S X) +
    B*normSq (h*u) ≤ A*Q
  linarith only [scatter,grad,size,core,Zn]

end Orient.Vib.Block
