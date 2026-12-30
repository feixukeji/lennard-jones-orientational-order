import Order.SectorPartialsDiff
import Mathlib.Analysis.Calculus.ContDiff.Bounds

/-! Compare the operator norm and the coordinate bounds on each open
labelled sector. In the direction from Fréchet to coordinate derivatives
the axes are unit vectors, so the bound does not change. -/
noncomputable section
open LJ Set Filter Topology
open scoped Classical
namespace Orient.Evo.SectorPartials
open Concrete

variable {k n : ℕ} {x : Sector k} {s : Set (Sector k)} {f : Sector k → ℝ} {M : ℝ}

def Data (M : ℝ) (x : Sector k) : ℕ → (Sector k → ℝ) → Prop
  | 0, g => |g x| ≤ M ∧ ContinuousAt g x
  | m+1, g => |g x| ≤ M ∧ ContinuousAt g x ∧ ∀ a : Axis k,
      DifferentiableAt ℝ (g ∘ line x a.1 a.2) 0 ∧ Data M x m (component a g)

lemma Data.cont (h : Data M x n f) : ContinuousAt f x := by
  cases n with
  | zero => exact h.2
  | succ => exact h.2.1

private lemma component_norm (hf : ContDiffAt ℝ (↑n+1) f x) (a : Axis k)
    {m : ℕ} (hm : m ≤ n) :
    ‖iteratedFDeriv ℝ m (component a f) x‖ ≤ ‖iteratedFDeriv ℝ (m+1) f x‖ := by
  have e : component a f =ᶠ[𝓝 x] fun y => fderiv ℝ f y (axis a) := by
    filter_upwards [hf.eventually (by norm_cast; simp)] with y hy
    exact part_eq (hy.differentiableAt (by simp)) _ _
  rw [(e.iteratedFDeriv ℝ m).eq_of_nhds, ← norm_iteratedFDeriv_fderiv]
  have h := norm_iteratedFDeriv_clm_apply_const (c := axis a) (n := m)
    (hf.fderiv_right le_rfl) (by exact_mod_cast hm)
  rwa [axis_norm, one_mul] at h

lemma of_bound (hf : ContDiffAt ℝ n f x)
    (b : ∀ m : ℕ, m ≤ n → ‖iteratedFDeriv ℝ m f x‖ ≤ M) : Data M x n f := by
  induction n generalizing f with
  | zero =>
    exact ⟨by simpa only [norm_iteratedFDeriv_zero, Real.norm_eq_abs] using b 0 le_rfl,
      hf.continuousAt⟩
  | succ n ih =>
    rw [Nat.cast_succ] at hf
    refine ⟨by simpa only [norm_iteratedFDeriv_zero, Real.norm_eq_abs] using b 0 (Nat.zero_le _),
      hf.continuousAt, fun a => ⟨?_, ih (part_smooth hf a.1 a.2) ?_⟩⟩
    · apply DifferentiableAt.comp _ _ (line_smooth _ _ _ _)
      rw [line_zero]
      exact hf.differentiableAt (by simp)
    exact fun m hm => (component_norm hf a hm).trans (b _ (Nat.succ_le_succ hm))

private lemma term_norm {m : ℕ} (a : Axis k) (hf : ContDiffAt ℝ m f x) :
    ‖iteratedFDeriv ℝ m (fun y => f y • coord a) x‖ ≤ ‖iteratedFDeriv ℝ m f x‖ := by
  let L := (ContinuousLinearMap.id ℝ ℝ).smulRight (coord a)
  have hL : ‖L‖ ≤ 1 := by
    refine L.opNorm_le_bound zero_le_one fun t => ?_
    change ‖t • coord a‖ ≤ _
    rw [norm_smul, one_mul]
    exact mul_le_of_le_one_right (norm_nonneg _) (coord_norm a)
  exact (L.norm_iteratedFDeriv_comp_left (n := m) hf le_rfl).trans
    (mul_le_of_le_one_left (norm_nonneg _) hL)

private lemma differential_norm {m : ℕ}
    (smooth : ∀ a : Axis k, ContDiffAt ℝ m (component a f) x)
    (b : ∀ a : Axis k, ‖iteratedFDeriv ℝ m (component a f) x‖ ≤ M) :
    ‖iteratedFDeriv ℝ m (differential f) x‖ ≤ (k:ℝ)*2*M := by
  let g (a : Axis k) (y : Sector k) := component a f y • coord a
  have hg (a : Axis k) (_ : a ∈ Finset.univ) : ContDiffAt ℝ m (g a) x :=
    (smooth a).smul_const _
  unfold differential
  rw [iteratedFDeriv_fun_sum_apply hg]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum (g := fun _ => M)
    fun a _ => (term_norm a (smooth a)).trans (b a)).trans_eq ?_)
  simp [Axis, Finset.sum_const, nsmul_eq_mul]

theorem to_bound (hs : IsOpen s) (nn : 0 ≤ M) (data : ∀ x ∈ s, Data M x n f) :
    ContDiffOn ℝ n f s ∧ ∀ x ∈ s, ∀ m : ℕ, m ≤ n →
      ‖iteratedFDeriv ℝ m f x‖ ≤ (1+(k:ℝ)*2)^n*M := by
  induction n generalizing f with
  | zero =>
    rw [Nat.cast_zero, contDiffOn_zero]
    refine ⟨fun x hx => (data x hx).cont.continuousWithinAt, fun x hx m hm => ?_⟩
    rw [Nat.eq_zero_of_le_zero hm, norm_iteratedFDeriv_zero, Real.norm_eq_abs, pow_zero, one_mul]
    exact (data x hx).1
  | succ n ih =>
    have lower (a : Axis k) := ih (f := component a f) fun x hx => ((data x hx).2.2 a).2
    have der (x) (hx : x ∈ s) : HasFDerivAt f (differential f x) x :=
      has_derivative hs hx (fun a y hy => ((data y hy).2.2 a).1)
        (fun a => ((data x hx).2.2 a).2.cont)
    constructor
    · rw [Nat.cast_succ, contDiffOn_succ_iff_fderiv_of_isOpen hs]
      refine ⟨fun x hx => (der x hx).differentiableAt.differentiableWithinAt, by simp,
        ContDiffOn.congr (f := differential f) ?_ (fun x hx => (der x hx).fderiv)⟩
      exact ContDiffOn.sum fun a _ => (lower a).1.smul contDiffOn_const
    intro x hx m hm
    have one : 1 ≤ 1+(k:ℝ)*2 := le_add_of_nonneg_right (by positivity)
    cases m with
    | zero =>
      rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs]
      exact (data x hx).1.trans (le_mul_of_one_le_left nn (one_le_pow₀ one))
    | succ m =>
      have le := Nat.le_of_succ_le_succ hm
      have eq : fderiv ℝ f =ᶠ[𝓝 x] differential f :=
        (hs.eventually_mem hx).mono fun y hy => (der y hy).fderiv
      rw [← norm_iteratedFDeriv_fderiv, (eq.iteratedFDeriv ℝ m).eq_of_nhds]
      refine (differential_norm (f := f) (x := x) (m := m)
        (fun a => ((lower a).1.contDiffAt (hs.mem_nhds hx)).of_le (by exact_mod_cast le))
        (fun a => (lower a).2 x hx m le)).trans ?_
      rw [pow_succ' _ n, mul_assoc (1+(k:ℝ)*2)]
      exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) (by positivity)

end Orient.Evo.SectorPartials
