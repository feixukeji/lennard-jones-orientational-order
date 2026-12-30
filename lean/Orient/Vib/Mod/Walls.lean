import Orient.Vib.Mod.Tests
import Orient.Vib.Mod.Radial

/-! Deterministic bounds for the actual wall sum and for the sum with any
one occurrence removed. The last inequality retains the random coefficients. -/
noncomputable section
open LJ Set Finset Orient.Vib.FinVol
namespace Orient.Vib.Mod

section
variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f g : E → ℝ}

lemma hess_add (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g) (x v : E) :
    D₂ (fun u => f u+g u) x v v = D₂ f x v v + D₂ g x v v :=
  (Line.along (hf.add hg).contDiffAt v (x := x)).second.deriv.symm.trans
    ((Line.along hf.contDiffAt v (x := x)).add (Line.along hg.contDiffAt v)).second.deriv

lemma hess_sub (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g) (x v : E) :
    D₂ (fun u => f u-g u) x v v = D₂ f x v v - D₂ g x v v :=
  (Line.along (hf.sub hg).contDiffAt v (x := x)).second.deriv.symm.trans
    ((Line.along hf.contDiffAt v (x := x)).sub (Line.along hg.contDiffAt v)).second.deriv

lemma hess_sum {ι : Type} (s : Finset ι) (g : ι → E → ℝ)
    (hg : ∀ i ∈ s, ContDiff ℝ 2 (g i)) (x v : E) :
    D₂ (fun u => ∑ i ∈ s, g i u) x v v = ∑ i ∈ s, D₂ (g i) x v v :=
  (Line.along (ContDiff.sum hg).contDiffAt v (x := x)).second.deriv.symm.trans
    (Line.sum (s := s) (fun i hi => Line.along ((hg i hi).contDiffAt (x := x)) v)).second.deriv

lemma hess_comp {p : F → ℝ} (hp : ContDiff ℝ 2 p) (A : E →L[ℝ] F) (x v : E) :
    D₂ (fun u => p (A u)) x v v = D₂ p (A x) (A v) (A v) := by
  have h := Line.along ((hp.comp A.contDiff).contDiffAt (x := x)) v
  refine h.second.deriv.symm.trans ?_
  simp only [Function.comp_apply,map_add,map_smul]
  exact (Line.along (hp.contDiffAt (x := A x)) (A v)).second.deriv

end

variable {M : ℕ} {a : Params}

abbrev Idx (M top : ℕ) := Sites M × (Σ k : Fin (top+1), Test k.val)

def argument (a : Params) {top : ℕ} (p : Idx M top) : Field M →L[ℝ] Vec 4 :=
  wallMap a p.1 p.2.1.val p.2.2

def single (a : Params) (n : ℕ) {top : ℕ} (p : Idx M top) (u : Field M) :=
  penalty (Radial.join n) (argument a p u)

lemma single_smooth (a : Params) (n : ℕ) {top : ℕ} (p : Idx M top) :
    ContDiff ℝ 2 (single a n p) :=
  (penalty_smooth (Radial.join_mem n)).comp (argument a p).contDiff

lemma active_sum (hb : 0 < a.b) (n top : ℕ) :
    active a n top (M := M) = fun u => ∑ p : Idx M top, single a n p u := by
  funext u
  rw [active_eq hb]
  conv_rhs => rw [Fintype.sum_prod_type]
  apply sum_congr rfl
  intro i _
  rw [← Fin.sum_univ_eq_sum_range,Fintype.sum_sigma]
  rfl

lemma active_hess (hb : 0 < a.b) (n top : ℕ) (u v : Field M) :
    D₂ (active a n top) u v v = ∑ p : Idx M top, D₂ (single a n p) u v v := by
  rw [active_sum hb]
  exact hess_sum _ _ (fun p _ => single_smooth _ _ p) u v

lemma single_hess (a : Params) (n : ℕ) {top : ℕ} (p : Idx M top) (u v : Field M) :
    D₂ (single a n p) u v v =
      D₂ (penalty (Radial.join n)) (argument a p u) (argument a p v) (argument a p v) :=
  hess_comp (penalty_smooth (Radial.join_mem n)) _ u v

lemma single_nn (a : Params) (n : ℕ) {top : ℕ} (p : Idx M top) (u v : Field M) :
    0 ≤ D₂ (single a n p) u v v := by
  rw [single_hess]
  exact (penalty_hessian (Radial.join_mem n)
    (Radial.curvature (Radial.join_mem n).2).choose_spec _ _).1.1

lemma remove_one (hb : 0 < a.b) (n : ℕ) {top : ℕ} (p : Idx M top) (u v : Field M) :
    D₂ (single a n p) u v v ≤ D₂ (active a n top) u v v := by
  rw [active_hess hb]
  exact single_le_sum (fun i _ => single_nn a n i u v) (mem_univ p)

theorem active_bounds (hb : 0 < a.b) (n top M : ℕ) :
    ∃ K ≥ (0:ℝ), ∀ u v : Field M, D₂ (active a n top) u v v ∈ Icc 0 (K*‖v‖^2) := by
  obtain ⟨B,h⟩ := Radial.curvature (Radial.join_mem n).2
  have b := (h 0).1.trans (h 0).2
  refine ⟨∑ p : Idx M top, B*‖argument a p‖^2,
    sum_nonneg fun _ _ => mul_nonneg b (sq_nonneg _),fun u v => ?_⟩
  rw [active_hess hb,sum_mul]
  refine ⟨sum_nonneg fun i _ => single_nn _ _ i u v,sum_le_sum fun p _ => ?_⟩
  rw [single_hess]
  refine (penalty_hessian (Radial.join_mem n) h _ _).1.2.trans ?_
  rw [mul_assoc,← mul_pow]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _)
    ((argument a p).le_opNorm v) _) b

theorem active_random (hb : 0 < a.b) (n top : ℕ) (u v : Field M) :
    D₂ (active a n top) u v v ≤ ∑ p : Idx M top,
      2*Radial.strength (Radial.join n) ‖argument a p u‖ * ‖argument a p v‖^2 := by
  rw [active_hess hb]
  apply sum_le_sum
  intro p _
  rw [single_hess]
  exact (penalty_hessian (Radial.join_mem n)
    (Radial.curvature (Radial.join_mem n).2).choose_spec _ _).2

end Orient.Vib.Mod
