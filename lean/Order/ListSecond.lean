import Orient.Vib.Mod.Periodic

noncomputable section
open LJ hiding phi
open Filter Topology Real
namespace Orient.Vib.Mod
open Concrete

private lemma subtract_affine {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : E → ℝ} {u : E} (hf : ContDiffAt ℝ 2 F u) (v : E) (a b : ℝ) {P : ℝ → ℝ}
    (eq : ∀ t : ℝ, F (u + t • v) = a + b*t - P t) :
    D₂ F u v v = -deriv (deriv P) 0 := by
  have idLine : Line (fun t : ℝ => t) 1 0 :=
    ⟨.of_forall fun t => (hasDerivAt_id' t).differentiableAt, hasDerivAt_id' _,
      by rw [deriv_id'']; exact hasDerivAt_const _ _⟩
  have aff : Line (fun t : ℝ => a + b*t) b 0 := by
    simpa using (Line.const a).add (idLine.scale b)
  have e : P = fun t : ℝ => a + b*t - F (u + t • v) := by
    funext t
    rw [eq, sub_sub_cancel]
  rw [e, (aff.sub (Line.along hf v)).second.deriv, zero_sub, neg_neg]

theorem list_second {M : ℕ} {a : Params} {U : Correction} {l L : ℝ}
    (m : Margin a l) (h : Regular a.η L U) (k : ℕ) (i : Sites M) (u v : Field M) :
    let z := triPoint l
    let V := offsets (listRadius a*2^k)
    let q := fun t : ℝ => relative i u + t • relative i v
    D₂ (fun w => remainder a U l k (relative i w)) u v v =
      -deriv (deriv (fun t => shield a V z (q t) * phi U V k (z+(√a.β)⁻¹ • q t))) 0 := by
  intro z V q
  let s := (√a.β)⁻¹
  let F := fun w : Field M => phi U V k (z + relative i w)
  have hv : 0 ∉ V := by simp [V, offsets_iff]
  have zero : relative i 0 = 0 := by simpa using relative_smul i 0 0
  have hF : ContDiffAt ℝ 6 F 0 := by
    have root (w : Field M) : (z + relative i w) 0 = 0 := by
      have e : z 0 = 0 := by ext d; fin_cases d <;> simp [z, triPoint]
      simp [e, relative, at_zero]
    exact phi_smooth h m.eta.le root hv (by rw [zero, add_zero]; exact m.apart _)
      (fun j => contDiffAt_const.add (relative_smooth i j).contDiffAt) k
  have linear (w : Field M) :
      deriv (fun t : ℝ => phi U V k (z + t • relative i w)) 0 = fderiv ℝ F 0 w := by
    simpa only [zero_add, F, relative_smul] using
      (Line.along (hF.of_le (m := 2) (by norm_num)) w).first.deriv
  have eq (w : Field M) : remainder a U l k (relative i w) =
      phi U V k z + s * fderiv ℝ F 0 w -
        shield a V z (relative i w) * phi U V k (z + s • relative i w) := by
    rw [← linear]
    simp only [remainder, zero_smul, add_zero, V, z, s]
  refine subtract_affine ((correction_smooth m h k i).of_le (m := 2) (by norm_num)).contDiffAt
    v (phi U V k z + s * fderiv ℝ F 0 u) (s * fderiv ℝ F 0 v) ?_
  intro t
  have et : relative i (u + t • v) = q t := funext fun j => relative_line u v i j t
  rw [eq, et, map_add, map_smul, smul_eq_mul]
  unfold s
  ring

end Orient.Vib.Mod
