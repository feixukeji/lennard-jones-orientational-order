import Orient.Thin.Leaf
import LJ.Split

noncomputable section
open LJ MeasureTheory Finset Real
open scoped Classical ENNReal
namespace Orient.Vib.Mod

def forestGaussian {ι : Type} (f : ι → ι) (B : Finset ι) (c t : ℝ) (u : ι → Plane) :=
  ∏ i ∈ B, Real.exp (if f i = i then -t*‖u i‖^2 else -c*‖u i-u (f i)‖^2)

private lemma plane_gaussian {c : ℝ} (hc : 0 < c) (y : Plane) :
    (∫⁻ z : Plane, ENNReal.ofReal (exp (-c * ‖z-y‖^2))) = ENNReal.ofReal (π/c) := by
  have int : Integrable (fun z : Plane => exp (-c * ‖z‖^2)) := by
    by_contra h
    exact (div_pos pi_pos hc).ne' ((integral_gaussian_plane hc).symm.trans (integral_undef h))
  rw [lintegral_sub_right_eq_self (fun z : Plane => ENNReal.ofReal (exp (-c * ‖z‖^2))) y,
    ← ofReal_integral_eq_lintegral_ofReal int (.of_forall fun _ => (exp_pos _).le),
    integral_gaussian_plane hc]

private lemma forest_meas {ι : Type} (f : ι → ι) (B : Finset ι) (c t : ℝ) :
    Measurable (forestGaussian f B c t) := by
  unfold forestGaussian
  refine measurable_fun_prod B fun i _ => ?_
  by_cases h : f i = i <;> simp only [h, ↓reduceIte] <;> fun_prop

-- Remove a nonroot leaf whenever possible. Once only roots remain,
-- each remaining coordinate occurs in its own Gaussian factor alone.
private lemma forest_leaf {ι : Type} [Fintype ι] [DecidableEq ι] {f : ι → ι}
    (exit : Thin.Cluster.Exit f (univ.filter (fun i => f i ≠ i)))
    {B : Finset ι} (hb : B.Nonempty) : ∃ i ∈ B, ∀ j ∈ B.erase i, f j ≠ i := by
  let S := B.filter fun j => f j ≠ j
  by_cases hs : S.Nonempty
  · have ex : Thin.Cluster.Exit f S :=
      fun T hT => exit T (hT.trans (filter_subset_filter _ (subset_univ _)))
    obtain ⟨i, hi, leaf⟩ := Thin.Cluster.leaf ex hs
    refine ⟨i, (mem_filter.mp hi).1, fun j hj => ?_⟩
    obtain ⟨ne, m⟩ := mem_erase.mp hj
    by_cases root : f j = j
    · exact root.symm ▸ ne
    exact leaf j (mem_filter.mpr ⟨m, root⟩)
  obtain ⟨i, hi⟩ := hb
  refine ⟨i, hi, fun j hj eq => ?_⟩
  obtain ⟨ne, m⟩ := mem_erase.mp hj
  exact hs ⟨j, mem_filter.mpr ⟨m, fun root => ne (root.symm.trans eq)⟩⟩

private lemma integrate_coordinate {ι : Type} [DecidableEq ι] {f : ι → ι} {B : Finset ι}
    {i : ι} {c t : ℝ} (hc : 0 < c) (ht : 0 < t) (hi : i ∈ B)
    (leaf : ∀ j ∈ B.erase i, f j ≠ i) (u : ι → Plane) :
    (∫⁻ z : Plane, ENNReal.ofReal (forestGaussian f B c t (Function.update u i z))) =
      ENNReal.ofReal (if f i = i then π/t else π/c) *
        ENNReal.ofReal (forestGaussian f (B.erase i) c t u) := by
  let g := fun z : Plane => exp (if f i = i then -t*‖z‖^2 else -c*‖z-u (f i)‖^2)
  have split (z : Plane) :
      ENNReal.ofReal (forestGaussian f B c t (Function.update u i z)) =
        ENNReal.ofReal (g z) * ENNReal.ofReal (forestGaussian f (B.erase i) c t u) := by
    rw [← ENNReal.ofReal_mul (show 0 ≤ g z from (exp_pos _).le)]
    apply congrArg ENNReal.ofReal
    rw [forestGaussian, ← mul_prod_erase _ _ hi, Function.update_self]
    refine congrArg₂ (· * ·) ?_ (prod_congr rfl fun j hj => ?_)
    · by_cases root : f i = i <;> simp [g, root]
    · rw [Function.update_of_ne (mem_erase.mp hj).1, Function.update_of_ne (leaf j hj)]
  have mass : (∫⁻ z, ENNReal.ofReal (g z)) = ENNReal.ofReal (if f i = i then π/t else π/c) := by
    by_cases root : f i = i
    · simpa [g, root] using plane_gaussian ht 0
    · simpa [g, root] using plane_gaussian hc (u (f i))
  simp_rw [split]
  rw [lintegral_mul_const' _ _ ENNReal.ofReal_ne_top, mass]

private lemma forest_marginal {ι : Type} [Fintype ι] [DecidableEq ι] {f : ι → ι}
    (exit : Thin.Cluster.Exit f (univ.filter (fun i => f i ≠ i))) {c t : ℝ}
    (hc : 0 < c) (ht : 0 < t) (B : Finset ι) (u : ι → Plane) :
    lmarginal (fun _ => (volume : Measure Plane)) B
        (fun v => ENNReal.ofReal (forestGaussian f B c t v)) u =
      ENNReal.ofReal (∏ i ∈ B, if f i = i then π/t else π/c) := by
  induction B using Finset.strongInductionOn with
  | _ B ih =>
    rcases B.eq_empty_or_nonempty with rfl | hb
    · simp [forestGaussian]
    obtain ⟨i, hi, leaf⟩ := forest_leaf exit hb
    rw [lmarginal_erase' _ (forest_meas f B c t).ennreal_ofReal hi]
    simp_rw [integrate_coordinate hc ht hi leaf]
    have nn : 0 ≤ (if f i = i then π/t else π/c) := by split <;> positivity
    rw [← mul_prod_erase B _ hi, ENNReal.ofReal_mul nn, ← ih _ (erase_ssubset hi)]
    unfold lmarginal
    exact lintegral_const_mul' _ _ ENNReal.ofReal_ne_top

theorem gaussian_forest {ι : Type} [Fintype ι] [DecidableEq ι] (f : ι → ι)
    (exit : Thin.Cluster.Exit f (univ.filter (fun i => f i ≠ i))) {c t : ℝ}
    (hc : 0 < c) (ht : 0 < t) :
    Integrable (forestGaussian f univ c t) ∧
      (∫ u, forestGaussian f univ c t u) =
        ∏ i, if f i = i then π/t else π/c := by
  have mass : (∫⁻ u, ENNReal.ofReal (forestGaussian f univ c t u)) =
      ENNReal.ofReal (∏ i, if f i = i then π/t else π/c) := by
    rw [volume_pi, lintegral_eq_lmarginal_univ (0 : ι → Plane)]
    exact forest_marginal exit hc ht _ _
  have nn : 0 ≤ᵐ[volume] forestGaussian f univ c t :=
    .of_forall fun _ => prod_nonneg fun _ _ => (exp_pos _).le
  have m := (forest_meas f univ c t).aestronglyMeasurable (μ := volume)
  refine ⟨(lintegral_ofReal_ne_top_iff_integrable m nn).mp (by rw [mass]; exact ENNReal.ofReal_ne_top),
    ?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae nn m, mass, ENNReal.toReal_ofReal]
  exact prod_nonneg fun _ _ => by split <;> positivity

end Orient.Vib.Mod
