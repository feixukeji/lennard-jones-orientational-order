import Orient.Vib.Whiten
import Orient.Vib.Fin.Center

/-! Euclidean coordinates for the torus. Reuse the two-coordinate volume
identity of `flatten` with all sites free and no pins. -/
noncomputable section
open LJ MeasureTheory Finset Orient.Vib.FinVol
open scoped RealInnerProductSpace ENNReal
namespace Orient.Vib.Mod

abbrev dim (M : ℕ) := M*M*2

private def freeRecord (M : ℕ) : Record := ⟨[],∅,0,M*M,0,0,∅⟩

def enumerate (M : ℕ) : Field M ≃L[ℝ] (Fin (M*M) → Plane) :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun x i => x (finProdFinEquiv.symm i)
      invFun := fun y j => y (finProdFinEquiv j)
      left_inv := by intro x; ext1 i; simp
      right_inv := by intro y; ext1 j; simp only [Equiv.apply_symm_apply]
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }

def pack (M : ℕ) : Field M ≃L[ℝ] Vec (dim M) :=
  (enumerate M).trans (flatten (freeRecord M))

lemma pack_volume (M : ℕ) : MeasurePreserving (pack M) volume volume := by
  have e : MeasurePreserving (enumerate M) volume volume := by
    convert volume_measurePreserving_piCongrLeft (fun _ : Fin (M*M) => Plane)
      (finProdFinEquiv (m := M) (n := M)) using 1
    funext x i
    simp [MeasurableEquiv.coe_piCongrLeft,Equiv.piCongrLeft_apply,enumerate]
  exact (flatten_volume (freeRecord M)).comp e

variable {M : ℕ}

lemma pack_inner (x y : Field M) :
    ⟪pack M x,pack M y⟫ = ∑ i, ⟪x i,y i⟫ := by
  let e : Sites M × Fin 2 ≃ Fin (dim M) :=
    (Equiv.prodCongr finProdFinEquiv (Equiv.refl _)).trans finProdFinEquiv
  have h (u : Field M) (i : Sites M) (j : Fin 2) : pack M u (e (i,j)) = u i j := by
    change u (finProdFinEquiv.symm
      (finProdFinEquiv.symm (finProdFinEquiv (finProdFinEquiv i,j))).1)
      (finProdFinEquiv.symm (finProdFinEquiv (finProdFinEquiv i,j))).2 = _
    rw [Equiv.symm_apply_apply,Equiv.symm_apply_apply]
  rw [PiLp.inner_apply,← Equiv.sum_comp e,Fintype.sum_prod_type]
  exact sum_congr rfl fun i _ => by rw [PiLp.inner_apply]; simp_rw [h]

lemma pack_sq (x : Field M) : ‖pack M x‖^2 = squares x := by
  simpa only [real_inner_self_eq_norm_sq,squares] using pack_inner x x

lemma unpack_sq (x : Vec (dim M)) : squares ((pack M).symm x) = ‖x‖^2 := by
  rw [← pack_sq,ContinuousLinearEquiv.apply_symm_apply]

lemma field_le (u : Field M) : ‖u‖^2 ≤ squares u := by
  have a : 0 ≤ squares u := sum_nonneg fun _ _ => sq_nonneg _
  rw [← Real.le_sqrt (norm_nonneg _) a]
  exact (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).mpr fun i =>
    Real.le_sqrt_of_sq_le (single_le_sum (f := fun j => ‖u j‖^2) (fun _ _ => sq_nonneg _)
      (mem_univ i))

def measure (w : Field M → ℝ) (t : ℝ) : Measure (Vec (dim M)) :=
  volume.withDensity fun x => ENNReal.ofReal
    (weighted w t ((pack M).symm x) / partition w t)

variable {w : Field M → ℝ} {t : ℝ}

lemma expectation (hw : Weight w) (ht : 0 < t) (f : Vec (dim M) → ℝ) :
    (∫ z, f z ∂measure w t) = (∫ u, f (pack M u)*weighted w t u)/partition w t := by
  have p := hw.pos ht
  have m : Measurable (fun x => weighted w t ((pack M).symm x) / partition w t) :=
    ((hw.measurable t).comp (pack M).symm.continuous.measurable).div_const (partition w t)
  rw [measure,integral_withDensity_eq_integral_toReal_smul m.ennreal_ofReal
    (.of_forall fun _ => ENNReal.ofReal_lt_top),
    ← (pack_volume M).integral_comp ((pack M).continuous.measurable.measurableEmbedding
      (pack M).injective),← integral_div]
  apply integral_congr_ae
  refine .of_forall fun u => ?_
  simp only [ContinuousLinearEquiv.symm_apply_apply,
    ENNReal.toReal_ofReal (div_nonneg (hw.nn _ _) p.le),smul_eq_mul]
  ring

lemma probability (hw : Weight w) (ht : 0 < t) : IsProbabilityMeasure (measure w t) := by
  have q := expectation hw ht (fun _ => 1)
  simp only [one_mul,integral_const,smul_eq_mul,mul_one] at q
  have e : (measure w t).real Set.univ = 1 := q.trans (div_self (hw.pos ht).ne')
  exact isProbabilityMeasure_iff_real.mpr e

lemma mean (hw : Homogeneous w) (ht : 0 < t) (v : Vec (dim M)) :
    (∫ z, ⟪v,z⟫ ∂measure w t) = 0 := by
  let y := (pack M).symm v
  have e (u : Field M) : ⟪v,pack M u⟫ = ∑ i, ⟪y i,u i⟫ := by
    rw [← pack_inner,ContinuousLinearEquiv.apply_symm_apply]
  have g (i : Sites M) : Integrable (fun u : Field M => ⟪y i,u i⟫ * weighted w t u) := by
    refine (((hw.integrable ht).const_mul (‖y i‖^2)).add (weighted_sq_int hw.toWeight ht)).mono'
      (((show Continuous (fun u : Field M => ⟪y i,u i⟫) by fun_prop).measurable.mul
        (hw.measurable t)).aestronglyMeasurable) (.of_forall fun u => ?_)
    rw [norm_mul,Real.norm_eq_abs,Real.norm_of_nonneg (hw.nn t u)]
    change _ ≤ ‖y i‖^2*weighted w t u+squares u*weighted w t u
    rw [← add_mul]
    apply mul_le_mul_of_nonneg_right _ (hw.nn _ _)
    refine (abs_real_inner_le_norm _ _).trans ?_
    have a : ‖u i‖^2 ≤ squares u :=
      single_le_sum (f := fun k => ‖u k‖^2) (fun _ _ => sq_nonneg _) (mem_univ i)
    nlinarith [sq_nonneg (‖y i‖-‖u i‖)]
  rw [expectation hw.toWeight ht]
  simp_rw [e,sum_mul]
  rw [integral_finsetSum _ (fun i _ => g i),sum_eq_zero (fun i _ => hw.center ht i _),zero_div]

lemma trace_site (hw : Homogeneous w) (ht : 0 < t) (i : Sites M) :
    trace w t = ∫ z, ‖(pack M).symm z i‖^2 ∂measure w t := by
  rw [expectation hw.toWeight ht,hw.trace_site ht i]
  simp only [ContinuousLinearEquiv.symm_apply_apply]

end Orient.Vib.Mod
