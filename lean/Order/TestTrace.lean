import Order.WallScore

noncomputable section
open LJ Real Finset MeasureTheory
open scoped Classical RealInnerProductSpace
namespace Orient.Vib.Pinned

variable {d n m : ℕ}

def testDir (E : Vec d ≃ₗ[ℝ] Vec n) (i : Fin n) :=
  E.symm (EuclideanSpace.single i 1)

def testCoord (E : Vec d ≃ₗ[ℝ] Vec n) (i : Fin n) : Vec d →L[ℝ] ℝ :=
  (EuclideanSpace.proj i).comp E.toLinearMap.toContinuousLinearMap

lemma trace_norm (E : Vec d ≃ₗ[ℝ] Vec n) (v : Vec d) :
    (∑ i, testCoord E i v ^ 2) = ‖E v‖^2 := by
  change (∑ i, (E v i)^2) = _
  simp only [EuclideanSpace.norm_sq_eq,Real.norm_eq_abs,sq_abs]

lemma trace_expand (E : Vec d ≃ₗ[ℝ] Vec n) (f : Vec d →L[ℝ] ℝ) (v : Vec d) :
    ∑ i, f (testDir E i) * testCoord E i v = f v := by
  have expand : ∑ i, testCoord E i v • testDir E i = v := by
    apply E.injective
    simp only [testDir,map_sum,map_smul,LinearEquiv.apply_symm_apply]
    change (∑ i, E v i • EuclideanSpace.single i 1) = E v
    simpa only [EuclideanSpace.basisFun_apply,EuclideanSpace.basisFun_repr] using
      (EuclideanSpace.basisFun (Fin n) ℝ).sum_repr (E v)
  calc
    _ = ∑ i, f (testCoord E i v • testDir E i) :=
      sum_congr rfl fun i _ => by rw [map_smul,smul_eq_mul,mul_comm]
    _ = f v := by rw [← map_sum,expand]

lemma trace_bound (E : Vec d ≃ₗ[ℝ] Vec n) (L : Vec d →L[ℝ] Vec m)
    {K : ℝ} (hk : 0 ≤ K) (bound : ∀ v, ‖L v‖^2 ≤ K*‖E v‖^2) :
    ∑ i, ‖L (testDir E i)‖^2 ≤ m*K := by
  have row (j : Fin m) : (∑ i, (L (testDir E i) j)^2) ≤ K := by
    let f := (EuclideanSpace.proj j : Vec m →L[ℝ] ℝ).comp L
    let v := E.symm (WithLp.toLp 2 fun i => f (testDir E i))
    let S := ∑ i, f (testDir E i)^2
    have coord (i : Fin n) : testCoord E i v = f (testDir E i) := by
      change E v i = _
      unfold v
      rw [LinearEquiv.apply_symm_apply]
    have value : f v = S := by
      rw [← trace_expand E f v]
      simp only [coord,S,pow_two]
    have mass : ‖E v‖^2 = S := by
      rw [← trace_norm]
      simp only [coord,S]
    have h : (f v)^2 ≤ K*‖E v‖^2 := by
      rw [← sq_abs]
      exact (pow_le_pow_left₀ (norm_nonneg _) (PiLp.norm_apply_le (L v) j) 2).trans (bound v)
    rw [value,mass,pow_two] at h
    have nn : 0 ≤ S := sum_nonneg fun _ _ => sq_nonneg _
    rcases nn.eq_or_lt with zero|pos
    · exact zero.symm.trans_le hk
    exact le_of_mul_le_mul_right h pos
  simp only [EuclideanSpace.norm_sq_eq,Real.norm_eq_abs,sq_abs]
  rw [sum_comm]
  refine (sum_le_sum (s := univ) (fun j _ => row j)).trans_eq ?_
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]

end Orient.Vib.Pinned
