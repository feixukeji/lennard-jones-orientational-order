import Order.MaxLinear

noncomputable section
open LJ Real Finset MeasureTheory
open scoped RealInnerProductSpace
namespace Orient.Vib.MaxLinear
open Cpl FinVol

def planeCost (n : ℕ) := (2:ℝ)^n * (2*cost (2*n))

lemma planeCost_pos (n : ℕ) : 0 < planeCost n := by
  have := cost_pos (2*n)
  unfold planeCost
  positivity

theorem plane_max {d : ℕ} {K : Vec d → ℝ} {P : Measure (Vec d)} {B L : ℝ}
    {ι : Type} (S : Finset ι) (A : ι → Vec d →L[ℝ] Plane) (n : ℕ)
    (hk : SmoothEnergy K) (hp : Boltzmann K P) (hb : 0 < B) (hL : 1 ≤ L)
    (size : (S.card:ℝ) ≤ exp L)
    (dual : ∀ i ∈ S, ∀ x v, ‖A i v‖^2 ≤ B*Mod.D₂ K x v v)
    (mean : ∀ v, (∫ z, ⟪v,z⟫ ∂P) = 0) :
    ∃ g, Budget P g (planeCost n * (L*B)^n) ∧
      ∀ z, 0 < g z ∧ ∀ i ∈ S, ‖A i z‖^(2*n) ≤ g z := by
  have component (j : Fin 2) :
      ∃ g, Budget P g (cost (2*n) * (L*B)^n) ∧
        ∀ z, 0 < g z ∧ ∀ i ∈ S, ((A i z j)^2)^n ≤ g z := by
    have bound (i) (hi : i ∈ S) (x v) : (coord (A i) j v)^2 ≤ B*Mod.D₂ K x v v := by
      rw [← sq_abs]
      exact (pow_le_pow_left₀ (norm_nonneg _) (PiLp.norm_apply_le (A i v) j) 2).trans
        (dual i hi x v)
    have center (i) (_ : i ∈ S) : (∫ z, coord (A i) j z ∂P) = 0 := by
      simpa only [InnerProductSpace.toDual_symm_apply] using
        mean ((InnerProductSpace.toDual ℝ (Vec d)).symm (coord (A i) j))
    obtain ⟨g,budget,major⟩ := MaxLinear.maximum S (fun i => coord (A i) j) (2*n)
      hk hp hb hL size bound center
    have pos := zero_lt_one.trans_le hL
    rw [pow_mul,Real.sq_sqrt (by positivity)] at budget
    refine ⟨g,budget,fun z => ⟨(major z).1,fun i hi => ?_⟩⟩
    have h := (major z).2 i hi
    rw [pow_mul,sq_abs] at h
    exact h
  obtain ⟨g,hg,mg⟩ := component 0
  obtain ⟨f,hf,mf⟩ := component 1
  refine ⟨_,((hg.add hf).mul (by positivity : 0 ≤ (2:ℝ)^n)).mono ?_,fun z => ?_⟩
  · unfold planeCost
    exact le_of_eq (by ring)
  refine ⟨mul_pos (by positivity) (add_pos (mg z).1 (mf z).1),fun i hi => ?_⟩
  have large : ∃ j : Fin 2, ‖A i z‖^2 ≤ 2*(A i z j)^2 ∧ ((A i z j)^2)^n ≤ g z + f z := by
    rw [Local.norm_sq_coord]
    rcases le_total ((A i z 0)^2) ((A i z 1)^2) with h|h
    · exact ⟨1,by linarith only [h],((mf z).2 i hi).trans (le_add_of_nonneg_left (mg z).1.le)⟩
    exact ⟨0,by linarith only [h],((mg z).2 i hi).trans (le_add_of_nonneg_right (mf z).1.le)⟩
  obtain ⟨j,upper,pay⟩ := large
  rw [pow_mul]
  refine (pow_le_pow_left₀ (sq_nonneg _) upper n).trans ?_
  rw [mul_pow]
  exact mul_le_mul_of_nonneg_left pay (by positivity)

end Orient.Vib.MaxLinear
