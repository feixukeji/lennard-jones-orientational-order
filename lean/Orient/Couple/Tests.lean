import Orient.Couple.Plans
import Orient.Couple.Moments

open MeasureTheory
open scoped RealInnerProductSpace
noncomputable section
namespace Orient.Couple
variable {d e k : ℕ} {K : Vec d → ℝ} {L : Vec e → ℝ}
  {P : Measure (Vec d)} {Q : Measure (Vec e)} {J : Measure (Vec d × Vec e)}
  (A : Vec k →ₗᵢ[ℝ] Vec d) (B : Vec k →ₗᵢ[ℝ] Vec e)

def delta (u : Vec k) (z : Vec d × Vec e) := ⟪A u, z.1⟫ - ⟪B u, z.2⟫
def quadTest (u : Vec k) (z : Vec d × Vec e) := delta A B u z ^ 2
def obs (K : Vec d → ℝ) (L : Vec e → ℝ)
    (A : Vec k →ₗᵢ[ℝ] Vec d) (B : Vec k →ₗᵢ[ℝ] Vec e) (u v : Vec k) (z : Vec d × Vec e) :=
  delta A B u z * (fderiv ℝ K z.1 (A v) - fderiv ℝ L z.2 (B v))

variable (hk : SmoothEnergy K) (hl : SmoothEnergy L) (hp : Boltzmann K P) (hq : Boltzmann L Q)
include hk hl hp hq

lemma delta_L2 (hj : Coupled P Q J) (u : Vec k) : MemLp (delta A B u) 2 J :=
  ((coord_L2 hk hp (A u)).comp_measurePreserving (fst_mp hj)).sub
    ((coord_L2 hl hq (B u)).comp_measurePreserving (snd_mp hj))

lemma controlled_quad (u : Vec k) : Controlled P Q (quadTest A B u) := by
  unfold quadTest delta
  simp only [sq]
  have hf := coord_L2 hk hp (A u)
  have hg := coord_L2 hl hq (B u)
  exact controlled_diff (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop) hf hf hg hg

lemma controlled_obs (u v : Vec k) : Controlled P Q (obs K L A B u v) := by
  have hc := hk.1.continuous_fderiv (by norm_num)
  have hc' := hl.1.continuous_fderiv (by norm_num)
  exact controlled_diff (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop)
    (coord_L2 hk hp (A u)) (score_L2 hk hp (A v))
    (coord_L2 hl hq (B u)) (score_L2 hl hq (B v))

lemma sum_obs (hj : Coupled P Q J) (u : Vec k) :
    let b := EuclideanSpace.basisFun (Fin k) ℝ
    ∑ i, ⟪u, b i⟫ * (∫ z, obs K L A B u (b i) z ∂J) = ∫ z, obs K L A B u u z ∂J := by
  intro b
  simp_rw [← integral_const_mul]
  rw [← integral_finsetSum _ (fun i _ =>
    ((controlled_obs A B hk hl hp hq u (b i)).integrable hj).const_mul _)]
  apply integral_congr_ae
  refine Filter.Eventually.of_forall fun z => ?_
  have he : ∑ i, ⟪u,b i⟫ • b i = u := by
    exact (Finset.sum_congr rfl fun i _ =>
      congrArg (fun t : ℝ => t • b i) (real_inner_comm (b i) u)).trans (b.sum_repr' _)
  have h₁ := congrArg (fun v => fderiv ℝ K z.1 (A v)) he
  have h₂ := congrArg (fun v => fderiv ℝ L z.2 (B v)) he
  simp only [map_sum, map_smul, smul_eq_mul] at h₁ h₂
  unfold obs
  rw [← h₁, ← h₂, ← Finset.sum_sub_distrib, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

end Orient.Couple
