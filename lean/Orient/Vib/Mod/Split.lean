import Orient.Vib.Mod.Model
import Orient.Vib.Fin.Force

/-! Separating the range of a wall from its nullspace. The two Euclidean
bases are isometric on the range and kernel, respectively. -/
noncomputable section
open MeasureTheory Module Set Real Filter Orient.Vib.FinVol Orient.Couple
open scoped RealInnerProductSpace ENNReal
namespace Orient.Vib.Mod

variable {d k n : ℕ} {K : Vec d → ℝ}

lemma split (L : Vec d →L[ℝ] Vec 4) :
    ∃ k ≤ 4, ∃ n : ℕ, ∃ e : (Vec k × Vec n) ≃L[ℝ] Vec d,
      (∀ w, ‖e (0,w)‖ = ‖w‖) ∧ ∀ z, ‖L (e z)‖ = ‖z.1‖ := by
  let f := L.toLinearMap
  let S := LinearMap.ker f
  let T := LinearMap.range f
  let R := Sᗮ
  have h : IsCompl R S := S.isCompl_orthogonal.symm
  let g : R ≃ₗ[ℝ] T := LinearMap.kerComplementEquivRange f h
  let a := (stdOrthonormalBasis ℝ T).repr.symm
  let b := (stdOrthonormalBasis ℝ S).repr.symm
  let u := a.toLinearEquiv.trans g.symm
  let e := ((u.prodCongr b.toLinearEquiv).trans
    (Submodule.prodEquivOfIsCompl R S h)).toContinuousLinearEquiv
  have eq (z : Vec (finrank ℝ T) × Vec (finrank ℝ S)) :
      e z = (u z.1 : Vec d) + (b z.2 : Vec d) := rfl
  refine ⟨finrank ℝ T,by simpa [Vec] using T.finrank_le,finrank ℝ S,e,?_,?_⟩
  · intro w
    rw [eq]
    simp only [map_zero,Submodule.coe_zero,zero_add]
    exact b.norm_map _
  intro z
  rw [eq,map_add,show L (b z.2) = 0 from (b z.2).property,add_zero]
  change ‖g (g.symm (a z.1))‖ = _
  rw [LinearEquiv.apply_symm_apply,LinearIsometryEquiv.norm_map]

variable (e : (Vec k × Vec n) ≃L[ℝ] Vec d)

def imageMap : Vec d →L[ℝ] Vec k :=
  (ContinuousLinearMap.fst ℝ (Vec k) (Vec n)).comp e.symm.toContinuousLinearMap

lemma image_apply (z : Vec k × Vec n) : imageMap e (e z) = z.1 := by
  change (e.symm (e z)).1 = _
  rw [ContinuousLinearEquiv.symm_apply_apply]

lemma fiber_smooth (hi : ∀ w, ‖e (0,w)‖ = ‖w‖) (hk : SmoothEnergy K) (x : Vec k) :
    SmoothEnergy (fun y : Vec n => K (e (x,y))) := by
  have h : ContDiff ℝ 2 (fun y : Vec n => K (e (x,y))) :=
    hk.1.comp (e.contDiff.comp (contDiff_const.prodMk contDiff_id))
  obtain ⟨a,b,ha,p⟩ := hk.2
  refine ⟨h,a,b,ha,fun y v => ?_⟩
  have g := Line.along (h.contDiffAt (x := y)) v
  have r := Line.along (hk.1.contDiffAt (x := e (x,y))) (e (0,v))
  have q : (fun t : ℝ => K (e (x,y+t • v))) =
      fun t : ℝ => K (e (x,y)+t • e (0,v)) := by
    funext t
    rw [← map_smul,← map_add,Prod.smul_mk,smul_zero,Prod.mk_add_mk,add_zero]
  have w := p (e (x,y)) (e (0,v))
  rw [hi] at w
  rw [g.second.unique (r.congr (EventuallyEq.of_eq q)).second]
  exact w

lemma prob_integrable (hk : SmoothEnergy K) : Integrable (prob K) := by
  obtain ⟨a,c,ha,h⟩ := gaussian_minorant hk
  have g : Integrable (fun x : Vec d => exp (-a*‖x‖^2)) := by
    apply Integrable.of_integral_ne_zero
    rw [GaussianFourier.integral_rexp_neg_mul_sq_norm ha]
    positivity
  refine (g.const_mul (exp (-c))).mono_nonneg
    hk.1.continuous.neg.rexp.aestronglyMeasurable (.of_forall fun _ => (exp_pos _).le)
    (.of_forall fun x => ?_)
  rw [prob,← exp_add,Real.exp_le_exp]
  linarith [h x]

lemma prob_pos (hk : SmoothEnergy K) : 0 < ∫ z, prob K z := by
  rw [integral_pos_iff_support_of_nonneg (show 0 ≤ prob K from fun _ => (exp_pos _).le)
    (prob_integrable hk)]
  simp [Function.support,prob]
  exact NeZero.ne _

def canonical (hk : SmoothEnergy K) : Ensemble d where
  K := K
  smooth := hk
  Z := ∫ z, prob K z
  pos := prob_pos hk
  P := volume.withDensity (fun x => ENNReal.ofReal (law K (∫ z, prob K z) x))
  prob := by
    constructor
    let Z := ∫ z, prob K z
    have hz : 0 < Z := prob_pos hk
    rw [withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ]
    change (∫⁻ u, ENNReal.ofReal (prob K u/Z)) = 1
    rw [← ofReal_integral_eq_lintegral_ofReal ((prob_integrable hk).div_const Z)
        (.of_forall fun _ => div_nonneg (exp_pos _).le hz.le),integral_div]
    exact (congrArg ENNReal.ofReal (div_self hz.ne')).trans ENNReal.ofReal_one
  law_eq := rfl
  score := 0
  int := integrable_zero _ _ _

lemma convex {f : Vec d → ℝ} (s : ContDiff ℝ 2 f)
    (h : ∀ x v, 0 ≤ D₂ f x v v) : ConvexOn ℝ univ f := by
  have g (z x : Vec d) : f z + fderiv ℝ f z (x-z) ≤ f x := by
    simpa using support_lower s z (x-z) (fun u => h u _)
  refine ⟨convex_univ,?_⟩
  intro x _ y _ a b ha hb hab
  let z := a • x + b • y
  have e : a • (x-z) + b • (y-z) = 0 := by
    rw [smul_sub,smul_sub,sub_add_sub_comm,← add_smul,hab,one_smul,sub_self]
  have t := congrArg (fderiv ℝ f z) e
  rw [map_add,map_smul,map_smul,map_zero,smul_eq_mul,smul_eq_mul] at t
  change f z ≤ a*f x+b*f y
  linarith only [t,mul_le_mul_of_nonneg_left (g z x) ha,mul_le_mul_of_nonneg_left (g z y) hb,
    congrArg (· * f z) hab]

lemma convex_energy (hk : SmoothEnergy K) : ConvexOn ℝ univ K := by
  obtain ⟨a,_,ha,h⟩ := hk.2
  exact convex hk.1 fun x v => (mul_nonneg ha.le (sq_nonneg _)).trans (h x v).1

end Orient.Vib.Mod
