import Orient.Couple.Tests
import Orient.Vib.Tilt

/-! A common Euclidean chart. The ambient spaces and the chart embeddings
can differ, e.g. a frame in a graph and a translation on a complete torus.
The potentials already contain the mass, centring tilt and regularized walls. -/
noncomputable section
open MeasureTheory Orient.Couple Real
open scoped RealInnerProductSpace
namespace Orient.Vib.Cpl

structure Law (d k : ℕ) where
  K : Vec d → ℝ
  P : Measure (Vec d)
  A : Vec k →ₗᵢ[ℝ] Vec d
  smooth : SmoothEnergy K
  gibbs : Boltzmann K P
  mean : ∀ u, (∫ z, ⟪A u,z⟫ ∂P) = 0

variable {d e k : ℕ} (U : Law d k) (V : Law e k)
abbrev Sample (d e : ℕ) := Vec d × Vec e
abbrev Plan (d e : ℕ) := Measure (Sample d e)

def Law.dual (C : ℝ) (u : Vec k) :=
  ∀ z v, ⟪U.A u,v⟫^2 ≤ C*fderiv ℝ (fderiv ℝ U.K) z v v

abbrev W (u : Vec k) := delta U.A V.A u

def Sync (J : Plan d e) :=
  Coupled U.P V.P J ∧ ∀ u, (∫ z, obs U.K V.K U.A V.A u u z ∂J) = 0

theorem sync (cn : CommonNoise) : ∃ J, Sync U V J :=
  cn d e k _ _ U.smooth V.smooth _ _ U.gibbs V.gibbs U.A V.A

def drive (u : Vec k) (h : ℝ) (z : Sample d e) :=
  fderiv ℝ U.K z.1 (U.A u) - fderiv ℝ V.K z.2 (V.A u) - h

def test {n : ℕ} (u : Fin n → Vec k) (h ζ : Fin n → ℝ) (z : Sample d e) :=
  ∑ i, ζ i ^ 2 * (W U V (u i) z * drive U V (u i) (h i) z)

variable {U V} {J : Plan d e}

lemma first_marginal {P : Measure (Vec d)} {Q : Measure (Vec e)}
    (hj : Coupled P Q J) (f : Vec d → ℝ) (hf : Integrable f P) :
    (∫ z, f z.1 ∂J) = ∫ x, f x ∂P := by
  have m := hf.aestronglyMeasurable
  rw [← hj.1] at m
  rw [← integral_map measurable_fst.aemeasurable m,hj.1]

lemma second_marginal {P : Measure (Vec d)} {Q : Measure (Vec e)}
    (hj : Coupled P Q J) (f : Vec e → ℝ) (hf : Integrable f Q) :
    (∫ z, f z.2 ∂J) = ∫ x, f x ∂Q := by
  have m := hf.aestronglyMeasurable
  rw [← hj.2] at m
  rw [← integral_map measurable_snd.aemeasurable m,hj.2]

lemma mean_zero (hj : Coupled U.P V.P J) (u : Vec k) :
    (∫ z, W U V u z ∂J) = 0 := by
  have := U.gibbs.1
  have := V.gibbs.1
  have p := (coord_L2 U.smooth U.gibbs (U.A u)).integrable (by norm_num)
  have q := (coord_L2 V.smooth V.gibbs (V.A u)).integrable (by norm_num)
  unfold W delta
  have a : Integrable (fun z : Sample d e => ⟪U.A u,z.1⟫) J :=
    (fst_mp hj).integrable_comp_of_integrable p
  have b : Integrable (fun z : Sample d e => ⟪V.A u,z.2⟫) J :=
    (snd_mp hj).integrable_comp_of_integrable q
  rw [integral_sub a b,first_marginal hj _ p,second_marginal hj _ q,
    U.mean,V.mean,sub_zero]

lemma stationary_test (hj : Sync U V J) {n : ℕ} (u : Fin n → Vec k) (h ζ : Fin n → ℝ) :
    Integrable (test U V u h ζ) J ∧ (∫ z, test U V u h ζ z ∂J) = 0 := by
  have := U.gibbs.1
  have := prob_of_coupled hj.1
  let f := fun i z => ζ i ^ 2 * (W U V (u i) z * drive U V (u i) (h i) z)
  have w (i) : Integrable (f i) J ∧ (∫ z, f i z ∂J) = 0 := by
    have a := (controlled_obs U.A V.A U.smooth V.smooth U.gibbs V.gibbs
      (u i) (u i)).integrable hj.1
    have b := (delta_L2 U.A V.A U.smooth V.smooth U.gibbs V.gibbs hj.1
      (u i)).integrable (by norm_num)
    have eq : f i = fun z => ζ i ^ 2 * (obs U.K V.K U.A V.A (u i) (u i) z -
        W U V (u i) z * h i) := by
      funext z
      simp only [f,drive,mul_sub,obs,W]
    rw [eq]
    refine ⟨(a.sub (b.mul_const _)).const_mul _,?_⟩
    rw [integral_const_mul,integral_sub a (b.mul_const _),hj.2,integral_mul_const,
      mean_zero hj.1,zero_mul,sub_zero,mul_zero]
  unfold test
  refine ⟨integrable_finsetSum _ (fun i _ => (w i).1),?_⟩
  rw [integral_finsetSum _ (fun i _ => (w i).1)]
  exact Finset.sum_eq_zero fun i _ => (w i).2

variable {C : ℝ} {u : Vec k}

lemma Law.second (bl : BrascampLieb) (hc : 0 ≤ C) (h : U.dual C u) :
    (∫ z, ⟪U.A u,z⟫^2 ∂U.P) ≤ C := by
  have := U.gibbs.1
  let f := innerSL ℝ (U.A u)
  have t := bl _ _ U.smooth _ U.gibbs f f.contDiff (coord_L2 U.smooth U.gibbs (U.A u))
    (fun _ => C) (integrable_const _) (by intro z v; rw [f.fderiv]; exact h z v) (fun _ => hc)
  simpa only [f,innerSL_apply_apply,U.mean,sub_zero,integral_const,probReal_univ,one_smul] using t

def quartic (C : ℝ) := 48 * exp (C/2)

lemma Law.fourth (bl : BrascampLieb) (hc : 0 ≤ C) (h : U.dual C u) :
    Integrable (fun z => ⟪U.A u,z⟫^4) U.P ∧
    (∫ z, ⟪U.A u,z⟫^4 ∂U.P) ≤ quartic C := by
  let f := innerSL ℝ (U.A u)
  have mg := linear_concentration bl U.smooth U.gibbs f hc h (U.mean u)
  let g := fun (t : ℝ) z => exp (t*f z)
  have gi (t) : Integrable (g t) U.P := mg.integrable_exp_mul t
  have a (t : ℝ) (ht : t^2 = 1) : (∫ z, g t z ∂U.P) ≤ exp (C/2) := by
    simpa only [ProbabilityTheory.mgf,g,ht,mul_one] using! mg.mgf_le t
  let G := fun z => 24 * (g 1 z + g (-1) z)
  have bound (z) : ⟪U.A u,z⟫^4 ≤ G z := by
    have p : |f z|^4 / 24 ≤ exp |f z| := by
      simpa [Nat.factorial] using pow_div_factorial_le_exp _ (abs_nonneg (f z)) 4
    rw [Even.pow_abs (by decide : Even 4)] at p
    change (f z)^4 ≤ _
    unfold G g
    rw [one_mul,neg_one_mul]
    rcases le_total 0 (f z) with e|e
    · rw [abs_of_nonneg e] at p; linarith [exp_pos (-f z)]
    rw [abs_of_nonpos e] at p; linarith [exp_pos (f z)]
  have iG : Integrable G U.P := ((gi _).add (gi _)).const_mul _
  have hi := iG.mono_nonneg (f := fun z => ⟪U.A u,z⟫^4) (by fun_prop)
    (.of_forall fun _ => by positivity) (.of_forall bound)
  refine ⟨hi,(integral_mono hi iG bound).trans ?_⟩
  unfold G quartic
  rw [integral_const_mul,integral_add (gi _) (gi _)]
  linarith [a 1 (by norm_num),a (-1) (by norm_num)]

end Orient.Vib.Cpl
