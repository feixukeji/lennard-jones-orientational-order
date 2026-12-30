import Order.CompareLayer
import Order.MeanTranslation
import Order.DeepCount

noncomputable section
open LJ Real Finset MeasureTheory
open scoped Classical
namespace Orient.Vib.Pinned.Net
open Concrete FinVol Cpl

def torusPatch {L : ℕ} (i : Vib.Sites L) (z : Vec (Mod.dim L)) :=
  relative i ((Mod.pack L).symm z)

lemma torus_zero {L : ℕ} (i : Vib.Sites L) (z : Vec (Mod.dim L)) :
    torusPatch i z 0 = 0 := by
  rw [torusPatch,relative,at_zero,sub_self]

lemma torus_smooth {L : ℕ} (i : Vib.Sites L) (v : Lattice) :
    ContDiff ℝ 6 (fun z => torusPatch i z v) :=
  (relative_smooth i v).comp (Mod.pack L).symm.contDiff

lemma law_estimate {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    {f V : Ω → ℝ} {M D W : ℝ} (hw : 0 ≤ W) (hd : 0 ≤ D)
    (price : Budget μ V M) (cont : AEStronglyMeasurable f μ)
    (bound : ∀ z, |f z| ≤ W*D*V z) :
    Integrable f μ ∧ |∫ z, f z ∂μ| ≤ W*D*M := by
  have h := price.mul (mul_nonneg hw hd)
  have dom (z) : ‖f z‖ ≤ W*D*V z := by rw [Real.norm_eq_abs]; exact bound _
  have int := h.1.mono' cont (.of_forall dom)
  rw [← Real.norm_eq_abs]
  exact ⟨int,(norm_integral_le_integral_norm _).trans
    ((integral_mono int.norm h.1 dom).trans h.2)⟩

lemma law_transfer {d e : ℕ} {P : Measure (Vec d)} {Q : Measure (Vec e)} {J : Plan d e}
    {f V : Vec d → ℝ} {h U : Vec e → ℝ} {g : Sample d e → ℝ}
    {D M W : ℝ} (hd : 0 ≤ D) (hm : 1 ≤ M) (hw : 0 ≤ W) (hj : Coupled P Q J)
    (hf : Integrable f P) (hh : Integrable h Q) (hg : Integrable g J) (gn : ∀ z, 0 ≤ g z)
    (left : Budget P V M) (right : Budget Q U M)
    (bound : ∀ z, |f z.1-h z.2| ≤ W*(D*(V z.1+U z.2)+g z)) :
    |(∫ x, f x ∂P) - ∫ y, h y ∂Q| ≤ 2*W*M*(D + ∫ z, g z ∂J) := by
  have gap : Budget J g (∫ z, g z ∂J) := ⟨hg,le_rfl⟩
  have pay := ((((Budget.marginals hj left right).mul hd).add gap).mul hw)
  have l : Integrable (fun z : Sample d e => f z.1) J :=
    (Couple.fst_mp hj).integrable_comp_of_integrable hf
  have r : Integrable (fun z : Sample d e => h z.2) J :=
    (Couple.snd_mp hj).integrable_comp_of_integrable hh
  rw [← first_marginal hj _ hf,← second_marginal hj _ hh,← integral_sub l r,← Real.norm_eq_abs]
  refine (norm_integral_le_integral_norm _).trans
    ((integral_mono (l.sub r).norm pay.1 (fun z => (Real.norm_eq_abs _).trans_le
      (bound z))).trans (pay.2.trans ?_))
  have nn : 0 ≤ ∫ z, g z ∂J := integral_nonneg gn
  linarith only [le_mul_of_one_le_left (mul_nonneg hw nn) hm,mul_nonneg hw nn]

lemma two_prices {x y W M D H : ℝ} (hw : 0 ≤ W) (hm : 1 ≤ M) (hd : 0 ≤ D) (ht : 1 ≤ H)
    (hx : |x| ≤ W*√D*M) (hy : |y| ≤ W*√D*M) :
    |x-y| ≤ 2*W*M*(D+H) := by
  have size : √D ≤ D+H := by linarith only [sq_nonneg (√D-1/2),sq_sqrt hd,ht]
  refine (abs_sub _ _).trans ((add_le_add hx hy).trans ?_)
  linarith only [mul_le_mul_of_nonneg_left size (mul_nonneg hw (zero_le_one.trans hm))]

lemma project_mean {Ω ι : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    {f : Ω → Patch → ℝ} {W H : ℝ} (N : ℕ)
    (linear : ∀ z, ∃ L : Patch →ₗ[ℝ] ℝ, ∀ h : Patch, h 0 = 0 → f z h = L h)
    (integral : ∀ h : Patch, h 0 = 0 → Integrable (fun z => f z h) μ)
    (size : ∀ h : Patch, h 0 = 0 → (∀ v, hex v ≤ N → ‖h v‖ ≤ H) →
      |∫ z, f z h ∂μ| ≤ W*H)
    (I : Finset ι) (F : ι → Patch) (zero : ∀ i, F i 0 = 0) (a : ℝ)
    (err : ∀ v, hex v ≤ N → ‖(∑ i ∈ I, F i v)-a • pt v‖ ≤ H) :
    |(∑ i ∈ I, ∫ z, f z (F i) ∂μ) - a*(∫ z, f z pt ∂μ)| ≤ W*H := by
  let X : Patch := (∑ i ∈ I, F i) - a • pt
  have at0 : pt 0 = 0 := triPoint_zero _
  have hx : X 0 = 0 := by simp [X,Finset.sum_apply,zero,at0]
  have eq (z) : f z X = (∑ i ∈ I, f z (F i)) - a*f z pt := by
    obtain ⟨L,lin⟩ := linear z
    simp only [lin _ hx,lin _ at0,lin _ (zero _),X,map_sub,map_sum,map_smul,smul_eq_mul]
  have goal := size X hx (fun v hv => by
    simpa only [X,Pi.sub_apply,Finset.sum_apply,Pi.smul_apply] using err v hv)
  have int := fun i (_ : i ∈ I) => integral (F i) (zero i)
  simp_rw [eq] at goal
  rw [integral_sub (integrable_finsetSum I int) ((integral pt at0).const_mul _),
    integral_finsetSum I int,integral_const_mul] at goal
  exact goal

end Orient.Vib.Pinned.Net
