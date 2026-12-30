import LJLow.CrDensity

/-!
# Lemma 11.1. Integration by parts with the actual Boltzmann density

Only a line derivative on the support of the corresponding component is
needed. In particular the other particles may collide or meet a wall.
-/

open MeasureTheory Set Filter Topology
open scoped ContDiff
namespace LJ.Low
open LJ LowStatement

private lemma indicator_ibp {N : ℕ} {D : Set (Mob N)} (hD : MeasurableSet D)
    (f f' g g' : Mob N → ℝ) (v : Mob N)
    (hf : ∀ x, HasLineDerivAt ℝ f (f' x) x v)
    (hg : ∀ x ∈ tsupport f, HasLineDerivAt ℝ (D.indicator g) (D.indicator g' x) x v)
    (h1 : IntegrableOn (fun x => f' x * g x) D)
    (h2 : IntegrableOn (fun x => f x * g' x) D)
    (h3 : IntegrableOn (fun x => f x * g x) D) :
    ∫ x in D, f x * g' x = -∫ x in D, f' x * g x := by
  have he (a b : Mob N → ℝ) : (fun x => (ContinuousLinearMap.mul ℝ ℝ) (a x) (D.indicator b x)) =
      D.indicator (fun x => a x * b x) := by
    funext x; exact (indicator_mul_right D a b).symm
  have hu := integral_bilinear_hasLineDerivAt_right_eq_neg_left_of_integrable
    (μ := volume) (B := ContinuousLinearMap.mul ℝ ℝ) (f := f) (f' := f')
    (g := D.indicator g) (g' := D.indicator g') (v := v)
    (by rw [he]; exact (integrable_indicator_iff hD).mpr h1)
    (by rw [he]; exact (integrable_indicator_iff hD).mpr h2)
    (by rw [he]; exact (integrable_indicator_iff hD).mpr h3) (fun x _ => hf x) hg
  rwa [he, he, integral_indicator hD, integral_indicator hD] at hu

namespace FrozenLaw

variable {N : ℕ} {m n ℓ β : ℝ} {S : Finset Site} {F : Mob N → Mob N}
    (E : FrozenLaw m n ℓ β S N)
include E
local notation "U" => (frozenEnergy m n ℓ S (ι := Fin N))
local notation "H" => (softEnergy m n ℓ S (N := N))
local notation "D" => (confs (voronoiUnion ℓ S) N)
local notation "w" => (fun x : Mob N => Real.exp (-β * U x))

lemma weight_int {f : Mob N → ℝ} (hf : Continuous f) :
    IntegrableOn (fun x => f x * w x) D := bounded_integrable E.hl (E.ens.integrable_exp E.hb.le) hf

/-- The test g may itself be singular. L represents only the derivatives
along the active directions of the field. -/
theorem ibp (hF : SmoothField ℓ S F) {g : Mob N → ℝ} {L : Mob N → Mob N →L[ℝ] ℝ}
    (hL : Continuous L) (hg : IntegrableOn (fun x => g x * w x) D)
    (h : ∀ j : Coord N, ∀ x ∈ tsupport (fun y => entry j (F y)), x ∈ D →
      HasLineDerivAt ℝ g (L x (dirVec j)) x (dirVec j)) :
    mean β (voronoiUnion ℓ S) U (fun x => crA β H F x * g x) =
      mean β (voronoiUnion ℓ S) U (fun x => L x (F x)) := by
  let f := fun j : Coord N => fun x => entry j (F x)
  let df := fun j : Coord N => fun x => entry j (fderiv ℝ F x (dirVec j))
  let q := fun j : Coord N => fun x => fderiv ℝ H x (dirVec j)
  let a := fun j : Coord N => fun x => L x (dirVec j)
  have hf : ∀ j, Continuous (f j) := fun j => (entry j).continuous.comp hF.smooth.continuous
  have hd : ∀ j, Continuous (df j) := fun j => (entry j).continuous.comp
    ((hF.smooth.continuous_fderiv (by simp)).clm_apply continuous_const)
  have hq : ∀ j, Continuous (q j) := fun _ => (E.smooth.continuous_fderiv (by simp)).clm_apply continuous_const
  have ha : ∀ j, Continuous (a j) := fun _ => hL.clm_apply continuous_const
  let b := fun j : Coord N => fun x => (a j x - β * q j x * g x) * w x
  have hb : ∀ j, IntegrableOn (b j) D := by
    intro j
    refine ((E.weight_int (ha j)).sub (bounded_integrable E.hl hg (continuous_const.mul (hq j))
      (f := fun x => β * q j x))).congr ?_
    exact .of_forall fun x => by simp only [Pi.sub_apply, b]; ring
  have ih1 := fun j => bounded_integrable E.hl hg (hd j)
  have ih2 := fun j => bounded_integrable E.hl (hb j) (hf j)
  have eq : ∀ j, ∫ x in D, f j x * b j x = -∫ x in D, df j x * (g x * w x) := by
    intro j
    refine indicator_ibp E.ens.measBox (f j) (df j) _ (b j) (dirVec j) ?_ ?_
      (ih1 j) (ih2 j) (bounded_integrable E.hl hg (hf j))
    · intro x
      exact ((entry j).hasFDerivAt.comp x (hF.smooth.differentiable (by simp) x).hasFDerivAt).hasLineDerivAt _
    · intro x hx
      have ht := E.test_line hF j hx (h j x hx)
      have he : (D).indicator (b j) x =
          (D).indicator (fun y => (L x (dirVec j) - β * fderiv ℝ H y (dirVec j) * g y) * w y) x := by
        by_cases hD : x ∈ D <;> simp [hD,b,a,q]
      rw [he]
      exact ht
  have hsum : (∫ x in D, ∑ j : Coord N, (f j x * b j x + df j x * (g x * w x))) = 0 := by
    rw [integral_finsetSum (f := fun j x => f j x * b j x + df j x * (g x * w x)) _ (fun j _ => (ih2 j).add (ih1 j))]
    exact Finset.sum_eq_zero fun j _ => by rw [integral_add (ih2 j) (ih1 j), eq j, neg_add_cancel]
  have he : (fun x => ∑ j : Coord N, (f j x * b j x + df j x * (g x * w x))) =
      fun x => (L x (F x) * w x) - (crA β H F x * g x) * w x := by
    funext x
    rw [crA, divg_eq, ← lin_dirVec (F x) (L x), ← lin_dirVec (F x) (fderiv ℝ H x)]
    change _ = _ - (β * _ - ∑ j, df j x) * g x * w x
    rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.sum_mul, Finset.sum_mul, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ => by unfold b a q f; ring
  have hi : IntegrableOn (fun x => (crA β H F x * g x) * w x) D := by
    simpa only [mul_assoc] using bounded_integrable E.hl hg (crA_smooth β E.smooth hF.smooth).continuous
  rw [he, integral_sub (E.weight_int (hL.clm_apply hF.smooth.continuous)) hi, sub_eq_zero] at hsum
  unfold mean
  rw [hsum]

end FrozenLaw
end LJ.Low
