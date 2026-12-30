import LJLow.CrExterior
import LJLow.CrMean

/-! # Proposition 11.3. Exponential integrability and the Gibbs average -/

open MeasureTheory Set Filter Topology
namespace LJ.Low.Index
open LJ LowStatement SPair

variable {m n ℓ β γ : ℝ} {S : Finset Site} {G : Ker}
local notation "U" => (frozenEnergy m n ℓ S (ι := Fin S.card))
local notation "D" => (confs (voronoiUnion ℓ S) S.card)
local notation "w" => (fun x : Mob S.card => Real.exp (-β * U x))
local notation "avg" => (mean β (voronoiUnion ℓ S) U)

lemma delta_eq (P : SPair m n ℓ) (x : Mob S.card) :
    P.dB S x = U x - crystalEnergy m n ℓ S := by
  unfold SPair.dB; rw [Fintype.card_fin,sub_self,mul_zero,sub_zero]; rfl

theorem exterior_bounds (P : SPair m n ℓ) (hn : 2 < n) (hm : n < m) (hl : 0 < ℓ)
    (hg : P.K.Minorant G γ) (Q : Finset Plane) (β : ℝ) :
    ∀ᵐ x ∂volume.restrict D, exterior P G Q β S x ∈ Icc 0 (2 * (U x - crystalEnergy m n ℓ S)) := by
  filter_upwards [ae_restrict_of_ae (ae_tags hl S S.card)] with x hi
  rw [exterior_eq P G Q β x hi,← delta_eq P]
  exact ⟨energy_nonneg _ _ _ _,(energy_mono P hn hm hl hi hg (subset_univ _)).trans
    (energy_total P hn hm hl hi hg).2⟩

theorem exterior_integrable (P : SPair m n ℓ) (E : FrozenLaw m n ℓ β S S.card)
    (hg : P.K.Minorant G γ) (Q : Finset Plane) :
    let f := exterior P G Q β S (N := S.card)
    IntegrableOn (fun x => f x * w x) D ∧
    IntegrableOn (fun x => Real.exp (β/4 * f x) * w x) D := by
  let f := exterior P G Q β S (N := S.card)
  have hu := E.ens.mU
  have hf : Measurable f := exterior_measurable _ _ _ _ _
  have h1 := exterior_bounds P E.hn E.hm E.hl hg Q β (S := S)
  have hb := E.hb
  have hw : Measurable w := (measurable_const.mul hu).exp
  constructor
  · have hd : IntegrableOn (fun x => (U x - crystalEnergy m n ℓ S) * w x) D :=
      by simpa only [pow_one] using E.ens.integrable_pow E.hb 1
    refine (hd.const_mul 2).mono' (hf.mul hw).aestronglyMeasurable ?_
    filter_upwards [h1] with x hx
    rw [Real.norm_of_nonneg (mul_nonneg hx.1 (Real.exp_pos _).le),← mul_assoc]
    exact mul_le_mul_of_nonneg_right hx.2 (Real.exp_pos _).le
  · refine ((E.ens.integrable_exp (half_pos hb).le).const_mul
      (Real.exp (-(β/2)*crystalEnergy m n ℓ S))).mono'
      (((measurable_const.mul hf).exp).mul hw).aestronglyMeasurable ?_
    filter_upwards [h1] with x hx
    rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le),
      ← Real.exp_add,← Real.exp_add,Real.exp_le_exp]
    linarith only [mul_le_mul_of_nonneg_left hx.2 hb.le]

/-- Jensen's inequality at the mean, applied to the nonlocal energy of
the random region. In particular a zero integral due to nonintegrability
cannot silently satisfy the exponential bound. -/
theorem exterior_jensen (P : SPair m n ℓ) (E : FrozenLaw m n ℓ β S S.card)
    (hg : P.K.Minorant G γ) (Q : Finset Plane) {a : ℝ}
    (h : avg (fun x => Real.exp (β/4 * exterior P G Q β S x)) ≤ Real.exp a) :
    β * avg (exterior P G Q β S) ≤ 4 * a := by
  let f := exterior P G Q β S (N := S.card)
  let b := β/4 * avg f
  have hz := E.ens.integral_pos E.hb.le
  obtain ⟨h1,h2⟩ := exterior_integrable P E hg Q
  have hw := E.ens.integrable_exp E.hb.le
  have h3 := integral_mono (((h1.const_mul (β/4)).add (hw.const_mul (1-b))).const_mul (Real.exp b))
    h2 (fun x => by
      have h4 := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (β/4 * f x - b)) (Real.exp_pos b).le
      rw [← Real.exp_add,add_sub_cancel] at h4
      have h5 := mul_le_mul_of_nonneg_right h4 (Real.exp_pos (-β*U x)).le
      change Real.exp b * (β/4 * (f x * w x) + (1-b) * w x) ≤ Real.exp (β/4 * f x) * w x
      linarith only [h5])
  simp only [Pi.add_apply] at h3
  rw [integral_const_mul,integral_add (h1.const_mul _) (hw.const_mul _),integral_const_mul,
    integral_const_mul] at h3
  have he : Real.exp b ≤ Real.exp a := by
    refine le_trans ?_ ((div_le_div_of_nonneg_right h3 hz.le).trans h)
    rw [mul_div_assoc,add_div,mul_div_assoc,mul_div_cancel_right₀ _ hz.ne']
    change Real.exp b ≤ Real.exp b * (b + (1 - b))
    linarith
  have hh := Real.exp_le_exp.mp he
  change β * avg f ≤ _
  unfold b at hh
  linarith

end LJ.Low.Index
