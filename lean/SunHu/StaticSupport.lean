import SunHu.StaticScale

/-! Uniform coercivity for compressed free squares, with a reserve
of at least half the rescaled ground excess. -/
open LJ LJ.Low LJ.LowStatement Filter Topology Real Finset
open scoped Classical
noncomputable section
namespace SunHu.Thermal

/-- The sharp-pair input from the companion project. All estimates in
this file are uniform in the choice of the spacing in the indicated range. -/
structure Pairs (p : Powers) where
  ground : SPair p.m p.n p.a
  zero : ground.K.k 0 = 0
  gap : ℝ
  positive : 0 < gap
  cfg : ∀ X : Finset Plane, IsCfg ground gap X (EF p.m p.n X - X.card * p.e)
  compressed : ∀ t : ℝ, 1 < t → SPair p.m p.n (p.ell t)

variable {p : Powers} {t T s ε : ℝ} {k : ℕ} (A : Pairs p)

theorem Pairs.nonneg (A : Pairs p) {x : Fin k → Plane} (i : Function.Injective x) :
    p.e*k ≤ Gen.energy p.m p.n x := by
  have h := (A.cfg (im x)).nonneg
  rw [EF_im p.n_gt p.hm i,card_im i,Fintype.card_fin] at h
  linarith

theorem U_nn (A : Pairs p) (h : 0 < t) {x : Fin k → Plane} (i : Function.Injective x) :
    0 ≤ U p t x := sub_nonneg.mpr (A.nonneg (dilate_inj (inv_pos.mpr (sp p h)) i))

theorem split_work (p : Powers) (h : 0 < t) (b : 1 < T) (x : Fin k → Plane) :
    Gen.energy p.m p.n x - p.chem t*k =
      coeff p t T * (Gen.energy p.m p.n (dilate (stretch p T/stretch p t) x) -
        p.chem T*k) + left p t T * U p t x := by
  have m := energy_split p h b (dilate (stretch p t)⁻¹ x)
  rw [dilate_cancel (sp p h),dilate_mul,←div_eq_mul_inv] at m
  rw [m,Powers.chem,Powers.chem,lat_split p h b,g_split p h b,U]
  ring

def H (p : Powers) (t : ℝ) := p.g t*rho p t

include A
theorem reserve (h : 1 < t) (e : 0 < ε) :
    ∀ᶠ L : ℝ in atTop, ∀ (k : ℕ) (x : Fin k → Plane),
      Function.Injective x → (∀ i, x i ∈ squareBox L) →
      U p t x/2 ≤ Gen.energy p.m p.n x - p.chem t*k + (H p t + ε)*L^2 := by
  let r := t^2
  have b : 1 < r := one_lt_pow₀ h two_ne_zero
  have v := zero_lt_one.trans h
  have u := zero_lt_one.trans b
  let d := stretch p r/stretch p t
  have dp : 0 < d := div_pos (sp p u) (sp p v)
  have f := cp p h b
  let w := ε/(coeff p t r*d^2)
  have wp : 0 < w := by unfold w; positivity
  have s := support (A.compressed r b) (p.ell_pos u) wp
  filter_upwards [(tendsto_id.const_mul_atTop dp).eventually s] with L m k x i inside
  have y := m (dilate_inj dp i) (dilate_inside dp inside)
  change _ - _*(d*L)^2 ≤ _ at y
  rw [p.lat_eq u,cst u,Fintype.card_fin,HF_energy p.n_gt p.hm] at y
  have z := mul_le_mul_of_nonneg_left y f.le
  rw [split_work p v b x,H,g_split p v b,←rho_scale p v u]
  have a : coeff p t r*d^2*w = ε := mul_div_cancel₀ _ (by positivity)
  have l : 1/2 ≤ left p t r := positive_share p h le_rfl
  change U p t x/2 ≤ coeff p t r *
    (Gen.energy p.m p.n (dilate d x)-p.chem r*k) +
    left p t r * U p t x + (coeff p t r*p.g r*(rho p r*d^2)+ε)*L^2
  unfold Powers.chem rho
  linarith [mul_le_mul_of_nonneg_right l (U_nn A v i),congrArg (· * L^2) a]

theorem lower_comparison (b : 1 < T) (g : T ≤ t)
    {x : Fin k → Plane} (i : Function.Injective x) :
    Gen.energy p.m p.n (dilate (stretch p t/stretch p T) x) - k*p.lat t ≤
      coeff p t T * (Gen.energy p.m p.n x-k*p.lat T) := by
  have v := zero_lt_one.trans b
  have h := v.trans_le g
  have a := energy_split p h b (dilate (stretch p T)⁻¹ x)
  rw [dilate_cancel (sp p v),dilate_mul,←div_eq_mul_inv] at a
  have z := mul_nonpos_of_nonpos_of_nonneg (negative_share p b g) (U_nn A v i)
  rw [a,lat_split p h b]
  unfold U at z
  linarith

end SunHu.Thermal
