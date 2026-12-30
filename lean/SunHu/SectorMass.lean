import SunHu.ScaleTail

/-! Estimates on unordered integrals with explicit particle-number
sectors. A common error in density is multiplied just once by the
mass of the reference process. -/
open LJ LJ.Local SunHu.Unordered SunHu.Spec MeasureTheory
open scoped ENNReal Classical
noncomputable section
namespace SunHu.Period

abbrev Density := ∀ k : ℕ, (Fin k → Plane) → ℝ≥0∞
def mass (D : Window) (f : Density) :=
  ∑' k : ℕ, (k.factorial : ℝ≥0∞)⁻¹ * ∫⁻ x in region D.carrier k, f k x
def restrict (f : Density) (Y : Config) (A : Set Config) : Density :=
  fun k x => f k x * A.indicator 1 (Y.add x)
def size (D : Window) := mass D (fun _ _ => 1)

variable {D : Window} {f g : Density} {a : ℝ≥0∞}

theorem size_ne (D : Window) : size D ≠ ⊤ := by
  have v : volume D.carrier ≠ ⊤ := ne_top_of_le_ne_top
    (measure_closedBall_lt_top.ne) (measure_mono D.bounded)
  simpa only [size,mass,region,setLIntegral_one,volume_pi_pi,Finset.prod_const,
    Finset.card_univ,Fintype.card_fin,one_mul] using series_bound (K:=1) v ENNReal.one_ne_top

theorem mass_empty (D : Window) {f : Density} (h : ∀ x, f 0 x = 1) : 1 ≤ mass D f := by
  unfold mass
  apply le_trans _ (ENNReal.le_tsum 0)
  simp [h,region,volume_pi_pi]

theorem size_pos (D : Window) : 1 ≤ size D := mass_empty D (fun _ => rfl)

def Sectorwise (D : Window) (q : ∀ k : ℕ, (Fin k → Plane) → Prop) :=
  ∀ k : ℕ, ∀ x : Fin k → Plane, Function.Injective x → (∀ i, x i ∈ D.carrier) → q k x

theorem mass_mono (h : Sectorwise D (fun k x => f k x ≤ g k x)) :
    mass D f ≤ mass D g := by
  refine ENNReal.tsum_le_tsum fun k => mul_le_mul_right ?_ _
  refine lintegral_mono_ae ?_
  rw [ae_restrict_iff' (region_meas D.borel k)]
  filter_upwards [Local.ae_injective k] with x hx hx'
  exact h _ _ hx (fun i => hx' i (Set.mem_univ _))

theorem mass_congr (h : Sectorwise D (fun k x => f k x = g k x)) : mass D f = mass D g :=
  le_antisymm (mass_mono fun k x i t => (h k x i t).le)
    (mass_mono fun k x i t => (h k x i t).ge)

theorem mass_const_mul (D : Window) (f : Density) (h : a ≠ ⊤) :
    mass D (fun k x => a*f k x) = a * mass D f := by
  unfold mass
  rw [←ENNReal.tsum_mul_left]
  apply tsum_congr
  intro k
  rw [lintegral_const_mul' _ _ h,mul_left_comm]

theorem mass_mul_const (D : Window) (f : Density) (h : a ≠ ⊤) :
    mass D (fun k x => f k x*a) = mass D f * a := by
  rw [mul_comm _ a,←mass_const_mul D f h]
  exact mass_congr fun _ _ _ _ => mul_comm _ _

theorem mass_add (D : Window) (f g : Density) (m : ∀ k, Measurable (g k)) :
    mass D (fun k x => f k x+g k x) = mass D f + mass D g := by
  unfold mass
  rw [←ENNReal.tsum_add]
  apply tsum_congr
  intro k
  rw [lintegral_add_right _ (m k),mul_add]

theorem mass_error (h : Sectorwise D (fun k x => f k x ≤ g k x+a)) (ha : a ≠ ⊤) :
    mass D f ≤ mass D g + a * size D := by
  apply (mass_mono h).trans
  have eq := mass_const_mul D (fun _ _ => 1) ha
  simp only [mul_one] at eq
  rw [mass_add D g (fun _ _ => a) (fun _ => measurable_const),eq]
  exact le_rfl

theorem restrict_error (Y : Config) (A : Set Config)
    (h : Sectorwise D (fun k x => f k x ≤ g k x+a)) (ha : a ≠ ⊤) :
    mass D (restrict f Y A) ≤ mass D (restrict g Y A) + a * size D := by
  apply mass_error _ ha
  intro k x i t
  by_cases e : Y.add x ∈ A
  · simpa only [restrict,Set.indicator_of_mem e,Pi.one_apply,mul_one] using h k x i t
  · simp [restrict,e]




theorem mass_ratio (Y : Config) (A : Set Config)
    (h : Sectorwise D (fun k x => f k x ≤ g k x+a))
    (h' : Sectorwise D (fun k x => g k x ≤ f k x+a))
    (ha : a ≠ ⊤) (pos : 1 ≤ mass D f)
    {q e : ℝ≥0∞} (le : q ≤ 1) (eq : mass D (restrict g Y A) = mass D g*q)
    (bd : a*size D + a*size D ≤ e) :
    mass D (restrict f Y A) ≤ mass D f*q+mass D f*e ∧
    mass D f*q ≤ mass D (restrict f Y A)+mass D f*e := by
  have b : a*size D*q + a*size D ≤ mass D f*e :=
    (add_le_add_left (mul_le_of_le_one_right' le) _).trans
      (bd.trans (le_mul_of_one_le_left' pos))
  constructor
  · apply (restrict_error Y A h ha).trans
    rw [eq]
    apply (add_le_add_left (mul_le_mul_left (mass_error h' ha) q) _).trans
    rw [add_mul,add_assoc]
    exact add_le_add_right b _
  · apply (mul_le_mul_left (mass_error h ha) q).trans
    rw [add_mul,←eq]
    apply (add_le_add_left (restrict_error Y A h' ha) _).trans
    rw [add_assoc,add_comm (a*size D)]
    exact add_le_add_right b _

theorem exp_step {x y b t u : ℝ} (up : 0 ≤ u)
    (h : x-y ≤ u*t) (z : x+t ≤ b) :
    ENNReal.ofReal (Real.exp x) ≤ ENNReal.ofReal (Real.exp y) + ENNReal.ofReal (u*Real.exp b) := by
  rw [←ENNReal.ofReal_add (Real.exp_pos _).le (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  have a := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (y-x)) (Real.exp_pos x).le
  rw [←Real.exp_add,add_sub_cancel] at a
  have i : Real.exp x*t ≤ Real.exp b := by
    apply le_trans _ (Real.exp_le_exp.mpr z)
    rw [Real.exp_add]
    exact mul_le_mul_of_nonneg_left (by linarith [Real.add_one_le_exp t]) (Real.exp_pos _).le
  linarith [mul_le_mul_of_nonneg_left h (Real.exp_pos x).le,
    mul_le_mul_of_nonneg_left i up]

end SunHu.Period

