import SunHu.DefEntropy
import Mathlib.InformationTheory.Coding.Kraft

/-! Prefix coding and the continuous, unordered fixed-coordinate integral
in §5.3. Three codebooks are allowed, one for the occupied cells, one
after the fixed coordinates are known, one after sampling the reference.
Summing the masses directly avoids any regularity of entropy as a
function of the fixed coordinates. -/
open MeasureTheory Real Finset
open scoped Classical
noncomputable section
namespace SunHu.Defect

structure Code (ι : Type*) where
  word : ι → List Bool
  inj : Function.Injective word
  free : InformationTheory.IsPrefixFree (Set.range word)

namespace Code
variable {ι : Type*} (c : Code ι)
def price (i : ι) := ((c.word i).length:ℝ)*log 2
theorem price_nonneg (i) : 0 ≤ c.price i :=
  mul_nonneg (by positivity) (log_nonneg (by norm_num))

theorem price_eq (i) : exp (-c.price i) = (1/(2:ℝ))^(c.word i).length := by
  rw [price,exp_neg,exp_nat_mul,exp_log (by norm_num : (0:ℝ) < 2),one_div,inv_pow]

variable [Fintype ι]
theorem kraft : ∑ i, exp (-c.price i) ≤ 1 := by
  have e : (↑(univ.image c.word) : Set (List Bool)) = Set.range c.word := by simp
  have p := c.free
  rw [←e] at p
  have h := p.finsetSum_one_div_card_pow_length_le_one
  rw [sum_image c.inj.injOn] at h
  simpa only [c.price_eq,Fintype.card_bool,Nat.cast_ofNat] using h

theorem aggregate {f : ι → ℝ} {M : ℝ} (h : ∀ i, f i ≤ exp (M-c.price i)) :
    (∑ i, f i) ≤ exp M := by
  apply (sum_le_sum (fun i _ => h i)).trans
  simp_rw [sub_eq_add_neg,exp_add,←mul_sum]
  exact mul_le_of_le_one_right (exp_pos _).le c.kraft

end Code

/-- First summation over the occupied cells. The finite mass available
to their unordered coordinates may depend on the occupancy pattern. -/
structure Domain (L X : Type*) [Fintype L] [MeasurableSpace X] where
  code : Code L
  volume : L → Measure X
  [finite : ∀ l, IsFiniteMeasure (volume l)]
  fee : L → ℝ
  allowance : ∀ l, (volume l).real Set.univ ≤ exp (fee l)

attribute [instance] Domain.finite

namespace Domain
variable {L X : Type*} [Fintype L] [MeasurableSpace X] (d : Domain L X)

def price (l : L) := d.code.price l + d.fee l

theorem aggregate {f : L → X → ℝ} {M : ℝ} (pos : ∀ l x, 0 ≤ f l x)
    (h : ∀ l, ∀ᵐ x ∂d.volume l, f l x ≤ exp (M-d.price l)) :
    (∑ l, ∫ x, f l x ∂d.volume l) ≤ exp M := by
  apply d.code.aggregate
  intro l
  apply (integral_mono_of_nonneg (ae_of_all _ (pos l)) (integrable_const _) (h l)).trans
  rw [integral_const,smul_eq_mul]
  apply (mul_le_mul_of_nonneg_right (d.allowance l) (exp_pos _).le).trans
  rw [←exp_add,price]
  exact le_of_eq (by ring_nf)

end Domain

/-- A single terminal branch, with the finite bit sum represented by
Slice and the constant chemical-potential term kept separate. -/
structure Page where
  Ω : Type
  [space : MeasurableSpace Ω]
  ι : Type
  [finiteBits : Fintype ι]
  volume : Measure Ω
  [finite : IsFiniteMeasure volume]
  free : Slice Ω ι
  particles : ℕ

attribute [instance] Page.space Page.finiteBits Page.finite

def Page.mass (β μ : ℝ) (a : Page) :=
  exp (β*μ*a.particles) * a.free.Z a.volume

theorem Page.mass_nn (β μ : ℝ) (a : Page) :
    0 ≤ a.mass β μ := mul_nonneg (exp_pos _).le (a.free.Z_nonneg _)

theorem Page.log_mass (β μ : ℝ) (a : Page) (h : 0 < a.mass β μ) :
    0 < a.free.Z a.volume ∧
    log (a.mass β μ) = β*μ*a.particles + log (a.free.Z a.volume) := by
  have p : 0 < a.free.Z a.volume :=
    pos_of_mul_pos_right h (exp_pos _).le
  exact ⟨p,by rw [Page.mass,log_mul (exp_pos _).ne' p.ne',log_exp]⟩

/-- The old mass is measured before the independent chart realization
is drawn. The partition identity allows its verification separately for
each conditional chart used for that realization. -/
structure Book (β μ : ℝ) where
  label : Type
  [lab : Fintype label]
  X : Type
  [sx : MeasurableSpace X]
  I : Type
  [fi : Fintype I]
  Y : Type
  [sy : MeasurableSpace Y]
  J : Type
  [fj : Fintype J]
  domain : Domain label X
  first : label → X → Code I
  sample : label → X → I → Measure Y
  [prob : ∀ l x i, IsProbabilityMeasure (sample l x i)]
  last : label → X → I → Y → Code J
  page : label → X → I → Y → J → Page
  old : label → X → I → ℝ
  split : ∀ l x i, ∀ᵐ y ∂sample l x i,
      old l x i = ∑ j, (page l x i y j).mass β μ

attribute [instance] Book.lab Book.sx Book.fi Book.sy Book.fj Book.prob
namespace Book
variable {β μ : ℝ} (b : Book β μ)
def mass := ∑ l, ∫ x, ∑ i, b.old l x i ∂b.domain.volume l

def price (l : b.label) (x : b.X) (i : b.I) (y : b.Y) (j : b.J) :=
  b.domain.price l + (b.first l x).price i + (b.last l x i y).price j

theorem old_nn (l : b.label) (x : b.X) (i : b.I) : 0 ≤ b.old l x i := by
  obtain ⟨_,h⟩ := (b.split l x i).exists
  rw [h]
  exact sum_nonneg fun _ _ => Page.mass_nn _ _ _

theorem nonnegative : 0 ≤ b.mass :=
  sum_nonneg fun _ _ => integral_nonneg fun _ => sum_nonneg fun _ _ => b.old_nn _ _ _

theorem aggregate {M : ℝ}
    (bound : ∀ l, ∀ᵐ x ∂b.domain.volume l, ∀ i, ∀ᵐ y ∂b.sample l x i, ∀ j,
      0 < (b.page l x i y j).mass β μ →
      log ((b.page l x i y j).mass β μ) + b.price l x i y j ≤ M) :
    b.mass ≤ exp M := by
  apply b.domain.aggregate (fun l x => sum_nonneg fun i _ => b.old_nn l x i)
  intro l
  filter_upwards [bound l] with x hx
  apply (b.first l x).aggregate
  intro i
  obtain ⟨y,h,e⟩ := ((b.split l x i).and (hx i)).exists
  rw [h]
  apply (b.last l x i y).aggregate
  intro j
  rcases (b.page l x i y j).mass_nn β μ |>.eq_or_lt with z|p
  · exact z.ge.trans (exp_pos _).le
  rw [←log_le_iff_le_exp p]
  specialize e j p
  unfold price at e
  linarith

end Book
end SunHu.Defect
