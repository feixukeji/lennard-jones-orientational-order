import SunHu.DefCost
import SunHu.DefCoding
import SunHu.VibComparison

/-! §5.3. Each terminal branch gets estimates from its continuous
free-coordinate law, test results, geometric record and frozen-bit
comparisons. The total partition function bound is deduced from them. -/
open MeasureTheory Real Filter Finset
open scoped Classical
noncomputable section
namespace SunHu.Defect

/-- Constants are chosen before the inverse temperature or horizon.
The static coercivity constant c controls both Lemma 4.1 and (4.6). -/
structure Bounds where
  g : Geometry
  c : ℝ
  C : ℝ
  K : ℝ
  lam : ℝ
  κ : ℝ
  Z : ℕ
  cp : 0 < c
  Cp : 0 < C
  Kp : 0 < K
  lp : 0 < lam
  kp : 0 < κ

namespace Bounds
variable (b : Bounds)
def c₀ := b.c^2/2/4
def h := gain b.K b.lam b.κ b.c
theorem c₀_pos : 0 < b.c₀ := by unfold c₀; have := b.cp; positivity
theorem hpos : 0 < b.h := gain_pos b.Kp b.lp b.kp b.cp
def overhead := Geometry.factor b.C b.Z
theorem overhead_pos : 0 < b.overhead :=
  (mul_pos zero_lt_two b.Cp).trans_le (Geometry.factor_cost b.Cp _)

structure Ready (β d : ℝ) : Prop where
  large : 1 ≤ β
  absorb : 12*b.C ≤ b.c*β
  test : ∀ R E price debit, β^2 ≤ R → 0 ≤ E → 0 ≤ debit →
    Test b.K b.lam b.κ β R E price debit →
      price+b.h*β ≤ b.c/4*β*E + debit
  gain : ∀ (j : ℕ) (W P I M : ℝ), 0 ≤ W → 1 ≤ P → 0 ≤ I → β ≤ M →
    W ≤ 2*P → (j:ℝ)+1 ≤ 8*(W+I) →
    b.overhead*(1+β/M^2) + Gain.overhead b.overhead β b.g.B*(W+I)
      - b.c^2/2*β*P - b.h*β*I ≤ -Gain.saving b.c₀ d β j

theorem ready : ∃ d : ℝ, 0 < d ∧ ∀ᶠ β : ℝ in atTop, b.Ready β d := by
  have c := b.cp
  obtain ⟨d,hd,stage⟩ := Gain.reserve (show 0 < b.c^2/2 by positivity)
    b.hpos b.overhead_pos (show (0:ℝ)<2 by norm_num) (show (0:ℝ)<8 by norm_num)
    (show 1 ≤ b.g.B by linarith [b.g.growth])
  refine ⟨d,hd,?_⟩
  filter_upwards [stage,per_test b.Kp b.lp b.kp b.cp,eventually_ge_atTop 1,
    eventually_ge_atTop (12*b.C/b.c)] with β h t p a
  exact ⟨p,by linarith [(div_le_iff₀ c).mp a],t,h⟩

end Bounds

/-- Single pressure branch, with (2.11) and the part of (4.7)
used when integrating a fixed record. -/
structure Stage (b : Bounds) (β μ : ℝ) where
  p : Powers
  t : ℝ
  F : ℝ → ℝ
  compressed : 1 < t
  stationary : p.balance β μ F t = 0
  value : |F (p.ell t)| ≤ b.C
  slope : |p.ell t*deriv F (p.ell t)/2| ≤ b.C

variable {b : Bounds} {β μ d : ℝ} {j : ℕ}
def Stage.reference (s : Stage b β μ) (j : ℕ) :=
  (b.g.M β j)^2*(β*(μ-s.p.lat s.t)+s.F (s.p.ell s.t)-log β)

/-- A specimen contains the local data for a single conditional law.
All charges are against the same finite sets. The price of the
additional code and omitted walls is distributed among the usable bands. -/
structure Specimen (s : Stage b β μ) (j : ℕ) (page : Page) (price : ℝ) where
  u : Layout b.g β j b.Z
  E : ℝ
  AF : ℝ
  L : ℝ
  D : ℝ
  Jstar : ℝ
  omitted : ℝ
  error : ℝ
  code : ℝ
  energy : ℕ × u.α → ℝ
  address : ℕ × u.α → ℝ
  debit : ℕ × u.α → ℝ
  area : |AF-(b.g.M β j)^2| ≤ L + b.C*u.k
  static : b.c*L ≤ E - s.p.chem s.t*page.particles + s.p.g s.t*(b.g.M β j)^2
  local_cost : D ≤ L
  selections : b.c*u.V ≤ L
  depth : Jstar ≤ b.C*(u.k+u.cells)
  prefix_cost : price ≤ b.C*(1+u.X+D)+code
  analytic_error : error ≤ b.C*(D + Jstar + 1 + log (b.g.M β j) +
    β/(b.g.M β j)^2) + omitted
  analytic : Integrable (fun x => page.free.ρ page.volume x * (page.free.fibre x).score)
    page.volume → Vib.comparison s.F (s.p.ell s.t) β E page.particles u.k AF
      (page.free.H page.volume) (page.free.scoreMean page.volume) error
  disjoint_energy : ∑ a ∈ u.bands, energy a ≤ L
  allocations : code + omitted ≤ ∑ a ∈ u.bands, address a
  tags : ∀ a ∈ u.bands, 0 ≤ energy a ∧ 0 ≤ debit a ∧
    Test b.K b.lam b.κ β (b.g.R β a.1) (energy a) (address a) (debit a)
  realization : ∀ᵐ x ∂page.volume, ∀ σ, 0 < (page.free.fibre x).weight σ →
    (page.free.fibre x).correction σ ≤ b.C*u.W ∧
    (∑ a ∈ u.bands, debit a) ≤ (page.free.fibre x).charge σ

namespace Specimen
variable {s : Stage b β μ} {page : Page} {price : ℝ}
    (q : Specimen s j page price)

theorem spending (r : b.Ready β d) :
    q.code + q.omitted + b.h*β*q.u.I ≤
    b.c/4*β*q.L + ∑ a ∈ q.u.bands, q.debit a := by
  have t (a) (ha : a ∈ q.u.bands) := r.test _ _ _ _
    (Scale.lower (show 1 ≤ b.g.B by linarith [b.g.growth]) β a.1)
    (q.tags a ha).1 (q.tags a ha).2.1 (q.tags a ha).2.2
  have h := sum_le_sum t
  rw [sum_add_distrib,sum_const,nsmul_eq_mul,sum_add_distrib,←mul_sum] at h
  have p := b.cp
  have n := zero_lt_one.trans_le r.large
  unfold Layout.I
  linarith [q.allocations,mul_le_mul_of_nonneg_left q.disjoint_energy
    (by positivity : 0 ≤ b.c/4*β)]

theorem averaged (p : 0 < page.free.Z page.volume) :
    Integrable (fun x => page.free.ρ page.volume x * (page.free.fibre x).score) page.volume ∧
      log (page.free.Z page.volume) ≤
      page.free.H page.volume + page.free.scoreMean page.volume +
        (b.C*q.u.W - ∑ a ∈ q.u.bands, q.debit a) := by
  apply page.free.log_bound page.volume p
  filter_upwards [q.realization] with x h pos
  let f := page.free.fibre x
  let B := b.C*q.u.W - ∑ a ∈ q.u.bands, q.debit a
  have l (σ) (_ : σ ∈ (univ : Finset (page.ι → Bool))) :
      f.law σ*(f.correction σ-f.charge σ) ≤ f.law σ * B := by
    rcases (f.law_nn σ).eq_or_lt with e|e
    · simp [←e]
    have k := h σ (f.support e).1
    exact mul_le_mul_of_nonneg_left (sub_le_sub k.1 k.2) e.le
  have a := sum_le_sum l
  rw [←sum_mul,f.normalization pos,one_mul] at a
  exact a


theorem Lpos : 0 ≤ q.L :=
  (mul_nonneg b.cp.le (zero_le_one.trans q.u.positive.2)).trans q.selections

theorem area_cost :
    let l := s.p.ell s.t
    l*deriv s.F l/2 * (q.AF-(b.g.M β j)^2) +
    q.u.k*(log β-s.F l+l*deriv s.F l/2) ≤
    b.C*q.L + b.C^2*q.u.k + q.u.k*log β + 2*b.C*q.u.k := by
  intro l
  have x : l*deriv s.F l/2*(q.AF-(b.g.M β j)^2) ≤ b.C*(q.L + b.C*q.u.k) := by
    apply le_trans (le_abs_self _) _
    rw [abs_mul]
    exact mul_le_mul s.slope q.area (abs_nonneg _) b.Cp.le
  have p := (abs_le.mp s.value).1
  have k := (abs_le.mp s.slope).2
  have e : log β-s.F l+l*deriv s.F l/2 ≤ log β+2*b.C := by unfold l; linarith
  linarith [mul_le_mul_of_nonneg_left e q.u.nn.1]

theorem log_first (r : b.Ready β d) (h : 0 < page.mass β μ) :
    log (page.mass β μ) + price ≤ s.reference j +
      2*b.C*(1+β/(b.g.M β j)^2) + (2*b.C^2+4*b.C)*q.u.X +
      b.C*log (b.g.M β j) + q.u.k*log β - b.c^2/2*β*q.u.V - b.h*β*q.u.I := by
  obtain ⟨p,eq⟩ := page.log_mass β μ h
  obtain ⟨i,score⟩ := q.averaged p
  have vib := q.analytic i
  unfold Vib.comparison at vib
  have bulk := s.p.bulk β μ s.t page.particles q.u.k (b.g.M β j) q.E q.AF s.F
  rw [s.stationary,zero_mul,add_zero] at bulk
  have area := q.area_cost
  dsimp only at area bulk
  have c := b.Cp
  have cp := b.cp
  have t := zero_lt_one.trans_le r.large
  have loss := q.spending r
  have fr : 3*b.C*q.L ≤ b.c/4*β*q.L := by
    linarith [mul_le_mul_of_nonneg_right r.absorb q.Lpos]
  have f₁ := mul_le_mul_of_nonneg_left q.static t.le
  have f₂ := mul_le_mul_of_nonneg_left q.selections (mul_pos cp t).le
  have l := mul_le_mul_of_nonneg_left q.local_cost c.le
  have x : q.u.k ≤ q.u.X := by unfold Layout.X; linarith [q.u.nn.2.1,q.u.positive.1]
  have y : q.u.W ≤ q.u.X := by unfold Layout.X; linarith [q.u.nn.1,q.u.nn.2.1]
  have v : q.u.k+q.u.cells ≤ q.u.X := by unfold Layout.X; linarith [q.u.positive.1]
  have j₁ := q.depth.trans (mul_le_mul_of_nonneg_left v c.le)
  have x₁ := mul_le_mul_of_nonneg_left x c.le
  have x₂ := mul_le_mul_of_nonneg_left x (sq_nonneg b.C)
  have y₁ := mul_le_mul_of_nonneg_left y c.le
  have j₂ := mul_le_mul_of_nonneg_left j₁ c.le
  have small : 0 ≤ b.C*(β/(b.g.M β j)^2) := by positivity
  unfold Stage.reference
  linarith only [eq,score,vib,bulk,area,loss,fr,f₁,f₂,l,x₁,x₂,y₁,j₂,
    small,q.analytic_error,q.prefix_cost]

include q in
theorem log_saving (r : b.Ready β d) (h : 0 < page.mass β μ) :
    log (page.mass β μ) + price ≤ s.reference j - Gain.saving b.c₀ d β j := by
  have c := r.gain j q.u.W q.u.V q.u.I (b.g.M β j) q.u.marks.W_nonneg
    q.u.positive.2 q.u.nn.2.2 (b.g.M_big r.large j) q.u.marks.W_compare (q.u.count r.large).2.2
  unfold Bounds.overhead at c
  linarith [q.log_first r h,q.u.taxes b.Cp r.large]

end Specimen
end SunHu.Defect
