import SunHu.Stationary
import SunHu.Gain
import SunHu.Symmetry
import SunHu.Drift

/-! Quantitative compositional result. All finite-period estimates and
the limiting-law requirements are explicit hypotheses. -/
open LJ LJ.Local LJ.LowStatement MeasureTheory Finset Filter Topology Real
noncomputable section
namespace SunHu

/-- Constants are fixed before both the temperature and the horizon. -/
structure Constants where
  B : ℝ
  C : ℝ
  c₀ : ℝ
  c₂ : ℝ
  thin : ℝ
  E : ℝ
  rate : ℝ
  power : ℕ
  growth : 1 ≤ B
  cost : 0 < C
  fixed : 0 < c₀
  gain : 0 < c₂
  discarded : 0 < thin
  small : rate ≤ (c₀/2)/4

namespace Constants
variable (a : Constants)

def delta (β : ℝ) (i : ℕ) :=
  Scale.incoming a.C a.E a.rate (a.c₀/2) (a.c₂/2) a.power β a.B i

def Exceptional (β : ℝ) (n : ℕ) (T : Trial) :=
  ∃ Z bad ref : ℝ, 0 < Z ∧ 0 ≤ bad ∧ T.fail = bad/Z ∧
    ref - (a.C + a.C * log (Scale.size β a.B n)) ≤ log Z ∧
    (0 < bad → log bad ≤ ref - Gain.saving a.c₀ a.c₂ β n)

/-- J counts expected jumps per unit area. The extra charge pays
for the enlarged observation window used by the rigidity estimate. -/
def Charge (β : ℝ) (n : ℕ) (s : ℕ) (T : Trial) :=
  ∃ J : ℕ → ℝ, (∀ i < n, J i ≤ a.C * a.delta β i / Scale.R β a.B i^2) ∧
    T.spent ≤ s^2 * (a.C * exp (-(a.thin*β)) +
      ∑ i ∈ range n, a.C * Scale.R β a.B i^2 * J i)

theorem failure :
    ∀ᶠ β : ℝ in atTop, ∀ n j : ℕ, j ≤ n → ∀ T : Trial,
      a.Exceptional β n T → T.fail ≤ exp (0-(a.c₂/2*β)*j) := by
  filter_upwards [Scale.absorb_log a.growth a.C a.C (a.c₂/2) a.cost.le
    (half_pos a.gain),eventually_gt_atTop 0] with t logbd hp n j h T bad
  obtain ⟨Z,b,ref,p,q,e,d,u⟩ := bad
  rw [e]
  apply (fail_bound p q d u).trans
  apply exp_le_exp.mpr
  unfold Gain.saving
  have k := mul_le_mul_of_nonneg_left (Nat.cast_le.mpr h) (mul_pos a.gain hp).le
  linarith [logbd n,mul_pos a.fixed hp,mul_pos a.gain hp]

theorem divided {d t : ℝ} (hd : 0 < d) (ht : 0 < t) :
    exp (-(d*t)) ≤ (1/d)/t := by
  rw [div_div,exp_neg,inv_eq_one_div]
  apply one_div_le_one_div_of_le (by positivity)
  linarith [Real.add_one_le_exp (d*t)]

def editConstant := a.C/a.thin + 2*a.C*a.C/(a.c₂/4)
theorem editPositive : 0 < a.editConstant := by
  unfold editConstant
  have := a.cost
  have := a.discarded
  have := a.gain
  positivity

theorem edits :
    ∀ᶠ β : ℝ in atTop, ∀ n s : ℕ, ∀ T : Trial, a.Charge β n s T →
      T.spent ≤ a.editConstant/β * s^2 := by
  have q := a.gain
  have d : 0 < a.c₂/4 := by positivity
  filter_upwards [Scale.half d,eventually_gt_atTop 0,
    Scale.incoming_small (E:=a.E) a.growth a.cost (half_pos a.fixed)
      (half_pos q) a.small a.power 0] with t h p small n s T spent
  obtain ⟨J,g,b⟩ := spent
  have dd (i : ℕ) (_ : i < n) : a.delta t i ≤ Scale.decay (a.c₂/4) t i := by
    simpa only [delta,pow_zero,one_mul,show a.c₂/2/2 = a.c₂/4 by ring] using small i
  have ch := Scale.charge (J:=J) (r:=Scale.R t a.B) (A:=1) h a.cost.le a.cost.le
    zero_le_one n (fun i _ => (sq_pos_of_pos p).trans_le (Scale.lower a.growth t i))
    (by simpa using g) dd
  apply b.trans
  rw [mul_comm (a.editConstant/t)]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  have x := mul_le_mul_of_nonneg_left (divided a.discarded p) a.cost.le
  have y := mul_le_mul_of_nonneg_left (divided d p)
    (by have := a.cost; positivity : 0 ≤ 2*a.C*a.C)
  unfold editConstant
  rw [add_div]
  rw [←mul_div_assoc,←mul_div_assoc,mul_one] at x y
  rw [mul_one] at ch
  exact add_le_add x (ch.trans y)




theorem log_square {β : ℝ} (hβ : 1 ≤ β) : (log β/β)^2 ≤ 4/β := by
  have p := zero_lt_one.trans_le hβ
  have e := log_le_sub_one_of_pos (sqrt_pos_of_pos p)
  rw [log_sqrt p.le] at e
  have b := pow_le_pow_left₀ (log_nonneg hβ) (show log β ≤ 2*√β by linarith) 2
  rw [mul_pow,sq_sqrt p.le] at b
  rw [div_pow,div_le_div_iff₀ (by positivity) p]
  linarith [mul_le_mul_of_nonneg_right b p.le]

/-- The terminal stage n can run through a subsequence. The variable u
is the strain per area of the original periodic gas, at the original
spacing. Its limit is the static squared-error estimate of §9.2. -/
def Experiments (P : Measure Config) (l q β : ℝ) :=
  ∀ᶠ s : ℕ in atTop, ∃ (T : ℕ → Trial) (u : ℕ → ℝ) (v : ℝ),
    Tendsto (fun j => (T j).loss l q s) atTop (𝓝 (∫ X, defect l q s X ∂P)) ∧
    Tendsto u atTop (𝓝 v) ∧ v ≤ a.C/β ∧ ∀ᶠ j : ℕ in atTop,
    ∃ n ≥ j, (T j).Controls l q s (a.C*s^2) ∧ a.Exceptional β n (T j) ∧
      a.Charge β n s (T j) ∧
      (T j).strain ≤ a.C*((u j + (log β/β)^2)*s^2 + (T j).spent)

def budget := a.editConstant + a.C*(2*a.C+4+a.editConstant)

theorem budget_pos : 0 < a.budget := by
  unfold budget
  have := a.editPositive
  have := a.cost
  positivity

theorem transfer :
    ∀ᶠ β : ℝ in atTop, ∀ P : Measure Config, ∀ l q : ℝ,
      a.Experiments P l q β → Periodic P l q β a.budget := by
  filter_upwards [a.edits,a.failure,eventually_ge_atTop 1] with t cost fail ht P l q ex
  have p := zero_lt_one.trans_le ht
  have pos : 0 < a.C/t := div_pos a.cost p
  filter_upwards [ex] with s hs
  obtain ⟨T,u,v,b,conv,e,r⟩ := hs
  refine ⟨T,a.C*s^2,0,a.c₂/2*t,mul_pos (half_pos a.gain) p,b,?_⟩
  have vu : v < 2*a.C/t := by rw [mul_div_assoc]; linarith
  filter_upwards [r,conv.eventually (gt_mem_nhds vu)] with j hj h
  obtain ⟨n,nj,ctrl,prob,spent,en⟩ := hj
  have x := cost n s _ spent
  have big : a.C*(2*a.C+4+a.editConstant) ≤ a.budget :=
    le_add_of_nonneg_left a.editPositive.le
  have big' : a.editConstant ≤ a.budget := by
    unfold budget
    have := a.cost
    have := a.editPositive
    exact le_add_of_nonneg_right (by positivity)
  have scale (X : ℝ) (hx : X ≤ a.budget) : X/t*s^2 ≤ a.budget/t*s^2 :=
    mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hx p.le) (sq_nonneg _)
  refine ⟨ctrl,en.trans ?_,x.trans (scale _ big'),fail n j nj _ prob⟩
  apply le_trans _ (scale _ big)
  have z := mul_le_mul_of_nonneg_right (add_le_add h.le (log_square ht))
    (sq_nonneg (s:ℝ))
  apply (mul_le_mul_of_nonneg_left (add_le_add z x) a.cost.le).trans
  exact le_of_eq (by ring)

end Constants

/-- Explicit remaining inputs. No density lower bound, mixing,
concentration of a tail variable or correlation limit is postulated. -/
def FiniteInput (p : Powers) (lo hi q : ℝ) : Prop :=
  ∃ a : Constants, ∀ᶠ β : ℝ in atTop, ∀ μ ∈ Set.Icc lo hi, ∃ P : Measure Config,
    GibbsState p.m p.n β μ P ∧ Stationary P ∧
      a.Experiments P (p.spacing μ) q β

theorem finite_to_periodic {p : Powers} {lo hi q : ℝ}
    (gap : p.e < lo) (h : FiniteInput p lo hi q) : PeriodicInput p lo hi q := by
  obtain ⟨a,t⟩ := h
  obtain ⟨c,hc,th⟩ := Droplet.density_lower gap
  obtain ⟨β₀,u⟩ := eventually_atTop.mp ((t.and th).and a.transfer)
  refine ⟨a.budget,c,max 1 β₀,a.budget_pos,hc,lt_max_of_lt_left zero_lt_one,?_⟩
  intro β hb μ m
  obtain ⟨⟨f,d⟩,w⟩ := u β ((le_max_right _ _).trans hb)
  obtain ⟨P,g,hi,e⟩ := f μ m
  have b := zero_lt_one.trans_le ((le_max_left _ _).trans hb)
  have k := Cutoff.work_of_gibbs (p:=p) g hi b
  let := g.prob
  exact ⟨P,g,k,d μ m.1 P g k.stationary,w _ _ _ e⟩

end SunHu
