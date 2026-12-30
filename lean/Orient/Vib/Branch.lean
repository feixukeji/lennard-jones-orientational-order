import Orient.Vib.Limit
import Orient.Design.Basic

/-! Separate the mass comparison, the spacing and correction derivatives
and the cost in value of activating walls. Use the same finite integrals
as `branch` throughout. -/
noncomputable section
open LJ LJ.Exp Filter Topology MeasureTheory Set
open scoped ENNReal
namespace Orient.Vib

def spacings (a : Params) := ell a.w.m a.w.n '' Icc a.tlo a.thi

def density {M : ℕ} (K : Field M → ℝ≥0∞) (v : Field M) : ℝ :=
  if K v = ⊤ then 0 else Real.exp (-(K v).toReal - (∑ i, ‖v i‖^2)/(2*(M:ℝ)^2))

def mass (r : Run) (U : Correction) (k : ℕ) (x : ℝ) (M : ℕ) :=
  Real.log (∫ v, density (r.convexEnergy U k x M) v)/(M:ℝ)^2

def approx (r : Run) (U : Correction) (k M : ℕ) (x : ℝ) :=
  r.site U x + mass r U k x M

def step (a : Params) (k l : ℕ) := Real.exp (-a.c*a.β*2^(min k l+1))

def distance (f g : ℝ → ℝ) (x : ℝ) := |f x-g x| + |deriv f x-deriv g x|

def TorusControl (r : Run) (J : Set ℝ) :=
  ∀ U, ReferenceInput r U → ∀ k x, x ∈ J → ∀ M, r.a.M 0 ≤ M → 100*2^k ≤ M →
    TraceBound (mass r U k x) r.a.C M

lemma TorusControl.eventually {r : Run} {J : Set ℝ} (h : TorusControl r J)
    {U : Correction} (hu : ReferenceInput r U) (k : ℕ) {x : ℝ} (hx : x ∈ J) :
    ∀ᶠ M in atTop, TraceBound (mass r U k x) r.a.C M := by
  filter_upwards [eventually_ge_atTop (r.a.M 0),eventually_ge_atTop (100*2^k)]
    with M hM hk using h _ hu k x hx M hM hk

structure Responses (r : Run) (J : Set ℝ) (B : ℝ) : Prop where
  convex : Convex ℝ J
  open_set : IsOpen J
  extend : spacings r.a ⊆ J
  margin : ∀ x ∈ spacings r.a, ∀ k l, x + step r.a k l ∈ J
  pos : 0 ≤ B
  budget : 5*B ≤ r.a.Fbudget
  smooth : ∀ U, ReferenceInput r U → ∀ k, ∀ᶠ M in atTop, SmoothOn (approx r U k M) J B
  correction : ∀ U, ReferenceInput r U → ∀ V, ReferenceInput r V → ∀ δ, 0 ≤ δ →
    PlaneNorm r.a.η (U-V) δ → ∀ k x, x ∈ J → ∀ᶠ M in atTop,
      distance (approx r U k M) (approx r V k M) x ≤ B*δ
  walls : ∀ U, ReferenceInput r U → ∀ k l x, x ∈ J → ∀ᶠ M in atTop,
    |mass r U k x M - mass r U l x M| ≤ B*(step r.a k l)^2

structure Estimates (r : Run) (J : Set ℝ) (B : ℝ) : Prop extends Responses r J B where
  trace : TorusControl r J

namespace Estimates
variable {r : Run} {J : Set ℝ} {B : ℝ} (h : Estimates r J B)
    {U V : Correction} (hu : ReferenceInput r U) (hv : ReferenceInput r V)
    {x : ℝ} (hx : x ∈ J)
include h hu

lemma converge (k : ℕ) (hx : x ∈ J) :
    Tendsto (fun M => approx r U k M x) atTop (𝓝 (branch r U k x)) :=
  (mass_limit (h.trace.eventually hu k hx)).const_add (r.site U x)

lemma smooth_limit (k : ℕ) :
    SmoothOn (branch r U k) J B ∧ ∀ x ∈ J,
      Tendsto (fun M => deriv (approx r U k M) x) atTop (𝓝 (deriv (branch r U k) x)) :=
  limit_smooth h.convex h.open_set h.pos (h.smooth U hu k) (fun _ e => h.converge hu k e)

include hv in
lemma change (k : ℕ) (hx : x ∈ J) {δ : ℝ} (hd : 0 ≤ δ) (hn : PlaneNorm r.a.η (U-V) δ) :
    distance (branch r U k) (branch r V k) x ≤ B*δ :=
  le_of_tendsto (((h.converge hu k hx).sub (h.converge hv k hx)).abs.add
    ((((h.smooth_limit hu k).2 x hx).sub ((h.smooth_limit hv k).2 x hx)).abs))
    (h.correction U hu V hv δ hd hn k x hx)

lemma wall (k l : ℕ) (cold : r.a.Cold) (hx : x ∈ spacings r.a) :
    distance (branch r U k) (branch r U l) x ≤
      5*B*(if k = l then 0 else step r.a k l) := by
  split
  · rename_i e; simp [e,distance]
  have a : 0 < step r.a k l := Real.exp_pos _
  have b : step r.a k l ≤ 1 := by
    unfold step
    apply Real.exp_le_one_iff.mpr
    exact mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr cold.2.2.1.le) cold.1.le)
      (by positivity)
  apply wall_difference h.convex h.pos (h.smooth_limit hu k).1 (h.smooth_limit hu l).1
    a b (h.extend hx) (h.margin _ hx k l)
  intro y hy
  apply le_of_tendsto ((h.converge hu k hy).sub (h.converge hu l hy)).abs
  filter_upwards [h.walls U hu k l y hy] with M hM
  simpa only [approx,add_sub_add_left_eq_sub] using hM

omit hu in
theorem stability (cold : r.a.Cold) : Stability r := by
  intro U u k x hx
  have e := h.extend hx
  have p := h.pos
  have b := h.budget
  have le : B ≤ r.a.Fbudget := by linarith
  have s := (h.smooth_limit u k).1
  refine ⟨s.diff x e,(s.bound x e).trans le,fun y hy =>
    (s.lip x e y (h.extend hy)).trans (mul_le_mul_of_nonneg_right le (abs_nonneg _)),?_⟩
  intro V v l δ hd hn
  let t := if k = l then 0 else step r.a k l
  have tn : 0 ≤ t := by unfold t; split; exact le_rfl; exact (Real.exp_pos _).le
  have m := h.change u v k e hd hn
  have w := h.wall v k l cold hx
  change distance (branch r V k) (branch r V l) x ≤ 5*B*t at w
  change distance (branch r U k) (branch r V l) x ≤ r.a.Fbudget*(δ+t)
  unfold distance at m w ⊢
  linarith [abs_sub_le (branch r U k x) (branch r V k x) (branch r V l x),
    abs_sub_le (deriv (branch r U k) x) (deriv (branch r V k) x) (deriv (branch r V l) x),
    mul_le_mul_of_nonneg_right le hd,mul_le_mul_of_nonneg_right b tn]

end Estimates
end Orient.Vib
