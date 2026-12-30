import SunHu.Images

/-! The one-period grand-canonical measure, with all noncentral
images, including self images. Positions are unlabelled. -/
open LJ LJ.Local LJ.Low LJ.LowStatement SunHu.Cutoff SunHu.Unordered SunHu.Spec
open MeasureTheory Filter Real Finset
open scoped ENNReal Classical
noncomputable section
namespace SunHu.Period

/-- The radius bounds hold for centred half-open rhombi of angle π/3. -/
structure Cell where
  W : Window
  R : ℝ
  pos : 0 < R
  outside : ∀ y ∈ W.carrier, ‖y‖ ≤ 9*R/10
  inside : Metric.closedBall (0:Plane) (R/4) ⊆ W.carrier

def pairs (p : Powers) (R : ℝ) (A B : Finset Plane) :=
  ∑ x ∈ A, ∑ y ∈ B, imageV p R (x-y)

def correction (p : Powers) (R : ℝ) (W : Window) (X : Config) :=
  pairs p R (W.points X) (W.points X)/2

def weight (p : Powers) (R β μ : ℝ) (W : Window) (X : Config) :=
  factor p β μ W X * ENNReal.ofReal (exp (-β*correction p R W X))

/-- The distribution of the restriction to W, tested against all
nonnegative functions. The Poisson constant cancels. -/
def InCell (p : Powers) (β μ : ℝ) (c : Cell) (Q : Measure Config) :=
  ∃ Z : ℝ≥0∞, 0 < Z ∧ Z ≠ ⊤ ∧ ∀ f : Config → ℝ≥0∞, Measurable f →
    (∫⁻ X, f (X.inn c.W.carrier) ∂Q) =
      Z⁻¹ * base c.W.carrier blank (fun X => weight p c.R β μ c.W X * f X)

theorem pairs_symm (p : Powers) (R : ℝ) (A B : Finset Plane) :
    pairs p R A B = pairs p R B A := by
  unfold pairs
  rw [sum_comm]
  exact sum_congr rfl fun y _ => sum_congr rfl fun x _ => image_symm _ _ _ _

theorem correction_meas (p : Powers) (R : ℝ) (W : Window) :
    Measurable (correction p R W) := by
  have a := rsum W (X:=Prod.fst (α:=Config) (β:=Plane)) measurable_fst
    (f:=fun t y => imageV p R (t.2-y))
    ((image_meas p R).comp ((measurable_snd.comp measurable_fst).sub measurable_snd))
  exact (rsum W measurable_id (f:=fun X x => ∑ y ∈ W.points X, imageV p R (x-y)) a).div_const 2

theorem weight_meas (p : Powers) (R β μ : ℝ) (W : Window) : Measurable (weight p R β μ W) :=
  (factor_meas _ _ _ _).mul (measurable_const.mul (correction_meas _ _ _)).exp.ennreal_ofReal

def reduced (W D : Window) : Window :=
  ⟨W.carrier \ D.carrier,W.borel.diff D.borel,W.bound,Set.sdiff_subset.trans W.bounded⟩

theorem divide {W D : Window} (h : D.carrier ⊆ W.carrier) :
    Division W (reduced W D) D :=
  ⟨(Set.sdiff_union_of_subset h).symm,Set.disjoint_left.mpr fun _ a b => a.2 b⟩

def std (p : Powers) (β μ : ℝ) (Y : Config) {k : ℕ} (x : Fin k → Plane) :=
  -β*(Gen.energy p.m p.n x + outerV p.m p.n x Y - μ*k)

def change (p : Powers) (R : ℝ) (U : Window) (Y : Config) {k : ℕ} (x : Fin k → Plane) :=
  pairs p R (im x) (U.points Y) + pairs p R (im x) (im x)/2

def exponent (p : Powers) (R β μ : ℝ) (U : Window) (Y : Config) {k : ℕ}
    (x : Fin k → Plane) := std p β μ Y x - β*change p R U Y x

variable {W U D : Window} {Y : Config} {k : ℕ} {p : Powers}

theorem images_split (d : Division W U D) (R : ℝ) (X : Config) :
    correction p R W X = correction p R U (X.out D.carrier) +
      pairs p R (D.points X) (U.points (X.out D.carrier)) +
      pairs p R (D.points X) (D.points X)/2 := by
  obtain ⟨a,b,c⟩ := d.points X
  have e := pairs_symm p R (U.points X) (D.points X)
  unfold pairs at e
  simp only [correction,a,c,pairs,sum_union b,sum_add_distrib,e]
  ring

theorem factor_insert (p : Powers) (R β μ : ℝ) (d : Division W U D)
    (outside : ∀ z ∈ Y.1, z ∉ D.carrier) (dec : Decays p Y)
    {x : Fin k → Plane} (i : Function.Injective x) (h : ∀ j, x j ∈ D.carrier) :
    weight p R β μ W (Y.add x) =
      weight p R β μ U Y * ENNReal.ofReal (exp (exponent p R β μ U Y x)) := by
  have a := fresh_out outside
  have b := (assembled D Y h)
  have e := labels p D Y i h
  rw [a] at b e
  obtain ⟨c,r⟩ := b
  rw [weight,d.factor_split (add_decays dec x),images_split d,r,c,weight,
    Spec.factor,Spec.factor,e,c,card_im i,Fintype.card_fin]
  rw [mul_assoc,mul_assoc]
  congr 1
  rw [←ENNReal.ofReal_mul (exp_pos _).le,←ENNReal.ofReal_mul (exp_pos _).le,
    ←exp_add,←exp_add,exponent,std,change]
  ring_nf

end SunHu.Period

