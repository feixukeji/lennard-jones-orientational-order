import Order.TruePairs
import Order.PhysicalPrice
import Order.TagAssembly

/-! Physical and intrinsic smooth energies with a common choice of
short radius and period cutoff. On the physical side the affine term
will integrate to zero at the conditional mean. -/
noncomputable section
open LJ Real Finset Filter MeasureTheory
namespace Orient.Vib.Pinned
open Concrete

variable {b : Record} {p : Period} {y : b.Space} {l q R T : ℝ} {v : Copies b}

def Net.smoothEnergy (G : Net b p y l q) (phys : Bool) (a : Params) (U : Correction)
    (R T : ℝ) (v : Copies b) (n : ℕ) :=
  G.model phys a R (G.farList R (2^n)) (n+1) (G.missing v R (2^n) T) U (n+1)

def Net.linear (G : Net b p y l q) (a : Params) (U : Correction) (v : Copies b) (n : ℕ) :
    b.Space →L[ℝ] ℝ :=
  G.linearLists a U (n+1) - a.β • linearPairs a p b y v (2^n)

theorem agreement {r : Run} {j : ℕ} {B : Book} {γ : ℝ}
    (G : Net b p y (r.spacing j) r.a.analytic) (val : r.a.Valid) (num : Numeric r.a)
    (inp : r.Input j) (sp : r.Spaced j) (mar : Margin r.a (r.spacing j/2))
    (hi : r.spacing j ≤ 1) (hq : r.a.analytic ≤ 1/100)
    (tc : TightCoverage r.a.analytic) (one : 1 ≤ b.fixed) (count : b.fixed = b.K.card)
    (fixed : b.K = univ.image (fun i => p.wrap (b.pin i)))
    (card : (b.placed p y).card = b.fixed+b.free) (sy : separated p r.a.η (b.placed p y))
    (deep : Root.DeepApproximation r B γ j p b y)
    (price : tailPrice r.a.w r.a.η + 2*Root.rankAllowance r.a.η (listRadius r.a) ≤ r.a.C/6)
    (low : r.a.β*baseLength r.a.w ≤ p.L) {n : ℕ} (hr : 8*2^n ≤ p.L)
    (width : p.L ≤ 16*2^n) (choice : Root.LiftChoice p b y v (2^n))
    (eq : G.pairs true r.a R (G.farList R (2^n)) (n+1) (G.missing v R (2^n) T) =
      selected r.a p b y v (2^n))
    (x : b.Space) (hx : x ∈ B.piece r γ j p b) (rel : b.rel p r.a.pairTol y x)
    (sep : separated p r.a.η (b.placed p x)) (cx : (b.placed p x).card = b.fixed+b.free) :
    |r.smooth j p (b.placed p x) + G.smoothEnergy true r.a (r.U j) R T v n
        (√r.a.β • (x-y)) - (r.smooth j p (b.placed p y) + G.linear r.a (r.U j) v n (x-y))| ≤
      r.a.C/6*b.fixed := by
  have one' : 1 ≤ (b.fixed:ℝ) := by exact_mod_cast one
  have ht : 1 ≤ (2:ℝ)^n := one_le_pow₀ (by norm_num)
  have le : r.a.η ≤ (2:ℝ)^n := by linarith only [mar.gap,hi,ht]
  have h := true_correction G val num inp sp mar hi hq tc one count fixed card sy deep
    hr width x hx rel sep cx
  have e := (true_pairs mar le choice hr card sy cx sep rel).trans
    (tail_price mar.eta le ht mar.beta width low card sy)
  have t : 0 ≤ tailPrice r.a.w r.a.η := (abs_nonneg _).trans e
  have paid := le_mul_of_one_le_right t one'
  have budget := mul_le_mul_of_nonneg_right price (Nat.cast_nonneg (α := ℝ) b.fixed)
  unfold Net.smoothEnergy Net.model
  rw [eq,Net.linear,sub_apply,smul_apply,smul_eq_mul]
  unfold Run.smooth
  rw [abs_le]
  constructor <;> linarith only [(abs_le.mp e).1,(abs_le.mp e).2,(abs_le.mp h).1,
    (abs_le.mp h).2,paid,budget]

end Orient.Vib.Pinned
