import Orient.Swap.Jet.Denominator

/-! Analytic input for the unnormalized weights. The normalization integral
is over the fixed period, extending the refill integrand by its own zeros. -/
noncomputable section
open LJ Set MeasureTheory Filter Topology Orient.Concrete
open scoped Classical ENNReal
namespace Orient.Swap.Jet

def loss (R : ℝ) (d : ℕ) (x : ℝ) :=
  R^d * (1+max 0 (R^d-Real.log x))^d

def integrand (r : Run) (j : ℕ) (p : Period) (z : Plane) (C : Cloud)
    (f : Patch) (A : Cloud) : Fun :=
  fun u => newDensity r j p (moved r j p z C f u) A

def Differentiated (r : Run) (j d : ℕ) (p : Period) (z : Plane) (X C : Cloud) (f : Patch) :=
  let Z := normalizer r j p z C f
  let w := integrand r j p z C f
  ∀ ops : Word, ops.length ≤ 7 → (∀ o ∈ ops, Allowed X o) →
    (ops.length < 7 → SmoothAt X (Run.partials ops Z)) ∧
    (0 < ops.length →
      (∀ A, |Run.partials ops (w A) id| ≤ loss (r.a.R j) d (w A id) * w A id) ∧
      ENNReal.ofReal |Run.partials ops Z id| ≤ integrate (r.a.topBit j+1) p.domain
        (fun A => ENNReal.ofReal |Run.partials ops (w A) id|))

def BeforeDivision (r : Run) (j d : ℕ) :=
  ∀ p : Period, r.a.radius j ≤ p.L → ∀ z ∈ p.domain, ∀ X, r.sectorOK j p X →
    ∀ D ∈ X.powerset, ∀ f : r.labels j (X \ D),
      let Z := normalizer r j p z (X \ D) f.val
      ContinuousAt Z id ∧ (Real.exp (-r.refillCost j) ≤ Z id →
        Differentiated r j d p z X (X \ D) f.val ∧
        ∀ t ∈ Icc (0:ℝ) 1, ∀ A, let N := raw r j p z t (X \ D) D f.val A
          Bound X 7 N (loss (r.a.R j) d |N id| * |N id|))

variable {a : Params} {U : Correction} {j d : ℕ} {p : Period} {z : Plane}
  {f : Patch} {t : ℝ} {C D A X : Cloud}

lemma den_bound (rs : RefillScale a) (n : Numeric a) (c : a.Cold) (sc : LocalScale a)
    (rate : RateScale a) (fees : FeeScale a d) (hp : a.radius j ≤ p.L) (hz : z ∈ p.domain)
    (low : Real.exp (-(run a U).refillCost j) ≤ normalizer (run a U) j p z C f id)
    (jet : Differentiated (run a U) j d p z X C f) :
    let Z := normalizer (run a U) j p z C f
    Bound X 7 Z ((a.R j:ℝ)^(denDegree d)*Z id) := by
  intro Z
  apply Words.bound
  intro ops len mem
  obtain ⟨smooth,diff⟩ := jet ops len mem
  refine ⟨?_,smooth⟩
  by_cases e : ops = []
  · subst ops
    have zp : 0 < Z id := (Real.exp_pos _).trans_le low
    rw [Run.partials,abs_of_pos zp]
    exact le_mul_of_one_le_left zp.le (one_le_pow₀ (rs.one n j))
  obtain ⟨loss',dom⟩ := diff (List.length_pos_iff.mpr e)
  let r := run a U
  let ν := moved r j p z C f id
  let g := fun A => |Run.partials ops (integrand r j p z C f A) id|
  have b := normalized_integral (ν := ν) (g := g) (U := U) rs n c sc rate fees hp hz low loss'
  exact (ENNReal.ofReal_le_ofReal_iff (by
    have u : 0 ≤ Z id := ENNReal.toReal_nonneg
    positivity : 0 ≤ (a.R j:ℝ)^(denDegree d)*Z id)).mp (dom.trans b)

lemma raw_shift (rs : RefillScale a) (n : Numeric a) (v : a.Valid)
    (hi : (run a U).Input j) (four : (run a U).Four j)
    (hc : (run a U).sectorOK j p C) (hd : (run a U).sectorOK j p D)
    (hp : a.radius j ≤ p.L) (hz : z ∈ p.domain)
    (nz : raw (run a U) j p z t C D f A id ≠ 0) :
    let r := run a U
    r.smooth j p (C ∪ A) - r.smooth j p (C ∪ D) ≤ (a.R j:ℝ)^10 := by
  intro r
  let ν := moved r j p z C f id
  obtain ⟨ok,old',pos⟩ := raw_on hc hz nz
  have cid : ν.2.1 = C := move_id (fun x hx => (hc.2 _ hx).1)
  rw [move_id (fun x hx => (hd.2 _ hx).1)] at pos
  obtain ⟨_,good⟩ := old_completion (l := r.spacing) (a := a) (j := j)
    (p := p) (ν := ν) (A := A) old'
  obtain ⟨_,out⟩ := completion (l := r.spacing) (a := a) (j := j) (o := false)
    (p := p) (ν := ν) (A := D) pos
  have h := (four p hp ν ok).2.2.1
  have e₁ := h A good.1 good.2.1 good.2.2.2.1 ⟨A,old'⟩
  have e₂ := h D out.1 out.2.1 out.2.2.2.1 ⟨A,old'⟩
  have hr := rs.one n j
  have rad := polygon_radius (l := r.spacing) (ν := ν) (p := p)
    (Nat.cast_pos.mp (zero_lt_one.trans_le hr)) (zero_lt_one.trans_le (K_large a)) ⟨A,old'⟩
  have g₁ := local_polynomial (ν := ν) rs n v hi good.1 fun _ ha => rad _ (good.2.2.2.1 _ ha)
  have g₂ := local_polynomial (ν := ν) rs n v hi out.1 fun _ ha => rad _ (out.2.2.2.1 _ ha)
  have b : a.β ≤ a.R j := radius_ge n j
  have cp := zero_lt_one.trans_le n.big
  have bp : 0 < a.β := by linarith [n.cold]
  have m : a.margin j ≤ (a.R j:ℝ)^8 := by
    exact (div_le_self (by positivity) (one_le_pow₀ hr)).trans (le_trans
      (show a.C*a.β ≤ (a.R j:ℝ)^2 by rw [pow_two]; gcongr; linarith [n.cold])
      (pow_le_pow_right₀ hr (by decide)))
  have big : 10 ≤ (a.R j:ℝ) := by linarith [rs.large]
  have pow : 10*(a.R j:ℝ)^8 ≤ (a.R j:ℝ)^10 :=
    (mul_le_mul_of_nonneg_right (by nlinarith : 10 ≤ (a.R j:ℝ)^2) (by positivity)).trans_eq
      (by ring)
  rw [← cid]
  change |r.smooth j p (ν.2.1 ∪ A)-r.smooth j p ν.2.1-r.localH j p ν A| ≤ a.margin j at e₁
  change |r.smooth j p (ν.2.1 ∪ D)-r.smooth j p ν.2.1-r.localH j p ν D| ≤ a.margin j at e₂
  unfold r at *
  linarith only [pow,m,(abs_le.mp e₁).2,(abs_le.mp e₂).1,(abs_le.mp g₁).2,(abs_le.mp g₂).1]

end Orient.Swap.Jet
