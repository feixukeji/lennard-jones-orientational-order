import Orient.Swap.Channel

/-! Lemma 8.1, undifferentiated estimate per output channel. -/
noncomputable section
open LJ Set MeasureTheory Orient.Concrete
open scoped Classical ENNReal
namespace Orient.Swap

def gain (a : Params) (j : ℕ) :=
  2*a.margin j + a.rateCost*a.κ*a.β - a.c₃*a.β - a.c₄*a.β*(j+1)

def lossCost (a : Params) (j : ℕ) := 2*a.margin j + a.rateCost*a.κ*a.β

def density (r : Run) (j : ℕ) (p : Period) (z : Plane) (t : ℝ)
    (C D : Cloud) (f : Patch) (ops : List (Plane × Fin 2)) (A : Cloud) :=
  |Run.partials ops (r.coeff j p z t C D f A) id| *
    Real.exp (r.smooth j p (C ∪ A) - r.smooth j p (C ∪ D))

def output (r : Run) (j : ℕ) (p : Period) (ν : Channel) (D : Cloud) :=
  r.a.κ*r.a.β*r.refill j p ν D

def exit_control (r : Run) (j : ℕ) (p : Period) (ν : Channel) (D : Cloud) :=
  0 < r.refill j p ν D → ∀ A, 0 < r.old j p ν A →
    |r.exitRate j p (ν.2.1 ∪ A) - r.exitRate j p (ν.2.1 ∪ D)| ≤ r.a.rateCost*r.a.κ*r.a.β

variable {a : Params} {U : Correction} {j : ℕ} {p : Period} {z : Plane} {t : ℝ}
  {C D : Cloud}

lemma output_nonneg (v : a.Valid) (c : a.Cold) (p : Period) (ν : Channel) (D : Cloud) :
    0 ≤ output (run a U) j p ν D := by
  have hk : 0 < a.κ := v.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  exact mul_nonneg (mul_nonneg hk.le c.1.le) (le_max_left _ _)

lemma exponent_bound {r : Run} {ν : Channel} (smooth : Smooth r j p ν)
    (ht : t ∈ Icc (0:ℝ) 1) (exit : exit_control r j p ν D)
    (hd : 0 < r.refill j p ν D) {A : Cloud} (ho : 0 < r.old j p ν A)
    (ad : separated p r.a.η (ν.2.1 ∪ D) ∧ Disjoint ν.2.1 D ∧
      ∀ x ∈ D, x.1 ∈ r.polygon j p ν)
    (aa : separated p r.a.η (ν.2.1 ∪ A) ∧ Disjoint ν.2.1 A ∧
      ∀ x ∈ A, x.1 ∈ r.polygon j p ν) :
    r.localH j p ν D - t*(r.exitRate j p (ν.2.1 ∪ A) - r.exitRate j p (ν.2.1 ∪ D)) +
      (r.smooth j p (ν.2.1 ∪ A) - r.smooth j p (ν.2.1 ∪ D)) ≤
        lossCost r.a j + r.localH j p ν A := by
  have ha := (abs_le.mp (smooth A aa.1 aa.2.1 aa.2.2 ⟨A,ho⟩)).2
  have hd' := (abs_le.mp (smooth D ad.1 ad.2.1 ad.2.2 ⟨A,ho⟩)).1
  have rate := exit hd A ho
  have l := (mul_le_of_le_one_left (abs_nonneg _) ht.2).trans rate
  rw [← abs_of_nonneg ht.1,← abs_mul] at l
  unfold lossCost
  linarith only [ha,hd',(abs_le.mp l).1]

lemma density_le (v : a.Valid) (c : a.Cold) (four : (run a U).Four j)
    (hp : a.radius j ≤ p.L) (hz : z ∈ p.domain) (ht : t ∈ Icc (0:ℝ) 1)
    (hc : (run a U).sectorOK j p C) (hd : (run a U).sectorOK j p D)
    (f : (run a U).labels j C) (rate : exit_control (run a U) j p (z,C,f.val) D) (A : Cloud) :
    let r := run a U
    let ν : Channel := (z,C,f.val)
    density r j p z t C D f [] A ≤
      if ∀ x ∈ A, x.1 ∈ r.polygon j p ν then
        (output r j p ν D * Real.exp (lossCost a j) * r.cutoff j (r.Zn j p ν)) *
          (r.old j p ν A * r.gamma j p ν A * Real.exp (r.localH j p ν A))
      else 0 := by
  intro r ν
  have oo : 0 ≤ r.old j p ν A := old_nonneg a r.spacing j p ν A
  have dd : 0 ≤ r.refill j p ν D := le_max_left _ _
  have gg : 0 ≤ r.gamma j p ν A := (gamma_range ..).1
  have cc := cutoff_pos r j (r.Zn j p ν)
  have hk : 0 < r.a.κ := v.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hb : 0 < r.a.β := c.1
  have e := coeff_id hc hd f A z t
  unfold density Run.partials
  rw [e]
  by_cases inside : ∀ x ∈ A, x.1 ∈ r.polygon j p ν
  · rw [ite_eq_left inside,ite_eq_left inside]
    change |r.a.κ*r.a.β*r.old j p ν A * r.cutoff j (r.Zn j p ν) * r.refill j p ν D *
        r.gamma j p ν A * Real.exp (r.localH j p ν D -
          t*(r.exitRate j p (C ∪ A) - r.exitRate j p (C ∪ D)))| * _ ≤ _
    rw [abs_of_nonneg (by positivity)]
    rcases oo.eq_or_lt with zero|ho
    · simp [← zero]
    rcases dd.eq_or_lt with zero|dp
    · simp [output,← zero]
    obtain ⟨_,sa,da,_,pa,_⟩ := old_completion (l := r.spacing) (a := a) (j := j)
      (p := p) (ν := ν) (A := A) ho
    obtain ⟨_,sd,d,_,pd,_⟩ := completion (l := r.spacing) (a := a) (j := j)
      (p := p) (ν := ν) (A := D) (o := false) dp
    have he := exponent_bound (r := r) (j := j) (p := p) (ν := ν)
      (four p hp ν (label_channel hz hc f)).2.2.1 ht rate dp ho ⟨sd,d,pd⟩ ⟨sa,da,pa⟩
    rw [mul_assoc _ (Real.exp _) _,← Real.exp_add]
    refine (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr he) (by positivity)).trans_eq ?_
    rw [Real.exp_add]
    unfold output
    change _ = r.a.κ*r.a.β*r.refill j p ν D * Real.exp (lossCost r.a j) *
      r.cutoff j (r.Zn j p ν) *
      (r.old j p ν A * r.gamma j p ν A * Real.exp (r.localH j p ν A))
    ring
  rw [ite_eq_right inside,ite_eq_right inside,abs_zero,zero_mul]

lemma base_mass (v : a.Valid) (c : a.Cold) (four : (run a U).Four j)
    (ratio : (run a U).Ratio j) (hp : a.radius j ≤ p.L) (hz : z ∈ p.domain)
    (ht : t ∈ Icc (0:ℝ) 1) (hc : (run a U).sectorOK j p C)
    (hd : (run a U).sectorOK j p D) (f : (run a U).labels j C)
    (rate : exit_control (run a U) j p (z,C,f.val) D) :
    let r := run a U
    let ν : Channel := (z,C,f.val)
    integrate (a.topBit j+1) (r.polygon j p ν) (fun A =>
      ENNReal.ofReal (density r j p z t C D f [] A)) ≤
        ENNReal.ofReal (output r j p ν D * Real.exp (gain a j)) := by
  intro r ν
  have ok := label_channel hz hc f
  have b := cutoff_ratio ratio hp ok (four p hp ν ok).2.1
  let m := output r j p ν D * Real.exp (lossCost a j)
  let k := r.cutoff j (r.Zn j p ν)
  have om : 0 ≤ output r j p ν D := output_nonneg v c p ν D
  have hm := mul_nonneg om (Real.exp_pos (lossCost a j)).le
  have hk : 0 ≤ k := cutoff_pos ..
  have u : ∀ A, ENNReal.ofReal (density r j p z t C D f [] A) ≤
      ENNReal.ofReal (m*k) * ENNReal.ofReal
        (r.old j p ν A * r.gamma j p ν A * Real.exp (r.localH j p ν A)) := by
    intro A
    by_cases h : ∀ x ∈ A, x.1 ∈ r.polygon j p ν
    · rw [← ENNReal.ofReal_mul (mul_nonneg hm hk)]
      exact ENNReal.ofReal_le_ofReal ((density_le v c four hp hz ht hc hd f rate A).trans_eq
        (ite_eq_left h))
    have l := density_le v c four hp hz ht hc hd f rate A
    dsimp only at l
    rw [ite_eq_right h] at l
    rw [ENNReal.ofReal_of_nonpos l]
    exact bot_le
  refine (mass_mono (fun A _ => u A)).trans ?_
  rw [mass_scale ENNReal.ofReal_ne_top,ENNReal.ofReal_mul hm,mul_assoc]
  refine (mul_le_mul_right b _).trans_eq ?_
  rw [← ENNReal.ofReal_mul hm]
  rw [mul_assoc,← Real.exp_add]
  have eq : lossCost a j + (-a.c₃*a.β - a.c₄*a.β*(j+1)) = gain a j := by
    unfold gain lossCost
    ring
  exact congrArg (fun x => ENNReal.ofReal (output r j p ν D * Real.exp x)) eq

end Orient.Swap
