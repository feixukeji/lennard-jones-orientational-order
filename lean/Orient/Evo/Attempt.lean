import Orient.Evo.Incoming
import Orient.Design.Walls

/-! Exact normalization of the continuous refill and Poisson uniformization. -/
noncomputable section
open Set MeasureTheory LJ LJ.Local
open scoped Classical ENNReal
namespace Orient.Evo
open Concrete

lemma labels_finite (r : Run) (j : ℕ) (C : Cloud) : Finite (r.labels j C) := by
  have hb : (r.band j).Finite := by
    apply ((Concrete.box (5*r.a.R j + r.a.R j/2)).finite_toSet).subset
    intro v h
    have u := h.2
    simp only [Concrete.box,Finset.mem_coe,Finset.mem_product,Finset.mem_Icc]
    unfold rad at u
    omega
  let _ := hb.fintype
  let g : r.labels j C → r.band j → C.image Prod.fst := fun f i =>
    ⟨f.val i, by
      obtain ⟨x,hx,e⟩ := f.property.2.1 i i.property
      exact Finset.mem_image.mpr ⟨x,hx,e.symm⟩⟩
  refine Finite.of_injective g fun f f' e => Subtype.ext (funext fun i => ?_)
  by_cases h : i ∈ r.band j
  · exact congrArg Subtype.val (congrFun e ⟨i,h⟩)
  · exact (f.property.2.2 i h).trans (f'.property.2.2 i h).symm

lemma step_one {t : ℝ} (ht : 1 ≤ t) : step01 t = 1 := by
  have h : 0 < t := zero_lt_one.trans_le ht
  simp [step01,stepFn,h,not_lt.mpr (sub_nonpos.mpr ht)]

variable {r : Run} {j : ℕ} {p : Period}

lemma cutoff_exact (cold : r.a.Cold) {Z : ℝ≥0∞} (fin : Z ≠ ⊤)
    (pos : ENNReal.ofReal (Real.exp (-r.refillCost j)) ≤ Z) :
    ENNReal.ofReal (r.cutoff j Z) * Z = 1 := by
  have E := Real.exp_pos (-r.refillCost j)
  have nz := ((ENNReal.ofReal_pos.mpr E).trans_le pos).ne'
  have lo := ENNReal.toReal_mono fin pos
  rw [ENNReal.toReal_ofReal E.le] at lo
  have b := Real.log_le_log E lo
  rw [Real.log_exp] at b
  have d : 0 < r.refillCost j := by
    have := cold.1
    have := cold.2.1
    unfold Run.refillCost
    positivity
  rw [Run.cutoff,ite_eq_right nz,step_one ((one_le_div d).mpr (by linarith)),
    one_div,ENNReal.ofReal_inv_of_pos (ENNReal.toReal_pos nz fin),ENNReal.ofReal_toReal fin,
    ENNReal.inv_mul_cancel nz fin]

lemma old_nonneg (a : Params) (U : Correction) (j : ℕ) (p : Period) (ν : Channel) (A : Cloud) :
    0 ≤ (run a U).old j p ν A := by
  change 0 ≤ old a (run a U).spacing j p ν A
  exact div_nonneg (le_max_left _ _) (add_nonneg zero_le_one <| Finset.sum_nonneg fun _ _ =>
    tsum_nonneg fun _ => le_max_left _ _)

lemma channel {X : Cloud} (hx : r.sectorOK j p X) {z : Plane} (hz : z ∈ p.domain)
    (A : Cloud) (f : r.labels j (X \ A)) :
    r.ChannelOK j p (z,X \ A,f) := by
  refine ⟨hz,fun a ha b hb => hx.1 _ (Finset.mem_sdiff.mp ha).1 _ (Finset.mem_sdiff.mp hb).1,
    fun a ha => hx.2 _ (Finset.mem_sdiff.mp ha).1,?_⟩
  intro i hi hi'
  obtain ⟨x,h,e⟩ := f.property.2.1 i ⟨hi,hi'⟩
  exact ⟨x,h,e.symm⟩

lemma refill_support (a : Params) (U : Correction) {ν : Channel} {D : Cloud}
    (h : (run a U).refill j p ν D ≠ 0) : ∀ x ∈ D, x.1 ∈ p.domain := by
  by_contra! bad
  obtain ⟨x,hx,hn⟩ := bad
  have : IsEmpty (completions a j p ν D false) :=
    ⟨fun f => hn (f.property.2.2.2.1 x hx).1⟩
  apply h
  change refill a (run a U).spacing j p ν D = 0
  unfold refill weight
  dsimp only
  simp only [tsum_empty,max_self]

def Constant (r : Run) (j : ℕ) (p : Period) (f : Test) (b : ℝ≥0∞) :=
  ∀ X, r.sectorOK j p X → ∀ c, f X c = b

lemma refill_one {f : Test} (h : Constant r j p f 1)
    (hs : ∀ ν D, r.refill j p ν D ≠ 0 → ∀ x ∈ D, x.1 ∈ p.domain)
    (ν : Channel) (hc : r.ChannelOK j p ν) (n : ℕ) :
    (integrate (r.a.topBit j+1) (r.polygon j p ν) fun D =>
      ENNReal.ofReal (r.refill j p ν D * r.gamma j p ν D * Real.exp (r.localH j p ν D)) *
      f (ν.2.1 ∪ D) (n + D.card)) = r.Zn j p ν := by
  let H := fun D => ENNReal.ofReal
    (r.refill j p ν D * r.gamma j p ν D * Real.exp (r.localH j p ν D))
  have e (D : Cloud) (hD : ∀ x ∈ D, ∀ i ∈ x.2, i < r.a.topBit j+1) :
      H D * f (ν.2.1 ∪ D) (n + D.card) = H D := by
    by_cases z : r.refill j p ν D = 0
    · simp [H,z]
    by_cases g : separated p r.a.η (ν.2.1 ∪ D) ∧ Disjoint ν.2.1 D
    · rw [h _ ⟨g.1,?_⟩,mul_one]
      intro x hx
      rcases Finset.mem_union.mp hx with u|u
      · exact hc.2.2.1 _ u
      · exact ⟨hs _ _ z _ u,fun i hi => Nat.le_of_lt_succ (hD _ u i hi)⟩
    simp [H,Run.gamma,g]
  exact le_antisymm (integrate_mono fun D hD => (e D hD).le)
    (integrate_mono fun D hD => (e D hD).ge)

theorem attempt_one (cold : r.a.Cold) (hp : r.a.radius j ≤ p.L)
    (lo : r.a.minL j ≤ p.L) (g : Gates r j) (four : r.Four j)
    (hu : ∀ ν A, 0 ≤ r.old j p ν A)
    (hs : ∀ ν D, r.refill j p ν D ≠ 0 → ∀ x ∈ D, x.1 ∈ p.domain)
    {f : Test} (h : Constant r j p f 1) : Constant r j p (attempt r p j f) 1 := by
  intro X hx c
  unfold attempt
  have z : ENNReal.ofReal p.area ≠ 0 := (ENNReal.ofReal_pos.mpr p.area_pos).ne'
  refine Eq.trans ?_ (ENNReal.inv_mul_cancel z ENNReal.ofReal_ne_top)
  apply congrArg
  conv_rhs => rw [← p.domain_volume,← setLIntegral_one]
  refine lintegral_congr_ae ?_
  filter_upwards [ae_restrict_mem p.domain_measurable] with y hy
  obtain ⟨n,s⟩ := (g p lo X hx).2.2.2 hp y hy
  have b : 0 < 1 + r.prelim j p y X := by linarith
  have eq : ENNReal.ofReal (1/(1+r.prelim j p y X)) +
      ∑ A ∈ X.powerset, ∑' u : r.labels j (X \ A), ENNReal.ofReal (r.old j p (y,X \ A,u) A)
      = 1 := by
    have e : 1/(1+r.prelim j p y X) + (∑ A ∈ X.powerset, ∑' u : r.labels j (X \ A),
        r.old j p (y,X \ A,u) A) = 1 := by
      rw [s,← add_div,div_self b.ne']
    have v (A : Cloud) : 0 ≤ ∑' u : r.labels j (X \ A), r.old j p (y,X \ A,u) A :=
      tsum_nonneg fun _ => hu _ _
    have t := congrArg ENNReal.ofReal e
    rw [ENNReal.ofReal_add (by positivity) (Finset.sum_nonneg fun A _ => v A),
      ENNReal.ofReal_sum_of_nonneg (fun A _ => v A),ENNReal.ofReal_one] at t
    refine Eq.trans ?_ t
    congr 1
    refine Finset.sum_congr rfl fun A _ => ?_
    have := labels_finite r j (X \ A)
    let _ := Fintype.ofFinite (r.labels j (X \ A))
    rw [tsum_fintype,tsum_fintype,ENNReal.ofReal_sum_of_nonneg (fun _ _ => hu _ _)]
  rw [h X hx c,mul_one]
  refine Eq.trans ?_ eq
  congr 1
  refine Finset.sum_congr rfl fun A _ => tsum_congr fun u => ?_
  let ν : Channel := (y,X \ A,u)
  have ok : r.ChannelOK j p ν := channel hx hy A u
  dsimp only
  erw [refill_one h hs ν ok (c + A.card),ENNReal.ofReal_mul (hu _ _),mul_assoc]
  rcases (hu ν A).eq_or_lt with e|e
  · rw [← e,ENNReal.ofReal_zero,zero_mul]
  have w := four p hp ν ok
  rw [cutoff_exact cold w.2.1 (w.2.2.2.1 ⟨A,e⟩),mul_one]

lemma poisson (x : ℝ) (hx : 0 ≤ x) :
    ∑' n : ℕ, ENNReal.ofReal (Real.exp (-x)*x^n/n.factorial) = 1 := by
  simp only [mul_div_assoc,ENNReal.ofReal_mul (Real.exp_pos _).le,ENNReal.tsum_mul_left]
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => by positivity) (Real.summable_pow_div_factorial x)]
  have e : ∑' n : ℕ, x^n/n.factorial = Real.exp x := by
    rw [Real.exp_eq_exp_ℝ,NormedSpace.exp_eq_tsum_div]
  rw [e,← ENNReal.ofReal_mul (Real.exp_pos _).le,← Real.exp_add,neg_add_cancel,
    Real.exp_zero,ENNReal.ofReal_one]

theorem jump_one (hb : 0 < r.a.β) (hk : 0 < r.a.κ)
    (step : ∀ f, Constant r j p f 1 → Constant r j p (attempt r p j f) 1)
    {f : Test} (h : Constant r j p f 1) : Constant r j p (jump r p j f) 1 := by
  intro X hx c
  have e (n : ℕ) : Constant r j p ((attempt r p j)^[n] f) 1 := by
    induction n with
    | zero => exact h
    | succ n ih => rw [Function.iterate_succ_apply']; exact step _ ih
  have := p.area_pos
  simp only [jump,fun n => e n X hx c,mul_one]
  exact poisson _ (by positivity)

end Orient.Evo
