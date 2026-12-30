import Orient.Swap.Localization

/-! §8. Recover the prescribed channel at the identity and compare a
restricted integral with its polygon integral, even for a nonmeasurable test. -/
noncomputable section
open LJ LJ.Local Set MeasureTheory Filter Orient.Concrete
open scoped Classical ENNReal
namespace Orient.Swap

lemma period_unique {p : Period} {x y : Plane} (hx : x ∈ p.domain)
    (hy : y ∈ p.domain) {v : Lattice} (e : x = y + p.shift v) : x = y := by
  obtain ⟨s,hs,t,ht,rfl⟩ := hx
  obtain ⟨a,ha,b,hb,rfl⟩ := hy
  have eq := congrArg (rotP p.angle).symm e
  simp only [Period.shift,map_add,map_smul,LinearIsometryEquiv.symm_apply_apply] at eq
  have x := congrArg (fun x : Plane => x 0) eq
  have y := congrArg (fun x : Plane => x 1) eq
  simp [triPoint] at x y
  have d : t - b = (v.2 : ℝ) := by
    have := p.pos
    apply mul_left_cancel₀ (by positivity : Real.sqrt 3 * p.L ≠ 0)
    linarith
  have f : s - a = (v.1 : ℝ) := by
    apply mul_left_cancel₀ p.pos.ne'
    linarith [congrArg (p.L * ·) d]
  have z (u w : ℝ) (hu : u ∈ Ico (0:ℝ) 1) (hw : w ∈ Ico (0:ℝ) 1)
      (i : ℤ) (hi : u-w = i) : u = w := by
    have l : -1 < i := by exact_mod_cast (show (-1:ℝ) < i by linarith [hu.1,hw.2])
    have r : i < 1 := by exact_mod_cast (show (i:ℝ) < 1 by linarith [hw.1,hu.2])
    rw [show i = 0 by omega,Int.cast_zero] at hi
    exact sub_eq_zero.mp hi
  rw [z _ _ hs ha _ f,z _ _ ht hb _ d]

lemma wrap_id {p : Period} {x : Plane} (hx : x ∈ p.domain) : p.wrap x = x := by
  unfold Period.wrap
  split
  · next h =>
      obtain ⟨v,hv⟩ := h.choose_spec.2
      exact (period_unique hx h.choose_spec.1 hv).symm
  rfl

lemma move_id {p : Period} {X : Cloud} (h : ∀ x ∈ X, x.1 ∈ p.domain) :
    Run.move p id X = X := by
  unfold Run.move
  refine (Finset.image_congr (g := id) ?_).trans Finset.image_id
  exact fun x hx => Prod.ext (wrap_id (h x hx)) rfl

variable {r : Run} {j : ℕ} {p : Period} {z : Plane} {C D X : Cloud}

lemma sector_sub (hx : r.sectorOK j p X) (h : C ⊆ X) : r.sectorOK j p C :=
  ⟨fun _ hu _ hv => hx.1 _ (h hu) _ (h hv),fun _ hu => hx.2 _ (h hu)⟩

lemma label_channel (hz : z ∈ p.domain) (hc : r.sectorOK j p C) (f : r.labels j C) :
    r.ChannelOK j p (z,C,f.val) := by
  refine ⟨hz,hc.1,hc.2,fun i hi hi' => ?_⟩
  obtain ⟨x,hx,e⟩ := f.property.2.1 i ⟨hi,hi'⟩
  exact ⟨x,hx,e.symm⟩

lemma coeff_id (hc : r.sectorOK j p C) (hd : r.sectorOK j p D)
    (f : r.labels j C) (A : Cloud) (z : Plane) (t : ℝ) :
    let ν : Channel := (z,C,f.val)
    r.coeff j p z t C D f A id =
    if ∀ a ∈ A, a.1 ∈ r.polygon j p ν then
      r.a.κ*r.a.β*r.old j p ν A * r.cutoff j (r.Zn j p ν) * r.refill j p ν D *
        r.gamma j p ν A * Real.exp (r.localH j p ν D -
          t*(r.exitRate j p (C ∪ A) - r.exitRate j p (C ∪ D)))
    else 0 := by
  have l : (fun i => if i ∈ r.band j then p.wrap (id (f.val i)) else 0) = f.val := by
    ext1 i
    by_cases hi : i ∈ r.band j
    · obtain ⟨x,hx,e⟩ := f.property.2.1 i hi
      rw [ite_eq_left hi,id_eq,e,wrap_id (hc.2 _ hx).1]
    rw [ite_eq_right hi,f.property.2.2 _ hi]
  simp only [Run.coeff,move_id (fun x hx => (hc.2 x hx).1),
    move_id (fun x hx => (hd.2 x hx).1),l]

lemma mass_cut {k : ℕ} {S B : Set Plane} {f g : Cloud → ℝ≥0∞}
    (h : ∀ A, f A ≤ if ∀ a ∈ A, a.1 ∈ B then g A else 0) :
    integrate k S f ≤ integrate k B g := by
  refine ENNReal.tsum_le_tsum fun n => mul_le_mul_right ?_ _
  let T := univ.pi (fun _ : Fin n => B)
  let Y := fun (x : Fin n → Plane) (σ : Fin n → Fin k → Bool) =>
    Finset.univ.image fun i => (x i,(Finset.univ.filter (fun b => σ i b)).image Fin.val)
  let F := fun x => ∑ σ, g (Y x σ)
  refine (lintegral_mono (g := T.indicator F) ?_).trans
    ((lintegral_mono' Measure.restrict_le_self le_rfl).trans (lintegral_indicator_le F T))
  intro x
  by_cases hx : x ∈ T
  · rw [Set.indicator_of_mem hx]
    refine Finset.sum_le_sum fun σ _ => (h _).trans ?_
    split
    · exact le_rfl
    exact bot_le
  rw [Set.indicator_of_notMem hx]
  refine le_of_eq (Finset.sum_eq_zero fun σ _ => ?_)
  have out : ¬ ∀ a ∈ Y x σ, a.1 ∈ B := fun e =>
    hx (fun i _ => e _ (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩))
  exact nonpos_iff_eq_zero.mp ((h _).trans (by rw [ite_eq_right out]))

lemma mass_plus (k : ℕ) (B : Set Plane) (f : Cloud → ℝ≥0∞) (b : ℝ≥0∞) :
    integrate k B (fun A => f A + b) = integrate k B f + integrate k B (fun _ => b) := by
  unfold integrate
  rw [← ENNReal.tsum_add]
  refine tsum_congr fun n => ?_
  simp only [Finset.sum_add_distrib,lintegral_add_right _ measurable_const,mul_add]

lemma cutoff_pos (r : Run) (j : ℕ) (Z : ℝ≥0∞) : 0 ≤ r.cutoff j Z := by
  unfold Run.cutoff
  split
  · exact le_rfl
  exact div_nonneg (step_range _).1 ENNReal.toReal_nonneg

lemma cutoff_eq {ν : Channel} (cold : r.a.Cold) (four : r.Four j) (hp : r.a.radius j ≤ p.L)
    (ok : r.ChannelOK j p ν) (old : ∃ A, 0 < r.old j p ν A) :
    r.cutoff j (r.Zn j p ν) = (r.Zn j p ν).toReal⁻¹ ∧ 0 < r.Zn j p ν := by
  obtain ⟨_,finite,_,lower,_⟩ := four p hp ν ok
  have h := (ENNReal.ofReal_le_iff_le_toReal finite).mp (lower old)
  have pos := (Real.exp_pos _).trans_le h
  have b := Real.log_le_log (Real.exp_pos _) h
  rw [Real.log_exp] at b
  have cost : 0 < r.refillCost j := by
    have := cold.1
    have := cold.2.1
    unfold Run.refillCost
    positivity
  have z := (ENNReal.toReal_pos_iff.mp pos).1
  refine ⟨?_,z⟩
  rw [Run.cutoff,ite_eq_right z.ne',step_one ((one_le_div cost).mpr (by linarith)),one_div]

lemma cutoff_ratio {ν : Channel} (ratio : r.Ratio j) (hp : r.a.radius j ≤ p.L)
    (ok : r.ChannelOK j p ν) (fin : r.Zn j p ν ≠ ⊤) :
    ENNReal.ofReal (r.cutoff j (r.Zn j p ν))*r.Zo j p ν ≤
      ENNReal.ofReal (Real.exp (-r.a.c₃*r.a.β - r.a.c₄*r.a.β*(j+1))) := by
  refine (mul_le_mul_right (ratio p hp ν ok) _).trans ?_
  rw [mul_left_comm]
  apply mul_le_of_le_one_right'
  generalize r.Zn j p ν = Z at *
  by_cases hz : Z = 0
  · simp [hz]
  have e := ENNReal.toReal_pos hz fin
  rw [Run.cutoff,ite_eq_right hz,← ENNReal.ofReal_toReal fin,
    ENNReal.toReal_ofReal e.le,← ENNReal.ofReal_mul (div_nonneg (step_range _).1 e.le),
    div_mul_cancel₀ _ e.ne']
  exact ENNReal.ofReal_le_one.mpr (step_range _).2

end Orient.Swap
