import Orient.External

/-! A common symmetric proposal, with conditionally independent Metropolis decisions. -/
open MeasureTheory Set Filter
open scoped ENNReal
noncomputable section
namespace Orient.Couple
variable {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]

def weighted (μ : Measure X) (p : X → ℝ) :=
  μ.withDensity fun x => ENNReal.ofReal (p x)

def branch (μ : Measure X) (p : X → ℝ) (T : X → X) :=
  (weighted μ p).map T + weighted μ (fun x => 1 - p x)

def avg (p : X → ℝ) (T : X → X) (f : X → ℝ) (x : X) :=
  p x * f (T x) + (1 - p x) * f x

variable {p : X → ℝ} {T : X → X} {μ : Measure X}

lemma weighted_map (μ : Measure X) {g : X → Y} {q : Y → ℝ}
    (hg : Measurable g) (hq : Measurable q) :
    (weighted μ (fun x => q (g x))).map g = weighted (μ.map g) q := by
  ext s hs
  simp only [weighted, Measure.map_apply hg hs, withDensity_apply _ hs,
    withDensity_apply _ (hg hs), setLIntegral_map hs hq.ennreal_ofReal hg]

lemma weighted_split (μ : Measure X) (hp : Measurable p) (h : ∀ x, p x ∈ Icc (0:ℝ) 1) :
    weighted μ p + weighted μ (fun x => 1 - p x) = μ := by
  unfold weighted
  rw [← withDensity_add_left hp.ennreal_ofReal]
  convert! withDensity_one (μ := μ) using 2
  funext x
  simp only [Pi.add_apply, Pi.one_apply, ← ENNReal.ofReal_add (h x).1 (sub_nonneg.mpr (h x).2),
    add_sub_cancel, ENNReal.ofReal_one]

lemma branch_same {g : X → Y} (hg : Measurable g) (ht : Measurable T)
    (he : g ∘ T = g) (hp : Measurable p) (h : ∀ x, p x ∈ Icc (0:ℝ) 1) :
    (branch μ p T).map g = μ.map g := by
  unfold branch
  rw [Measure.map_add _ _ hg, Measure.map_map hg ht, he, ← Measure.map_add _ _ hg,
    weighted_split _ hp h]

lemma branch_proj {g : X → Y} {q : Y → ℝ} {S : Y → Y}
    (hg : Measurable g) (ht : Measurable T) (hs : Measurable S)
    (he : g ∘ T = S ∘ g) (hq : Measurable q) :
    (branch μ (fun x => q (g x)) T).map g = branch (μ.map g) q S := by
  unfold branch
  rw [Measure.map_add _ _ hg, Measure.map_map hg ht, he, ← Measure.map_map hs hg,
    weighted_map μ hg hq, weighted_map μ hg (show Measurable fun x => 1 - q x by fun_prop)]

lemma branch_integral (hp : Measurable p) (h : ∀ x, p x ∈ Icc (0:ℝ) 1)
    (ht : Measurable T) {f : X → ℝ} (hf : Measurable f)
    (hi : Integrable f (branch μ p T)) :
    Integrable (avg p T f) μ ∧ (∫ x, f x ∂branch μ p T) = ∫ x, avg p T f x ∂μ := by
  obtain ⟨ha,hb⟩ := integrable_add_measure.mp hi
  have hp' : Measurable (fun x => 1 - p x) := by fun_prop
  have h₁ : Integrable (fun x => p x * f (T x)) μ := by
    have h' := (integrable_map_measure hf.aestronglyMeasurable ht.aemeasurable).mp ha
    rw [weighted, integrable_withDensity_iff_integrable_smul' hp.ennreal_ofReal
      (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)] at h'
    simpa only [Function.comp_apply, ENNReal.toReal_ofReal (h _).1, smul_eq_mul] using h'
  have h₂ : Integrable (fun x => (1-p x) * f x) μ := by
    rw [weighted, integrable_withDensity_iff_integrable_smul' hp'.ennreal_ofReal
      (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)] at hb
    simpa only [ENNReal.toReal_ofReal (sub_nonneg.mpr (h _).2), smul_eq_mul] using hb
  refine ⟨h₁.add h₂, ?_⟩
  rw [branch, integral_add_measure ha hb, integral_map ht.aemeasurable hf.aestronglyMeasurable,
    weighted, weighted, integral_withDensity_eq_integral_toReal_smul hp.ennreal_ofReal
      (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top),
    integral_withDensity_eq_integral_toReal_smul hp'.ennreal_ofReal
      (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  simp only [avg, ENNReal.toReal_ofReal (h _).1,
    ENNReal.toReal_ofReal (sub_nonneg.mpr (h _).2), smul_eq_mul, integral_add h₁ h₂]

variable {d e : ℕ} {K : Vec d → ℝ} {L : Vec e → ℝ}
  {P : Measure (Vec d)} {Q : Measure (Vec e)} {J : Measure (Vec d × Vec e)}

def accept (K : Vec d → ℝ) (v x : Vec d) := min 1 (Real.exp (K x - K (x+v)))

lemma accept_mem (K : Vec d → ℝ) (v x : Vec d) : accept K v x ∈ Icc (0:ℝ) 1 :=
  ⟨le_min zero_le_one (Real.exp_pos _).le, min_le_left _ _⟩

lemma cont_accept (hk : Continuous K) (v : Vec d) : Continuous (accept K v) := by
  unfold accept
  fun_prop

lemma balance (hk : Continuous K) (hp : Boltzmann K P) (v : Vec d) :
    (weighted P (accept K v)).map (fun x => x+v) = weighted P (accept K (-v)) := by
  obtain ⟨_, Z, hZ, rfl⟩ := hp
  let ρ := fun x => Real.exp (-K x) / Z
  let m := fun v x => min (ρ x) (ρ (x+v))
  have hw (u : Vec d) : weighted (weighted volume ρ) (accept K u) = weighted volume (m u) := by
    unfold weighted
    rw [← withDensity_mul _ (show Measurable ρ by unfold ρ; fun_prop).ennreal_ofReal
      (cont_accept hk u).measurable.ennreal_ofReal]
    congr 1
    funext x
    have hr : 0 < ρ x := div_pos (Real.exp_pos _) hZ
    rw [Pi.mul_apply, ← ENNReal.ofReal_mul hr.le, accept, mul_min_of_nonneg _ _ hr.le, mul_one]
    simp only [m, ρ, div_mul_eq_mul_div, ← Real.exp_add]
    ring_nf
  change (weighted (weighted volume ρ) _).map _ = weighted (weighted volume ρ) _
  rw [hw, hw, show m v = fun x => m (-v) (x+v) by funext x; simp [m, min_comm]]
  rw [weighted_map volume (show Measurable fun x => x+v by fun_prop)
    (show Measurable (m (-v)) by unfold m ρ; fun_prop), (measurePreserving_add_right volume v).map_eq]

def move (K : Vec d → ℝ) (P : Measure (Vec d)) (v : Vec d) :=
  branch P (accept K v) (fun x => x+v)

lemma move_add (hk : Continuous K) (hp : Boltzmann K P) (v : Vec d) :
    move K P v + move K P (-v) = P + P := by
  unfold move branch
  rw [balance hk hp, balance hk hp, neg_neg]
  have ha := weighted_split P (cont_accept hk v).measurable (accept_mem K v)
  have hb := weighted_split P (cont_accept hk (-v)).measurable (accept_mem K (-v))
  conv_rhs => lhs; rw [← ha]
  conv_rhs => rhs; rw [← hb]
  ac_rfl

def proposal (K : Vec d → ℝ) (L : Vec e → ℝ) (J : Measure (Vec d × Vec e))
    (v : Vec d) (w : Vec e) :=
  branch (branch J (fun z => accept K v z.1) (fun z => (z.1+v,z.2)))
    (fun z => accept L w z.2) (fun z => (z.1,z.2+w))

lemma proposal_coupled (hk : Continuous K) (hl : Continuous L) (hj : Coupled P Q J)
    (v : Vec d) (w : Vec e) : Coupled (move K P v) (move L Q w) (proposal K L J v w) := by
  unfold proposal move
  have h₁ := (cont_accept hk v).measurable
  have h₂ := (cont_accept hl w).measurable
  constructor
  · rw [branch_same (T := fun z : Vec d × Vec e => (z.1,z.2+w)) (p := fun z => accept L w z.2)
        measurable_fst (by fun_prop) rfl (h₂.comp measurable_snd)
        (fun z => accept_mem _ _ _),
      branch_proj (S := fun x => x+v) (T := fun z => (z.1+v,z.2))
        measurable_fst (by fun_prop) (by fun_prop) rfl h₁, hj.1]
  · rw [branch_proj (S := fun x => x+w) (T := fun z => (z.1,z.2+w))
        measurable_snd (by fun_prop) (by fun_prop) rfl h₂,
      branch_same (T := fun z : Vec d × Vec e => (z.1+v,z.2)) (p := fun z => accept K v z.1)
        measurable_snd (by fun_prop) rfl (h₁.comp measurable_fst)
        (fun z => accept_mem _ _ _), hj.2]

end Orient.Couple
