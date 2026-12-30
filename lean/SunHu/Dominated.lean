import SunHu.ExteriorLimit

/-! Two dominated convergence steps for the Gibbs kernel. First work
within an injective sector. Then sum over all sector sizes. -/
open LJ LJ.Local LJ.Low LJ.LowStatement SunHu.Cutoff MeasureTheory Filter Topology Set Real
open scoped ENNReal Classical
noncomputable section
namespace SunHu.Spec

variable {p : Powers} {X : Config} {β μ : ℝ} {z : Plane} {L : ℝ}

def sector (p : Powers) (β μ : ℝ) (D : Set Plane) (A : Set Config)
    (ξ : Config) (k : ℕ) :=
  ∫⁻ x in univ.pi (fun _ : Fin k => D),
    LowStatement.boltz p.m p.n β μ ξ x * A.indicator 1 (ξ.add x)

theorem series_bound {V K : ℝ≥0∞} (v : V ≠ ⊤) (t : K ≠ ⊤) :
    (∑' k : ℕ, (k.factorial:ℝ≥0∞)⁻¹ * (K * V^k)) ≠ ⊤ := by
  have e (k : ℕ) : (k.factorial:ℝ≥0∞)⁻¹ * (K*V^k) =
      K * ENNReal.ofReal (V.toReal^k/(k.factorial:ℝ)) := by
    rw [div_eq_inv_mul,ENNReal.ofReal_mul (by positivity),
      ENNReal.ofReal_inv_of_pos (by positivity),ENNReal.ofReal_pow (by positivity),
      ENNReal.ofReal_natCast,ENNReal.ofReal_toReal v,mul_left_comm]
  simp_rw [e]
  rw [ENNReal.tsum_mul_left]
  exact ENNReal.mul_ne_top t (Real.summable_pow_div_factorial V.toReal).tsum_ofReal_ne_top

theorem sector_convergence (h : Decays p X) (hl : 0 < L) (hb : 0 < β) (μ : ℝ)
    (z : Plane) {A : Set Config} (ha : A ∈ cylinders) :
    let D := Local.square z L
    let f := fun Y => fun k : ℕ => (k.factorial:ℝ≥0∞)⁻¹*sector p β μ D A (Y.out D) k
    (∑' k, f X k) ≠ ⊤ ∧
      Tendsto (fun H => ∑' k, f (trim X H) k) atTop (𝓝 (∑' k, f X k)) := by
  intro D f
  obtain ⟨K,kt,kb⟩ := dominates h (z:=z) hl hb μ
  have v : volume D ≠ ⊤ := by unfold D; rw [volume_square z hl.le]; finiteness
  let B := fun k : ℕ => (k.factorial:ℝ≥0∞)⁻¹*(K*(volume D)^k)
  let F (Y : Config) (k : ℕ) (x : Fin k → Plane) :=
    LowStatement.boltz p.m p.n β μ (Y.out D) x * A.indicator 1 ((Y.out D).add x)
  let M (k : ℕ) : Measure (Fin k → Plane) := volume.restrict (univ.pi fun _ => D)
  have m (Y k) : Measurable (F Y k) :=
    (boltz_section p β μ _ _).mul ((measurable_one.indicator ha.1).comp (add_section _ _))
  have ba {Y : Config} (sub : Y.1 ⊆ X.1) (k : ℕ) :
      F Y k ≤ᵐ[M k] fun _ => K := by
    refine (ae_restrict_iff' (MeasurableSet.univ_pi (fun _ => measurableSet_square z L))).mpr ?_
    filter_upwards [Local.ae_injective k] with x hi i
    have a := kb (Y.out D) (fun _ b => sub b.1) k x hi (fun j => i j (mem_univ _))
    change F Y k x ≤ K
    unfold F
    by_cases e : (Y.out D).add x ∈ A
    · rw [indicator_of_mem e,Pi.one_apply,mul_one]
      exact a
    · rw [indicator_of_notMem e,mul_zero]
      exact zero_le
  have const (k : ℕ) : (∫⁻ _x, K ∂M k) = K * volume D^k := by
    simp [M,volume_pi_pi]
  have le {Y : Config} (sub : Y.1 ⊆ X.1) (k : ℕ) : f Y k ≤ B k :=
    mul_le_mul_right ((lintegral_mono_ae (ba sub k)).trans (const k).le) _
  have tr (H : ℕ) : (trim X H).1 ⊆ X.1 := fun _ h => h.1
  have lim (k : ℕ) : Tendsto (fun H => f (trim X H) k) atTop (𝓝 (f X k)) := by
    apply ENNReal.Tendsto.const_mul _ (Or.inr (ENNReal.inv_ne_top.mpr (by positivity)))
    apply tendsto_lintegral_of_dominated_convergence (μ:=M k) (F:=fun H => F (trim X H) k)
      (f:=F X k) (fun _ => K) (fun _ => m _ _) (fun H => ba (tr H) k)
    · rw [const]
      finiteness
    · refine ae_of_all _ fun x => ?_
      have c := ENNReal.Tendsto.mul_const (boltz_limit h D β μ x)
        (b:=A.indicator (1:Config → ℝ≥0∞) ((X.out D).add x)) (Or.inr (by
          by_cases e : (X.out D).add x ∈ A <;> simp [e]))
      apply c.congr'
      filter_upwards [event_limit ha X D x] with H a
      unfold F
      simp only [indicator,a,Pi.one_apply]
  have t := series_bound v kt
  refine ⟨ne_top_of_le_ne_top t (ENNReal.tsum_le_tsum (le (Y:=X) Subset.rfl)),?_⟩
  have u := tendsto_lintegral_of_dominated_convergence (μ:=Measure.count)
    (F:=fun H => f (trim X H)) (f:=f X) B (fun _ => measurable_of_countable _)
    (fun H => ae_of_all _ (le (tr H))) (by rw [MeasureTheory.lintegral_count]; exact t) (ae_of_all _ lim)
  simpa only [MeasureTheory.lintegral_count] using u



theorem law_limit (h : Decays p X) (hl : 0 < L) (hb : 0 < β) (μ : ℝ)
    (z : Plane) {A : Set Config} (ha : A ∈ cylinders) :
    let D := Local.square z L
    let f := fun Y : Config => law p β μ D (Y.out D) A
    f X ≠ ⊤ ∧ Tendsto (fun H => f (trim X H)) atTop (𝓝 (f X)) := by
  intro D f
  have m (Y : Config) : f Y = ENNReal.ofReal (exp (-(volume D).toReal)) *
      ∑' k : ℕ, (k.factorial:ℝ≥0∞)⁻¹ * sector p β μ D A (Y.out D) k := by
    unfold f
    rw [←lintegral_indicator_one ha.1,expectation _ _ _ _ _ (measurable_one.indicator ha.1)]
    rfl
  obtain ⟨fin,lim⟩ := sector_convergence h hl hb μ z ha
  simp_rw [m]
  exact ⟨ENNReal.mul_ne_top ENNReal.ofReal_ne_top fin,
    ENNReal.Tendsto.const_mul lim (Or.inr ENNReal.ofReal_ne_top)⟩

theorem prob_limit (h : Decays p X) (hl : 0 < L) (hb : 0 < β) (μ : ℝ)
    (z : Plane) {A : Set Config} (ha : A ∈ cylinders) :
    let D := Local.square z L
    Tendsto (fun H => truncated p β μ D A H X) atTop (𝓝 (prob p β μ D A X)) := by
  intro D
  let Z := fun Y : Config => partOut p.m p.n β μ D (Y.out D)
  have a : univ ∈ cylinders := ⟨MeasurableSet.univ,0,fun _ _ _ => Iff.rfl⟩
  have e := law_limit h hl hb μ z a
  simp only [total] at e
  have lim : Tendsto (fun H => Z (trim X H)) atTop (𝓝 (Z X)) := e.2
  have fin : Z X ≠ ⊤ := e.1
  have pos : Z X ≠ 0 := ((ENNReal.ofReal_pos.mpr (exp_pos _)).trans_le
    (GB.partOut_ge p.m p.n β μ D (X.out D))).ne'
  obtain ⟨_,l⟩ := law_limit h hl hb μ z ha
  have v := ENNReal.Tendsto.mul (tendsto_inv_iff.mpr lim)
    (Or.inl (ENNReal.inv_ne_zero.mpr fin)) l (Or.inr (ENNReal.inv_ne_top.mpr pos))
  have r : Tendsto (fun H => kernel p β μ D (trim X H) A) atTop
      (𝓝 (kernel p β μ D X A)) := by
    simp only [kernel,Measure.smul_apply,smul_eq_mul]
    exact v
  exact (ENNReal.tendsto_toReal (finite p β μ D A X).ne).comp r

theorem truncation {P : Measure Config} (d : ∀ᵐ X ∂P, Decays p X)
    (hb : 0 < β) (μ : ℝ) : Truncation P p β μ :=
  fun z _ hl _ a => d.mono fun _ h => prob_limit h hl hb μ z a

end SunHu.Spec

