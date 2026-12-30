import SunHu.PeriodConditional

/-! Uniform conditional error, with the field cutoff fixed first. -/
open LJ LJ.Local LJ.Low LJ.LowStatement SunHu.Cutoff SunHu.Spec
open MeasureTheory Filter Real Topology
open scoped ENNReal Classical
noncomputable section
namespace SunHu.Period

def RatioBound (D : Window) (A : Set Config) (Y : Config) (f : Density)
    (q e : ℝ≥0∞) : Prop :=
  mass D (restrict f Y A) ≤ mass D f*q + mass D f*e ∧
  mass D f*q ≤ mass D (restrict f Y A) + mass D f*e

theorem ratio_easy {D : Window} {A : Set Config} {Y : Config} {f : Density}
    {q e : ℝ≥0∞} (b : q ≤ 1) (u : 1 ≤ e) : RatioBound D A Y f q e := by
  have h : mass D (restrict f Y A) ≤ mass D f := by
    apply mass_mono
    intro k x _ _
    by_cases a : Y.add x ∈ A <;> simp [restrict,a]
  have i := le_mul_of_one_le_right' (a:=mass D f) u
  exact ⟨(h.trans i).trans le_add_self,
    (((mul_le_of_le_one_right' b).trans i).trans le_add_self)⟩

theorem le_card_load {X : Config} {U : Window} (t : X.1 ⊆ U.carrier) :
    Good X := good_finite ((X.2 U.bound).subset fun _ e => ⟨e,U.bounded (t e)⟩)

def totalError (ε M : ℝ) (Y : Config) := ε + load Y/M

theorem compare (p : Powers) {β M ε : ℝ} (bp : 0 < β) (mp : 0 < M)
    (ep : 0 < ε) (μ : ℝ) {D : Window} {z : Plane} {L : ℝ} (lp : 0 < L)
    (eq : D.carrier = Local.square z L) :
    ∀ᶠ H : ℕ in atTop, ∀ c : Cell, (H:ℝ) ≤ c.R → ∀ U : Window, Division c.W U D →
      ∀ Y : Config, Y.1 ⊆ U.carrier → ∀ A : Set Config, MeasurableSet A →
      (∀ X Z, Agrees H X Z → (X ∈ A ↔ Z ∈ A)) →
      RatioBound D A Y (newD p c.R β μ U Y)
        (kernel p β μ D.carrier (trim Y H) A) (ENNReal.ofReal (totalError ε M Y)) := by
  obtain ⟨C,cp,img⟩ := image_bound p
  obtain ⟨B,b⟩ := gaussian p (z:=z) lp bp M μ
  let K := β * (tailK p*M + (8*M+1)*C)
  let u := fun H : ℕ => K/(H:ℝ)^3
  have conv : Tendsto u atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop ((tendsto_pow_atTop (by decide : (3:ℕ) ≠ 0)).comp tendsto_natCast_atTop_atTop)
  have conv' : Tendsto (fun H => 2*(u H*exp B)*(size D).toReal) atTop (𝓝 0) := by
    simpa only [zero_mul,mul_zero] using (((conv.mul_const (exp B)).const_mul 2).mul_const
      (size D).toReal)
  filter_upwards [conv.eventually (ge_mem_nhds zero_lt_one),conv'.eventually (ge_mem_nhds ep),
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (20:ℝ)),
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (20*D.bound))]
    with H h h' large big c r U d Y sub A a loc
  have q : kernel p β μ D.carrier (trim Y H) A ≤ 1 :=
    (measure_mono (Set.subset_univ _)).trans (mass_le _ _ _ _ _)
  rcases le_total (load Y) M with low|high
  · have t := tailK_pos p
    have un : 0 ≤ u H := by unfold u K; positivity
    have sm : Sectorwise D (fun k x =>
        newD p c.R β μ U Y k x ≤ oldD p β μ (trim Y H) k x + ENNReal.ofReal (u H*exp B) ∧
        oldD p β μ (trim Y H) k x ≤ newD p c.R β μ U Y k x + ENNReal.ofReal (u H*exp B)) := by
      intro k x i hx
      have h₁ (j) : 20*‖x j‖ ≤ H := by
        linarith [mem_closedBall_zero_iff.mp (D.bounded (hx j))]
      have g : |exponent p c.R β μ U Y x - std p β μ (trim Y H) x| ≤ u H * k^2 :=
        exponent_gap bp img cp large r d sub low i hx h₁
      have t := b Y (le_card_load sub) low H k x i (by rw [←eq]; exact hx)
      have l := mul_le_mul_of_nonneg_right h (sq_nonneg (k:ℝ))
      exact ⟨exp_step un (abs_le.mp g).2 (by linarith [(abs_le.mp g).2]),
        exp_step (x:=std p β μ (trim Y H) x) (y:=exponent p c.R β μ U Y x) (t:=(k:ℝ)^2)
          un (by linarith [(abs_le.mp g).1]) (by linarith [sq_nonneg (k:ℝ)])⟩
    have out (x) (hx : x ∈ Y.1) := Set.disjoint_left.mp d.disjoint (sub hx)
    apply mass_ratio Y A (g:=oldD p β μ (trim Y H))
      (fun k x i hx => (sm k x i hx).1) (fun k x i hx => (sm k x i hx).2)
      ENNReal.ofReal_ne_top (mass_empty D (empty_new _ _ _ _ _ _)) q
      (truncated_eq p β μ bp D out (le_card_load sub) a loc)
    have k := ENNReal.ofReal_le_ofReal (show 2*(u H*exp B)*(size D).toReal ≤
      totalError ε M Y from h'.trans (le_add_of_nonneg_right (div_nonneg (load_pos _) mp.le)))
    rw [mul_assoc,two_mul,ENNReal.ofReal_add (by positivity) (by positivity),
      ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_toReal (size_ne _)] at k
    exact k
  · apply ratio_easy q
    rw [←ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (le_add_of_nonneg_of_le ep.le ((one_le_div mp).mpr high))

end SunHu.Period

