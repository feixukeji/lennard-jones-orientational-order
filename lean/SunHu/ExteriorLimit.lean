import SunHu.Stability

/-! Exterior fields and sector domination as the truncation grows. -/
open LJ LJ.Local LJ.Low LJ.LowStatement SunHu.Cutoff MeasureTheory Filter Topology Set Real
open scoped ENNReal Classical
noncomputable section
namespace SunHu.Spec

variable {p : Powers} {k : ℕ} {X Y : Config} {D : Set Plane} {β μ : ℝ}

def trim (X : Config) (H : ℕ) := X.inn (Metric.closedBall 0 H)

theorem summed (h : Decays p X) (z : Plane) :
    Tendsto (fun H => field p (trim X H) z) atTop (𝓝 (field p X z)) := by
  let f (y : Plane) := p.potential ‖z-y‖
  have sm := Decays.vsum X h z
  have g : Summable (X.1.indicator f) := by
    have v : HasSum (f ∘ (Subtype.val : X.1 → Plane)) (field p X z) := sm.hasSum
    exact (hasSum_subtype_iff_indicator.mp v).summable
  let a (H : ℕ) := (trim X H).1.indicator f
  have eq (S : Config) : field p S z = ∑' y, S.1.indicator f y := tsum_subtype S.1 f
  simp_rw [eq]
  apply tendsto_tsum_of_dominated_convergence (f:=a) g.norm
  · intro y
    apply tendsto_const_nhds.congr'
    filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop ‖y‖)] with H hH
    simp only [a,trim,Config.inn_carrier]
    by_cases m : y ∈ X.1 <;> simp [m,hH]
  · refine Eventually.of_forall fun H y => ?_
    by_cases m : y ∈ X.1 <;> by_cases l : ‖y‖ ≤ (H:ℝ) <;>
      simp [a,trim,Config.inn_carrier,m,l]

theorem commute (D : Set Plane) (X : Config) (H : ℕ) :
    (trim X H).out D = trim (X.out D) H := by
  apply Config.ext'
  ext x
  simp [Config.out,Config.inn,trim,and_right_comm]

theorem dout (h : Decays p X) (D : Set Plane) : Decays p (X.out D) :=
  Summable.comp_injective (f:=fun y : X.1 => dcy p.n y.val) h
    (i:=fun y : (X.out D).1 => (⟨y.val,y.2.1⟩ : X.1))
    (fun _ _ e => Subtype.ext (congrArg (fun i : X.1 => i.val) e))

theorem boltz_limit (h : Decays p X) (D : Set Plane) (β μ : ℝ) (x : Fin k → Plane) :
    Tendsto (fun H => LowStatement.boltz p.m p.n β μ ((trim X H).out D) x) atTop
      (𝓝 (LowStatement.boltz p.m p.n β μ (X.out D) x)) := by
  have t : Tendsto (fun H => outerV p.m p.n x ((trim X H).out D)) atTop
      (𝓝 (outerV p.m p.n x (X.out D))) := by
    simp only [commute]
    simp only [outerV,dist_eq_norm]
    apply tendsto_finsetSum
    exact fun i _ => summed (dout h D) (x i)
  exact (ENNReal.continuous_ofReal.tendsto _).comp
    (((t.const_add _).sub_const _).const_mul (-β)).rexp

theorem smaller (h : Decays p X) (inc : Y.1 ⊆ X.1) : Decays p Y :=
  Summable.comp_injective (f:=fun y : X.1 => dcy p.n y.val) h
    (i:=Set.inclusion inc) (Set.inclusion_injective inc)

def tailSum (p : Powers) (X : Config) := ∑' y : X.1, dcy p.n y.val

theorem field_threshold (p : Powers) {R : ℝ} (hr : 0 ≤ R) (M : ℝ) :
    ∃ C : ℝ, ∀ X : Config, Decays p X → tailSum p X ≤ M → ∀ Y : Config, Y.1 ⊆ X.1 → ∀ z, ‖z‖ ≤ R → -C ≤ field p Y z := by
  obtain ⟨B,b,g⟩ := GB.V_ge p.n_gt p.hm
  let F := B*(1+R)^p.n
  have a : 0 < F := by unfold F; positivity
  refine ⟨F*M,?_⟩
  intro X h bd Y i z m
  have r := smaller h i
  have l : (∑' y : Y.1, dcy p.n y.val) ≤ ∑' y : X.1, dcy p.n y.val :=
    Summable.tsum_le_tsum_of_inj (Set.inclusion i) (Set.inclusion_injective i)
      (fun _ _ => (dcy_pos _ _).le) (fun _ => le_rfl) r h
  apply (neg_le_neg (mul_le_mul_of_nonneg_left (l.trans bd) a.le)).trans
  have j (y : Y.1) : -(F*dcy p.n y.val) ≤ p.potential ‖z-y.val‖ := by
    apply le_trans _ (g _)
    unfold F
    rw [neg_le_neg_iff,mul_assoc]
    apply mul_le_mul_of_nonneg_left _ b.le
    have e : 1+‖y.val‖ ≤ (1+R)*(1+‖z-y.val‖) := by
      have v := norm_le_norm_sub_add y.val z
      rw [norm_sub_rev] at v
      nlinarith [mul_nonneg hr (norm_nonneg (z-y.val))]
    have u := rpow_le_rpow_of_nonpos (by positivity) e (neg_nonpos.mpr p.n_pos.le)
    rw [Real.mul_rpow (by positivity) (by positivity),Real.rpow_neg (by positivity : 0 ≤ 1+R),
      inv_mul_le_iff₀ (by positivity)] at u
    exact u
  rw [←tsum_mul_left,←tsum_neg]
  exact Summable.tsum_le_tsum j (Summable.mul_left _ r).neg (Decays.vsum Y r z)




theorem uniform_field (h : Decays p X) {R : ℝ} (hr : 0 ≤ R) :
    ∃ C : ℝ, ∀ Y : Config, Y.1 ⊆ X.1 → ∀ z, ‖z‖ ≤ R → -C ≤ field p Y z := by
  obtain ⟨C,b⟩ := field_threshold p hr (tailSum p X)
  exact ⟨C,b X h le_rfl⟩

/-- The bound is independent of the particle count k and the cutoff H.
The factorial in the reference law is left intact. -/
theorem dominates_uniform (p : Powers) (M : ℝ) {z : Plane} {L : ℝ} (hl : 0 < L) (hb : 0 < β) (μ : ℝ) :
    ∃ K : ℝ≥0∞, K ≠ ⊤ ∧ ∀ X : Config, Decays p X → tailSum p X ≤ M → ∀ Y : Config, Y.1 ⊆ X.1 → ∀ k : ℕ,
      ∀ x : Fin k → Plane, Function.Injective x → (∀ i, x i ∈ Local.square z L) →
        LowStatement.boltz p.m p.n β μ Y x ≤ K := by
  obtain ⟨B,_,b⟩ := stable p z hl (u:=1) one_pos
  obtain ⟨C,c⟩ := field_threshold p (R:=2*L+‖z‖) (by positivity) M
  refine ⟨ENNReal.ofReal (exp (β*(B+C+μ)^2)),ENNReal.ofReal_ne_top,?_⟩
  intro X h bd Y sub k x inj inside
  have t (i : Fin k) (_ : i ∈ Finset.univ) :
      -C ≤ ∑' y : Y.1, Gen.V p.m p.n (dist (x i) y.val) := by
    simp only [dist_eq_norm]
    apply c X h bd Y sub
    exact (norm_le_norm_sub_add _ _).trans (add_le_add_left
      (mem_closedBall_iff_norm.mp (square_subset_ball z L (inside i))) _)
  have w : k*(-C) ≤ outerV p.m p.n x Y := by
    simpa only [outerV,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] using
      Finset.sum_le_sum t
  have e : -(Gen.energy p.m p.n x + outerV p.m p.n x Y - μ*k) ≤ (B+C+μ)^2 := by
    linarith [b k x inj inside,sq_nonneg ((k:ℝ)-(B+C+μ)),sq_nonneg (k:ℝ),
      sq_nonneg (B+C+μ)]
  apply ENNReal.ofReal_le_ofReal
  apply exp_le_exp.mpr
  rw [neg_mul,←mul_neg]
  exact mul_le_mul_of_nonneg_left e hb.le

theorem dominates (h : Decays p X) {z : Plane} {L : ℝ} (hl : 0 < L) (hb : 0 < β) (μ : ℝ) :
    ∃ K : ℝ≥0∞, K ≠ ⊤ ∧ ∀ Y : Config, Y.1 ⊆ X.1 → ∀ k : ℕ,
      ∀ x : Fin k → Plane, Function.Injective x → (∀ i, x i ∈ Local.square z L) →
        LowStatement.boltz p.m p.n β μ Y x ≤ K := by
  obtain ⟨K,kt,u⟩ := dominates_uniform p (tailSum p X) (z:=z) hl hb μ
  exact ⟨K,kt,u X h le_rfl⟩

theorem event_limit {A : Set Config} (ha : A ∈ cylinders) (X : Config) (D : Set Plane)
    {k : ℕ} (x : Fin k → Plane) :
    ∀ᶠ H : ℕ in atTop, (((trim X H).out D).add x ∈ A ↔ (X.out D).add x ∈ A) := by
  obtain ⟨_,r,h⟩ := ha
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop r)] with H hH
  apply h
  intro y hy
  have b : y ∈ Metric.closedBall (0:Plane) H := mem_closedBall_zero_iff.mpr (hy.trans hH)
  simp only [Config.add,Config.out,trim,Config.inn,mem_union,Set.mem_sdiff,mem_compl_iff]
  tauto

end SunHu.Spec

