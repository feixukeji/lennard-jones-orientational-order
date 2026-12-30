import Orient.PerLim.DLR
import Orient.PerLim.Truncation

/-! Inserting all the copies of a finite configuration. The field before
insertion and the field outside the window after insertion count interactions
with other copies zero and one times, respectively. Their average gives the
factor one half, also for self-interactions. -/
noncomputable section
open MeasureTheory Set Filter Topology LJ LJ.Local LJ.Exp
open scoped ENNReal
namespace Orient.PerLim

structure Fiber (m n β μ : ℝ) (Λ : Set Plane) (R : ℕ) (S : Config)
    (put : Config → Config) (w : Config → ℝ≥0∞) : Prop where
  mp : Measurable put
  mw : Measurable w
  empty : put emp = S
  vacuum : w emp = 1
  clear : Disjoint S.val Λ
  tf : ∀ r, Tf n S r ≠ ⊤
  insert : ∀ {N : ℕ} {x : Fin N → Plane}, Function.Injective x → (∀ i, x i ∈ Λ) →
    let T := put (cf x)
    S.val ⊆ T.val ∧ T.inn Λ = cf x ∧ (Λ ⊆ box R → ib R T = ib R (jn S (cf x))) ∧
    (∀ r, cnt T r ≤ cnt S r + N) ∧
    w (cf x) = ENNReal.ofReal (Real.exp (-β * ((ham m n μ S x + ham m n μ (T.out Λ) x) / 2)))

def Refill (m n β μ : ℝ) (Λ : Set Plane) (R : ℕ) (P : Measure Config) : Prop :=
  ∀ f g : Config → ℝ≥0∞, Measurable f → Measurable g →
    (∀ S put w, Fiber m n β μ Λ R S put w →
      (∫⁻ T, w T * f (put T) ∂mQ Λ) ≤ ∫⁻ T, w T * g (put T) ∂mQ Λ) →
    (∫⁻ T, f T ∂P) ≤ ∫⁻ T, g T ∂P

variable {m n β μ : ℝ} {Λ : Set Plane} {R : ℕ} {S : Config} {put : Config → Config}
    {w : Config → ℝ≥0∞}

lemma Fiber.tf_le (F : Fiber m n β μ Λ R S put w)
    {N : ℕ} {x : Fin N → Plane} (hi : Function.Injective x) (hx : ∀ i, x i ∈ Λ) (r) :
    Tf n (put (cf x)) r ≤ Tf n S r + kap n * N := by
  unfold Tf
  rw [← tsum_kw n r, ← ENNReal.tsum_mul_right, ← ENNReal.tsum_add]
  refine ENNReal.tsum_le_tsum fun i => ?_
  rw [← mul_add]
  exact mul_le_mul_right ((F.insert hi hx).2.2.2.1 i) _

lemma Fiber.tf_put (F : Fiber m n β μ Λ R S put w) (hn : 2 < n)
    {N : ℕ} {x : Fin N → Plane} (hi : Function.Injective x) (hx : ∀ i, x i ∈ Λ) (r) :
    Tf n (put (cf x)) r ≠ ⊤ :=
  ne_top_of_le_ne_top (ENNReal.add_ne_top.mpr ⟨F.tf r,
    ENNReal.mul_ne_top (kap_ne_top hn) (ENNReal.natCast_ne_top N)⟩) (F.tf_le hi hx r)

lemma Fiber.meas_put (F : Fiber m n β μ Λ R S put w) (hΛ : MeasurableSet Λ)
    {N : ℕ} {x : Fin N → Plane} (hi : Function.Injective x) (hx : ∀ i, x i ∈ Λ) :
    (put (cf x)).meas Λ = N := by
  have h1 := congrArg (fun T : Config => T.meas univ) (F.insert hi hx).2.1
  simp only [Config.meas_inn _ hΛ,Measure.restrict_apply_univ] at h1
  rw [h1, ← setLIntegral_one, Measure.restrict_univ, lintegral_cf hi]
  simp

lemma vacuum_le {g : Config → ℝ≥0∞} (hg : Measurable g) (Λ : Set Plane) :
    g emp ≤ ∫⁻ T, g T ∂mQ Λ := by
  rw [lintegral_mQ hg]
  refine le_trans ?_ (ENNReal.le_tsum 0)
  have hc : ∀ x : Fin 0 → Plane, cf x = emp := fun x => Config.ext' (range_eq_empty x)
  simp only [lI, hc, setLIntegral_const, lb, volume_pi_pi]
  simp

lemma Fiber.lower (F : Fiber m n β μ Λ R S put w)
    {g : Config → ℝ≥0∞} (hg : Measurable g) :
    g S ≤ ∫⁻ T, w T * g (put T) ∂mQ Λ := by
  simpa only [Pi.mul_apply,Function.comp_apply,F.empty,F.vacuum,one_mul] using
    vacuum_le (F.mw.mul (hg.comp F.mp)) Λ

private lemma exp_compare {u v a : ℝ} (ha : 0 ≤ a) (h : |u - v| ≤ a) :
    let W := ENNReal.ofReal (Real.exp u)
    let W' := ENNReal.ofReal (Real.exp v)
    let E := W * ENNReal.ofReal (Real.exp a - 1)
    W' ≤ W + E ∧ W ≤ W' + E := by
  dsimp only
  have hp := Real.exp_pos u
  have hp' := Real.exp_pos v
  have h1 := Real.add_one_le_exp a
  rw [← ENNReal.ofReal_mul hp.le, ← ENNReal.ofReal_add hp.le (mul_nonneg hp.le (by linarith)),
    ← ENNReal.ofReal_add hp'.le (mul_nonneg hp.le (by linarith))]
  obtain ⟨hl,hr⟩ := abs_le.mp h
  constructor
  · refine ENNReal.ofReal_le_ofReal ?_
    have h4 : Real.exp v ≤ Real.exp (u + a) := Real.exp_le_exp.mpr (by linarith)
    rw [Real.exp_add] at h4
    linarith
  · refine ENNReal.ofReal_le_ofReal ?_
    have h4 : Real.exp (u + -a) ≤ Real.exp v := Real.exp_le_exp.mpr (by linarith)
    rw [Real.exp_add] at h4
    nlinarith [Real.add_one_le_exp (-a)]

private lemma weight_compare (hn : 2 < n) (hm : n < m) (hb : 0 < β) (μ : ℝ) (j : ℕ) :
    ∃ κ : ℝ, 0 < κ ∧ ∀ {Λ : Set Plane}, MeasurableSet Λ → Λ ⊆ box j →
    ∀ {R : ℕ}, j+1 ≤ R → ∀ {S put w}, Fiber m n β μ Λ R S put w →
    ∀ {N : ℕ} {x : Fin N → Plane}, Function.Injective x → (∀ i, x i ∈ Λ) →
      let E := w (cf x) * Hf n β κ Λ R (put (cf x))
      let W := gw m n β μ (ib R S) (cf x)
      W ≤ w (cf x) + E ∧ w (cf x) ≤ W + E := by
  obtain ⟨κ,hκ,ht⟩ := ham_trunc hn hm j
  refine ⟨κ,hκ,fun {Λ} hΛ hj {R} hR {S put w} F {N x} hi hx => ?_⟩
  let T := put (cf x)
  have htT : Tf n T 0 ≠ ⊤ := F.tf_put hn hi hx 0
  have hnb (ξ : Config) (hξ : ξ.val ⊆ T.val) : ∀ a, nb n ξ a ≠ ⊤ :=
    nb_ne_top_of_Tf0 (by linarith) (ne_top_of_le_ne_top htT (Tf_mono n hξ 0))
  obtain ⟨hs,_,he,_,hw⟩ := F.insert hi hx
  have htr (ξ : Config) (hξ : ξ.val ⊆ T.val) (heq : ib R ξ = ib R S) :
      |ham m n μ ξ x - ham m n μ (ib R S) x| ≤ κ * (tl n R T).toReal * N := by
    rw [← heq]
    refine (ht μ hR (hnb ξ hξ) fun i => hj (hx i)).trans ?_
    have hle : tl n R ξ ≤ tl n R T := Tf_mono n (sdiff_subset_sdiff hξ Subset.rfl) 0
    have hl := ENNReal.toReal_mono (ne_top_of_le_ne_top htT (tl_le n R T)) hle
    gcongr
  have heq : ib R (T.out Λ) = ib R S := by
    rw [← ib_out, show ib R T = _ from he (hj.trans (box_mono (by omega))),
      ib_out, jn_out F.clear hx]
  have h1 := abs_le.mp (htr S hs rfl)
  have h2 := abs_le.mp (htr (T.out Λ) sdiff_subset heq)
  have hsub : (ib R S).val ⊆ T.val := by rw [ib_carrier]; exact inter_subset_left.trans hs
  dsimp only
  rw [hw,gw_cf hn hm β μ _ hi,gWeight_eq hn hm (hnb _ hsub)]
  unfold LJ.Exp.Hf
  rw [F.meas_put hΛ hi hx, ENNReal.toReal_natCast]
  apply exp_compare (by positivity)
  rw [← mul_sub,abs_mul,abs_neg,abs_of_pos hb]
  exact mul_le_mul_of_nonneg_left (abs_le.mpr ⟨by linarith,by linarith⟩) hb.le

private lemma compare_integrals {Λ : Set Plane} (hΛ : MeasurableSet Λ)
    {w W e f : Config → ℝ≥0∞} (hw : Measurable w) (hW : Measurable W)
    (he : Measurable e) (hf : Measurable f) (hf1 : ∀ T, f T ≤ 1)
    (h : ∀ {N : ℕ} {x : Fin N → Plane}, Function.Injective x → (∀ i, x i ∈ Λ) →
      W (cf x) ≤ w (cf x) + e (cf x) ∧ w (cf x) ≤ W (cf x) + e (cf x))
    (h0 : (∫⁻ T, W T ∂mQ Λ) ≠ 0) (ht : (∫⁻ T, W T ∂mQ Λ) ≠ ⊤) :
    (∫⁻ T, w T ∂mQ Λ) * ((∫⁻ T, W T ∂mQ Λ)⁻¹ * ∫⁻ T, W T * f T ∂mQ Λ) ≤
      (∫⁻ T, w T * f T ∂mQ Λ) + 2 * ∫⁻ T, e T ∂mQ Λ := by
  let Z := ∫⁻ T, W T ∂mQ Λ
  let I := ∫⁻ T, W T * f T ∂mQ Λ
  let E := ∫⁻ T, e T ∂mQ Λ
  have h1 : ∫⁻ T, w T ∂mQ Λ ≤ Z + E := by
    unfold Z E
    rw [← lintegral_add_right _ he]
    exact lintegral_mQ_mono hΛ hw (hW.add he) fun _ _ hi hx => (h hi hx).2
  have h2 : I ≤ (∫⁻ T, w T * f T ∂mQ Λ) + E := by
    unfold I E
    rw [← lintegral_add_right _ he]
    refine lintegral_mQ_mono hΛ (hW.mul hf) ((hw.mul hf).add he) fun _ _ hi hx => ?_
    refine (mul_le_mul_left (h hi hx).1 _).trans ?_
    rw [add_mul]
    exact add_le_add_right (mul_le_of_le_one_right zero_le (hf1 _)) _
  have h3 : Z⁻¹ * I ≤ 1 := (mul_le_mul_right (show I ≤ Z from lintegral_mono
    fun T => mul_le_of_le_one_right zero_le (hf1 T)) _).trans (ENNReal.inv_mul_le_one _)
  refine (mul_le_mul_left h1 (Z⁻¹ * I)).trans ?_
  rw [add_mul, ← mul_assoc, ENNReal.mul_inv_cancel h0 ht,one_mul]
  exact (add_le_add h2 (mul_le_of_le_one_right zero_le h3)).trans (by unfold E; rw [two_mul,add_assoc])

theorem approx_of_refill (hn : 2 < n) (hm : n < m) (hb : 0 < β)
    {Q : ℕ → Measure Config} (ht : Tails n Q)
    (hr : ∀ z s, 0 < s → ∀ R, ∀ᶠ i in atTop, Refill m n β μ (Local.square z s) R (Q i)) :
    ApproxDLR m n β μ Q := by
  intro z s hs k A hA
  let Λ := Local.square z s
  have hΛ : MeasurableSet Λ := measurableSet_square z s
  obtain ⟨j,hj⟩ := square_subset_box z s
  obtain ⟨κ,hκ,hcmp⟩ := weight_compare hn hm hb μ j
  obtain ⟨δ,hδ,hbnd⟩ := ht.truncation hn hb hκ j
  refine ⟨fun R => 2 * δ R, ?_, ?_⟩
  · simpa only [mul_zero] using ENNReal.Tendsto.const_mul (a := 2) hδ (Or.inr ENNReal.ofNat_ne_top)
  filter_upwards [hbnd,eventually_ge_atTop (j+1),eventually_ge_atTop k] with R hD hR hk
  filter_upwards [hr z s hs R] with i hi
  have hΛR : Λ ⊆ box R := hj.trans (box_mono (by omega))
  let f := (ib k ⁻¹' A).indicator (1 : Config → ℝ≥0∞)
  let H := Hf n β κ Λ R
  have mf : Measurable f := measurable_one.indicator (measurable_ib k hA)
  have mH : Measurable H := measurable_Hf n β κ hΛ R
  have mg := (measurable_resample m n β μ hΛ mf).comp (measurable_ib R)
  refine le_trans (hi _ (fun T => f T + 2 * H T) mg (mf.add (mH.const_mul _)) ?_) ?_
  case refine_2 =>
    rw [lintegral_add_left mf,lintegral_const_mul _ mH]
    unfold f
    rw [lintegral_indicator_one (measurable_ib k hA)]
    exact add_le_add_right (mul_le_mul_right (hD i hj) _) _
  intro S put w F
  let ξ := ib R S
  have hξ : ∀ a, nb n ξ a ≠ ⊤ := nb_ne_top_of_Tf0 (by linarith)
    (ne_top_of_le_ne_top (F.tf 0) (Tf_mono n (by rw [ib_carrier]; exact inter_subset_left) 0))
  have ea : (∫⁻ T, w T * resample m n β μ Λ f (ib R (put T)) ∂mQ Λ) =
      (∫⁻ T, w T ∂mQ Λ) * ∫⁻ T, f T ∂gk m n β μ Λ ξ := by
    rw [← lintegral_mul_const _ F.mw]
    refine lintegral_mQ_congr hΛ (F.mw.mul (mg.comp F.mp)) (F.mw.mul_const _) fun N x hi hx => ?_
    unfold resample
    rw [(F.insert hi hx).2.2.1 hΛR, ib_out, jn_out F.clear hx]
  have ef : ∀ {N : ℕ} {x : Fin N → Plane}, Function.Injective x → (∀ i, x i ∈ Λ) →
      f (jn ξ (cf x)) = f (put (cf x)) := by
    intro N x hi hx
    have e : ib k (jn ξ (cf x)) = ib k (put (cf x)) := by
      rw [ib_jn_ib hk, ← ib_ib hk (put _), (F.insert hi hx).2.2.1 hΛR, ib_ib hk]
    have he : jn ξ (cf x) ∈ ib k ⁻¹' A ↔ put (cf x) ∈ ib k ⁻¹' A := by
      rw [mem_preimage, mem_preimage, e]
    unfold f
    by_cases h : put (cf x) ∈ ib k ⁻¹' A
    · rw [indicator_of_mem (he.mpr h),indicator_of_mem h]; rfl
    · rw [indicator_of_notMem (mt he.mp h),indicator_of_notMem h]
  have eb : (∫⁻ T, f T ∂gk m n β μ Λ ξ) = (zq m n β μ Λ ξ)⁻¹ *
      ∫⁻ T, gw m n β μ ξ T * f (put T) ∂mQ Λ := by
    rw [lintegral_gk _ _ _ _ _ _ mf]
    have mw := measurable_gw' m n β μ ξ
    exact congrArg _ (lintegral_mQ_congr hΛ (mw.mul (mf.comp (measurable_jn' ξ)))
      (mw.mul (mf.comp F.mp)) fun _ _ hi hx => congrArg _ (ef hi hx))
  change (∫⁻ T, w T * resample m n β μ Λ f (ib R (put T)) ∂mQ Λ) ≤ _
  rw [ea, eb]
  refine le_trans (compare_integrals hΛ F.mw (measurable_gw' m n β μ ξ)
    (F.mw.mul (mH.comp F.mp)) (mf.comp F.mp)
    (fun _ => indicator_le_self' (fun _ _ => zero_le) _) (hcmp hΛ hj hR F)
    (zq_ne_zero hn hm β μ hΛ _) (zq_ne_top hn hm hb.le μ hj hξ)) ?_
  have mwf : Measurable fun T => w T * f (put T) := F.mw.mul (mf.comp F.mp)
  rw [← lintegral_const_mul _ (F.mw.mul (mH.comp F.mp)), ← lintegral_add_left mwf]
  exact lintegral_mono fun T => by rw [mul_add,mul_left_comm (w T) 2]; exact le_rfl

end Orient.PerLim
