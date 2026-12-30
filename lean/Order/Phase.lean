import SunHu.Terminal
import Order.Star
import Order.ChangeSpacing
import Order.PeriodBridge

/-! Pointwise phase comparison in §9.1. Integration over the whole path
law is performed only after this deterministic comparison. -/
noncomputable section
open LJ LJ.Local MeasureTheory Filter Set
open scoped Classical
namespace Orient
namespace Phase
open SunHu.Evo

lemma count_eq (s : ℕ) (X : Config) :
    SunHu.Count s X = count (Local.square 0 s) X := by
  change _ = (X.meas (SunHu.tile s).carrier).toReal
  rw [SunHu.Window.card,ENNReal.toReal_natCast]
  rfl

lemma sum_eq {ℓ q : ℝ} (hl : 0 < ℓ) (hq : q ≤ 1/100) (s : ℕ) (X : Config) :
    G ℓ q (Local.square 0 s) X = SunHu.G ℓ q s X := by
  let W := SunHu.tile s
  rw [G,tsum_subtype,tsum_eq_sum (s := W.points X) (by
    intro x hx
    by_cases h : x ∈ X.val
    · rw [indicator_of_mem h]
      exact indicator_of_notMem (fun hx' => hx ((W.mem_points _ _).mpr ⟨h,hx'⟩)) _
    · exact indicator_of_notMem h _)]
  apply Finset.sum_congr rfl
  intro x hx
  obtain ⟨a,b⟩ := (W.mem_points _ _).mp hx
  rw [indicator_of_mem a,indicator_of_mem (show x ∈ Local.square 0 s from b)]
  exact mark_eq hl hq X x a

lemma loss_mean {P : Measure Config} {ℓ q : ℝ} (hl : 0 < ℓ) (hq : q ≤ 1/100)
    (st : Stationary P) (n : Integrable (N 0) P) {s : ℕ} (hs : 0 < s) :
    Integrable (SunHu.defect ℓ q s) P ∧
    (∫ X, SunHu.defect ℓ q s X ∂P) = (s:ℝ)^2 * loss ℓ q s P := by
  have a : Integrable (SunHu.Count s) P := by
    rw [funext (SunHu.count_as_sum s)]
    refine integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => ?_
    rw [particle_count]
    exact (show MeasurePreserving (Config.shift (-SunHu.grid i j)) P P from
      ⟨Config.measurable_shift' _,st.shift _⟩).integrable_comp_of_integrable n
  have b : Integrable (fun X => ‖SunHu.G ℓ q s X‖) P :=
    a.mono_nonneg (((SunHu.tile s).measurable_sum (SunHu.b_meas ℓ q)).norm.aestronglyMeasurable)
      (ae_of_all _ fun _ => norm_nonneg _) (ae_of_all _ (SunHu.norm_G ℓ q s))
  refine ⟨a.sub b,?_⟩
  unfold SunHu.defect
  rw [integral_sub a b,loss_eq st n ℓ q hs,← mul_assoc,
    mul_inv_cancel₀ (by positivity : (s:ℝ)^2 ≠ 0),one_mul]
  simp_rw [count_eq, sum_eq hl hq]

lemma changes_card {p : Orient.Period} {d : SunHu.Evo.Period}
    (hw : d.W.carrier = p.domain) (X Y : Config) :
    (changes d.W X Y).card =
      (p.central X \ p.central Y).ncard + (p.central Y \ p.central X).ncard := by
  have e (S : Config) : p.central S = (d.W.points S : Set Plane) := by
    rw [SunHu.Window.coe_points,hw]
    rfl
  rw [changes,oneWay,oneWay,Finset.card_union_of_disjoint (Finset.disjoint_left.mpr fun _ a b =>
    (Finset.mem_sdiff.mp a).2 (Finset.mem_sdiff.mp b).1),e X,e Y,← Finset.coe_sdiff,
    ← Finset.coe_sdiff,Set.ncard_coe_finset,Set.ncard_coe_finset]

lemma edit_mean (p : SunHu.Evo.Period) (X Y : Config) {D : ℝ} (hD : 0 ≤ D) (s : ℕ) :
    (∫ z, phaseCost p D s X Y z ∂p.uniform) =
      Real.pi * D^2 * s^2 / p.area * (changes p.W X Y).card := by
  have a := (SunHu.Rigid.unit_weight.average p (enlarged s D) (p.deltaConfig X Y)).2
  simp only [SunHu.Rigid.total,Finset.sum_const,nsmul_eq_mul,mul_one,
    p.delta_points,area_enlarged s hD] at a
  unfold phaseCost
  simp_rw [p.delta_shift]
  exact a

lemma int_defect (p : SunHu.Evo.Period) (X : Config) (ℓ q : ℝ) (s : ℕ) :
    Integrable (fun z => SunHu.defect ℓ q s (p.randomize X z)) p.uniform := by
  have m : Measurable (p.randomize X) := by
    simpa only [Function.comp_def,Function.uncurry] using!
      p.random_meas.comp (show Measurable fun z : Plane => (X,z) from
        measurable_const.prodMk measurable_id)
  have k := (SunHu.Rigid.unit_weight.average p (SunHu.tile s) X).1
  simp only [SunHu.Rigid.total, Finset.sum_const,nsmul_eq_mul,mul_one] at k
  exact k.mono_nonneg ((SunHu.defect_meas _ _ _).comp m).aestronglyMeasurable
    (ae_of_all _ fun _ => SunHu.defect_nonneg _ _ _ _)
    (ae_of_all _ fun _ => sub_le_self _ (norm_nonneg _))

def penalty (b : Bool) : ℝ := if b then 1 else 0

theorem deterministic {η L : ℝ} (he : 0 < η) (hL : 0 < L) :
    ∃ K : ℝ, 0 < K ∧ ∀ ℓ q : ℝ, 0 < ℓ → ℓ ≤ L → 0 < q → q ≤ 1/1000 →
      ∀ s : ℕ, 0 < s → ∀ d : SunHu.Evo.Period, ∀ X Y : Config, ∀ (k : ℕ) (b : Bool),
      (changes d.W X Y).card ≤ k → SunHu.Rigid.Separated η (d.extend Y) →
      (b = false → SunHu.Rigid.Clean ℓ q (d.extend Y)) →
      (∫ z, SunHu.defect ℓ q s (d.randomize X z) ∂d.uniform) ≤
        (K*s^2) * ((∫ z, SunHu.strain ℓ q (d.randomize X z) ∂d.uniform) + k/d.area + penalty b) := by
  obtain ⟨n,hn⟩ := exists_nat_gt (2/η)
  have np : 0 < (n:ℝ) := lt_trans (by positivity) hn
  have small : 2/(n:ℝ) < η := by rw [div_lt_iff₀ np]; linarith [(div_lt_iff₀ he).mp hn]
  obtain ⟨A,hA,edit⟩ := SunHu.transfer_edits
  obtain ⟨B,hB,err⟩ := SunHu.Rigid.error_edits
  let D := 2 + 1.3*L
  let C := 132192*(1+B)
  let K := C + (n:ℝ)^2 + (A+C)*(Real.pi*D^2)
  have hd : 0 < D := by unfold D; positivity
  have cp : 0 < C := by unfold C; positivity
  have kp : 0 < K := by unfold K; positivity
  have c₁ : C ≤ K := by
    unfold K
    exact (le_add_of_nonneg_right (sq_nonneg (n:ℝ))).trans (le_add_of_nonneg_right (by positivity))
  have c₂ : (n:ℝ)^2 ≤ K := by
    unfold K
    exact (le_add_of_nonneg_left cp.le).trans (le_add_of_nonneg_right (by positivity))
  have c₃ : (A+C)*(Real.pi*D^2) ≤ K := by unfold K; exact le_add_of_nonneg_left (by positivity)
  refine ⟨K,kp,?_⟩
  intro ℓ q hl top hq sm s hs d X Y k b bill sep clean
  have fits : 2*s+1.3*ℓ ≤ D*s := by
    have hs' : (1:ℝ) ≤ s := by exact_mod_cast hs
    unfold D
    nlinarith
  let cost := ∫ z, phaseCost d D s X Y z ∂d.uniform
  let ε := ∫ z, SunHu.strain ℓ q (d.randomize X z) ∂d.uniform
  have ep : 0 ≤ ε := integral_nonneg fun _ => strain_nn _ _ _
  have nn : 0 ≤ cost := integral_nonneg fun _ => Nat.cast_nonneg _
  have f : cost ≤ Real.pi * D^2 * s^2 * (k/d.area) := by
    rw [show cost = _ from edit_mean d X Y hd.le s,div_mul_eq_mul_div,mul_div_assoc]
    exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
      (by exact_mod_cast bill) d.area_pos.le) (by positivity)
  have bound : (A+C)*cost ≤ K*s^2*(k/d.area) := by
    refine (mul_le_mul_of_nonneg_left f (by positivity)).trans ?_
    rw [← mul_assoc,← mul_assoc]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right c₃ (by positivity))
      (div_nonneg (by positivity) d.area_pos.le)
  have fin := int_defect d Y ℓ q s
  have ci := (SunHu.Rigid.phase_integrable d s X Y D).const_mul A
  have out := integral_mono (int_defect d X ℓ q s) (fin.add ci) (fun z =>
    edit ℓ q hl s (d.randomize X z) (d.randomize Y z) (changes (enlarged s D)
      (d.randomize X z) (d.randomize Y z)) (by
      intro x hx h
      by_contra e
      exact h ((change_mem _ _ _ _).mpr ⟨mem_closedBall_zero_iff.mpr (hx.trans fits),e⟩)))
  simp only [Pi.add_apply] at out
  rw [integral_add fin ci,integral_const_mul] at out
  apply out.trans
  change (∫ z, SunHu.defect ℓ q s (d.randomize Y z) ∂d.uniform) + A*cost ≤
    K*s^2*(ε+k/d.area+penalty b)
  cases b
  · have g := SunHu.Rigid.good_end d ℓ q s X Y (C := C) (D := D) (K := B)
      err (by unfold C; linarith) (by unfold C; linarith) fits (clean rfl) hl hq.le sm
    refine (add_le_add_left g (A*cost)).trans ?_
    change C*(ε*s^2+cost)+A*cost ≤ K*s^2*(ε+k/d.area+0)
    linarith [mul_le_mul_of_nonneg_right c₁ (mul_nonneg ep (sq_nonneg (s:ℝ)))]
  · have g : (∫ z, SunHu.defect ℓ q s (d.randomize Y z) ∂d.uniform) ≤ (n:ℝ)^2*s^2 := by
      simpa using integral_mono fin (integrable_const ((n:ℝ)^2*s^2)) (fun z =>
        (sub_le_self _ (norm_nonneg _)).trans ((sep.shift z).box np small s))
    change _ ≤ K*s^2*(ε+k/d.area+1)
    linarith [mul_le_mul_of_nonneg_right c₂ (sq_nonneg (s:ℝ)),
      mul_nonneg (mul_nonneg kp.le (sq_nonneg (s:ℝ))) ep,mul_nonneg cp.le nn]

end Phase
end Orient
