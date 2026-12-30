import Order.AreaLoss
import Order.Occupation
import Order.Reference
import Orient.Design.Calibration

/-! Lemma 4.1, in the variables of the periodic gas. The constant in
the inequality is chosen before the scale ratio for the exit rate. -/
noncomputable section
open Filter Topology LJ LJ.Local Set MeasureTheory
open scoped Classical
namespace Orient

def Window.powers (w : Window) : SunHu.Powers := ⟨w.m,w.n,w.hn,w.hm⟩

set_option maxHeartbeats 1000000 in
private lemma excess_eq (b : SunHu.Powers) {p : Period} {Y : Cloud} {M t η : ℝ}
    (ht : 1 < t) (hp : p.L = M * Exp.ell b.m b.n t) (hL : 4 < p.L)
    (he : 0 < η) (sep : separated p η Y) (dom : ∀ i ∈ Y, i.1 ∈ p.domain) :
    SunHu.Defect.Kernel.excess b t M (coordinates p (Exp.ell b.m b.n t) Y) =
      p.energy b.m b.n (points Y) - Exp.muT b.m b.n t * Y.card + Exp.gT b.m b.n t * M^2 := by
  have ht' := zero_lt_one.trans ht
  have hℓ := Exp.ell_pos b.n_gt b.hm ht'
  have e : Exp.eT b.m b.n = b.lat := by
    funext u
    rw [Exp.eT, SunHu.Powers.lat,mul_div_assoc]
    rfl
  have g : Exp.gT b.m b.n t = b.g t := by
    rw [Exp.gT,e,(b.lat_deriv ht').deriv]
    rfl
  have s : b.ell t = Exp.ell b.m b.n t := by
    rw [SunHu.Powers.ell, Exp.ell,one_div]
    rfl
  rw [physical_energy b.n_gt b.hm hℓ hp hL he sep dom,mu_eq b ht',g]
  simp only [SunHu.Defect.Kernel.excess,SunHu.Defect.Kernel.energy,
    SunHu.Defect.Kernel.pair,SunHu.Defect.Kernel.field,SunHu.Defect.Kernel.periodized,
    Fintype.card_coe,one_mul,s]
  rw [Finset.sum_comm]
  rfl

/-- Static inequalities, simultaneously for all particle numbers and
all rotations of the fundamental parallelogram. -/
theorem lemma41 (b : SunHu.Powers) {lo η q : ℝ}
    (hlo : 1 < lo) (he : 0 < η) (hq : 0 < q) (small : q ≤ 1/100) :
    ∃ C : ℝ, 0 < C ∧ ∀ A ≥ C, ∀ t M : ℝ, lo ≤ t → 2 < M →
      let ℓ := Exp.ell b.m b.n t
      ∀ p : Period, p.L = M * ℓ → 4 < p.L →
        ∀ Y, separated p η Y → (∀ i ∈ Y, i.1 ∈ p.domain) → ∀ K : Finset Plane,
        A⁻¹ * (deviation p ℓ q Y + failed p ℓ q Y + M^2 - covered p ℓ q Y ∅) ≤
          p.energy b.m b.n (points Y) - Exp.muT b.m b.n t * Y.card + Exp.gT b.m b.n t * M^2 ∧
        covered p ℓ q Y ∅ - covered p ℓ q Y K ∈ Icc 0 (A*K.card) := by
  let r := min 1 (η/b.a)
  have hr : 0 < r := lt_min one_pos (div_pos he b.a_pos)
  have hr₁ : r ≤ 1 := min_le_left _ _
  obtain ⟨c,hc,h⟩ := SunHu.Defect.Kernel.static41 (reference_pairs b).some
    (minorant b).some hlo hr hr₁ hq (by linarith)
  refine ⟨max 10 c⁻¹,lt_max_of_lt_left (by norm_num),?_⟩
  intro A hA t M ht hm ℓ p hp hL Y sep dom K
  have a := hlo.trans_le ht
  have hl := Exp.ell_pos b.n_gt b.hm (zero_lt_one.trans a)
  have h₁ : 10 ≤ A := (le_max_left _ _).trans hA
  have h₂ : c⁻¹ ≤ A := (le_max_right _ _).trans hA
  have h₃ : r*ℓ ≤ η :=
    (mul_le_mul_of_nonneg_left (Exp.ell_le b.n_gt b.hm a.le) hr.le).trans
      ((le_div_iff₀ b.a_pos).mp (min_le_right _ _))
  let X := coordinates p ℓ Y
  have sp : SunHu.Defect.Kernel.Separated (SunHu.Defect.Kernel.lift M X) r :=
    physical_sep hl hp (by linarith) h₃ sep
  have e := h t M ht (by linarith) Y X sp
  rw [excess_eq b a hp hL he sep dom] at e
  have g := Faces.occupied_le b hl hp hm small dom
  have l : deviation p ℓ q Y + failed p ℓ q Y + M^2 - covered p ℓ q Y ∅ ≤
      SunHu.Defect.Kernel.loss b M q X := by
    rw [Faces.charge_eq b hl hp small dom,SunHu.Defect.Hex.count]
    exact sub_le_sub_left g _
  have nn : 0 ≤ SunHu.Defect.Kernel.loss b M q X := by
    have u := SunHu.Defect.Kernel.area_le (zero_lt_two.trans hm)
    have v := measureReal_mono
      (μ := SunHu.Defect.Kernel.area M)
      (subset_univ (SunHu.Defect.Hex.occupied M q X (SunHu.Defect.Hex.failed b M q X)))
      (SunHu.Defect.Kernel.measure_le (zero_lt_two.trans hm) |>.trans_lt ENNReal.ofReal_lt_top).ne
    unfold SunHu.Defect.Kernel.loss SunHu.Defect.Kernel.complete
    exact sub_nonneg.mpr ((v.trans u).trans (le_add_of_nonneg_left (by positivity)))
  have ap : 0 < A := by linarith
  have ac : A⁻¹ ≤ c := by simpa using inv_anti₀ (inv_pos.mpr hc) h₂
  have area := skip_area (q := q) hl he sep K
  exact ⟨(mul_le_mul_of_nonneg_left l (inv_nonneg.mpr ap.le)).trans
    ((mul_le_mul_of_nonneg_right ac nn).trans e),
    area.1,area.2.trans (mul_le_mul_of_nonneg_right h₁ (Nat.cast_nonneg _))⟩

open Concrete

private lemma large_period {r : Run} (a : Numeric r.a)
    {j : ℕ} (hs : r.Spaced j) {p : Period} (ref : r.reference j p) :
    2 < (r.a.M j : ℝ) ∧ 4 < p.L := by
  have hβ : 2 ≤ r.a.β := by linarith [a.cold,a.big]
  have hR : r.a.β^2 ≤ (r.a.R j : ℝ) := by
    refine (Nat.le_ceil _).trans (Nat.cast_le.mpr (Nat.le_mul_of_pos_right _ ?_))
    exact pow_pos (lt_of_lt_of_le (by decide : 0 < 4) a.base) _
  have hM : 100*r.a.β^2 ≤ (r.a.M j : ℝ) := by
    simp only [Params.M,Nat.cast_mul,Nat.cast_ofNat]
    gcongr
  have u : 4*r.a.C < (r.a.M j : ℝ) := by nlinarith [a.cold]
  have b : 1 ≤ r.a.C * r.spacing j := a.pos _ (hs.1 j le_rfl).1
  have c : 0 < r.a.C := one_pos.trans_le a.big
  have d : 0 < r.spacing j := pos_of_mul_pos_right (one_pos.trans_le b) c.le
  rw [show p.L = r.a.M j * r.spacing j from ref]
  exact ⟨by linarith [a.big],by linarith [mul_lt_mul_of_pos_right u d]⟩

theorem static : Static D := by
  intro _ w
  apply table_iff.mpr
  refine .of_forall fun q => ?_
  filter_upwards [self_mem_nhdsWithin] with η he
  intro L _ Ct _ ct _
  have hlo : 1 < left w := (end_spec w (u := (Gen.e w.m w.n+w.lo)/2)
    (by linarith [w.he])).1
  let threshold : ℝ → ℝ := fun t =>
    if h : 0 < t ∧ t ≤ 1/100 then (lemma41 w.powers hlo he h.1 h.2).choose else 0
  have hn := after (by decide : 15 < 26) (fun h => threshold (h 2)⁻¹) (by
    intro h j hj x
    rw [Function.update_of_ne (by omega : 2 ≠ j)])
  filter_upwards [hn,knobs_large (by decide : 2 < 26) 100] with u hu hl
  have small : 0 < (u 2)⁻¹ ∧ (u 2)⁻¹ ≤ 1/100 :=
    ⟨inv_pos.mpr (by linarith),by rw [one_div]; exact inv_anti₀ (by norm_num) hl.le⟩
  simp only [threshold,dite_eq_left small] at hu
  have h := (lemma41 w.powers hlo he small.1 small.2).choose_spec.2 _ hu.le
  refine .of_forall fun β t _ a _ _ U _ j _ sp p ref Y sep dom K => ?_
  let r := D.run (sample w q η L Ct ct u β t) U
  obtain ⟨hM,hL⟩ := large_period (r := r) a sp ref
  exact h (r.tRef j) (r.a.M j) (sp.1 j le_rfl).1.1 hM p ref hL Y sep dom K

end Orient
