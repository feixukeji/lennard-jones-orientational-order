import Order.ActionTime

noncomputable section
open LJ Set Filter Topology Real
open scoped Classical
namespace Orient.Swap.Jet
open Concrete

variable {a : Params} {U : Correction} {j d : ℕ} {p : Period} {z : Plane}
  {X C D A : Cloud} {t s : ℝ} {g h : Fun} {K M b : ℝ}

private theorem normalize_bound (bp : 0 < b) (_kn : 0 ≤ K) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ (X : Cloud) (g h : Fun), ContinuousAt h id → Bound X 8 h K →
      (∀ u, g u ≠ 0 → b ≤ h u) → ∀ M, Bound X 8 g M →
      Bound X 8 (fun u => g u*(h u)⁻¹) (L*M) := by
  let R := max 2 (K/b)
  have hr : 2 ≤ R := le_max_left _ _
  have rp : 0 < R := by linarith
  refine ⟨2^8*(R^(invDegree 1 8)*b⁻¹),by positivity,fun X g h cont bound low M num => ?_⟩
  by_cases positive : b ≤ h id
  · have hp := bp.trans_le positive
    have den : Bound X 8 h (R^1*h id) :=
      bound.weaken (by
        rw [pow_one]
        exact ((div_le_iff₀ bp).mp (show K/b ≤ R from le_max_right _ _)).trans
          (mul_le_mul_of_nonneg_left positive rp.le))
    have nz : ∀ᶠ u in 𝓝 (id : Map), h u ≠ 0 :=
      (cont.eventually (lt_mem_nhds hp)).mono fun u hu => (show 0 < h u from hu).ne'
    refine (num.mul (inverse hr hp nz den)).weaken ?_
    rw [mul_right_comm _ _ M,mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (inv_anti₀ bp positive) (by positivity)) num.nonneg) (by positivity)
  have nn := num.nonneg
  refine ((zero_bound X 8).weaken (by positivity)).congr ?_
  filter_upwards [cont.eventually (gt_mem_nhds (not_le.mp positive))] with u hu
  have e : g u = 0 := by
    by_contra ne
    exact (not_le.mpr (show h u < b from hu)) (low u ne)
  rw [e,zero_mul]

end Orient.Swap.Jet

namespace Orient.Evo.Action
open Swap.Jet

def coefficientControl (r : Run) (j : ℕ) (p : Period) (K : ℝ) :=
  ∀ C D, r.sectorOK j p (C ∪ D) → Disjoint C D →
    ∀ z ∈ p.domain, ∀ f : r.labels j C, ∀ A : Cloud, ∀ t ∈ Icc (0:ℝ) 1,
    let g := fun s => r.coeff j p z s C D f.val A
    0 ≤ g t id ∧ Bound (C ∪ D) 8 (g t) K ∧
      (g t id = 0 → ∀ s ∈ Icc (0:ℝ) 1, Bound (C ∪ D) 8 (g s) 0) ∧
      ∀ s ∈ Icc (0:ℝ) 1, Bound (C ∪ D) 8 (fun u => g t u-g s u) (K*|t-s|)

end Orient.Evo.Action

namespace Orient.Swap.Jet
open Concrete

def coefficientBounds (r : Run) (j : ℕ) (p : Period) :=
  ∃ K : ℝ, 1 ≤ K ∧ Evo.Action.coefficientControl r j p K

private lemma coefficient_change (r : Run) (j : ℕ) (p : Period) (z : Plane) (C D : Cloud)
    (f : Patch) (A : Cloud) (t s : ℝ) (u : Map) :
    r.coeff j p z s C D f A u =
      r.coeff j p z t C D f A u * exp ((t-s)*rateChange r j p C D A u) := by
  simp only [Run.coeff,rateChange]
  split
  · rw [mul_assoc _ (exp _) (exp _),← exp_add]
    congr 2
    ring
  rw [zero_mul]

set_option maxHeartbeats 850000 in
theorem coefficient_bounds (w : Window) :
    ∀ᶠ a in table w, Numeric a → a.Valid → a.Cold → ∀ U, a.Thin U →
      ∀ j, (run a U).Input j → (run a U).Spaced j → Gates (run a U) j →
      (run a U).Four j → ∀ p : Period, a.radius j ≤ p.L → coefficientBounds (run a U) j p := by
  obtain ⟨d,interior⟩ := interior_jets w
  obtain ⟨_,e,pre⟩ := preliminary_all w
  obtain ⟨m,exit⟩ := exit_jets w e
  filter_upwards [interior,pre,exit,normalizer_jets w,Evo.Low.fine_event w,refill_scale w]
    with a inside earlier step integral fine rs
  intro n v cold U hu j hi sp gates four p hp
  let r := run a U
  have hr := Nat.cast_pos.mp (zero_lt_one.trans_le (rs.one n j))
  have all := inside n v cold U hu j hi sp p hp
  have rates := step n v cold U j sp p hp (earlier n v cold U hu j hi sp p hp).2
  obtain ⟨M,hM,env⟩ := raw_envelope v cold hi hr p
  obtain ⟨N,num⟩ := Normalizer.finite_loss_bound (a.R j) d M
  have nn : 0 ≤ N := by simpa using num 0 ⟨le_rfl,hM⟩
  obtain ⟨K,hK,den⟩ := normalizer_bounds (p := p) (d := d) v cold hi hr fine.1 (by
    intro z hz C hc f A
    exact ((all z hz).extend v cold hi hr hz (D := ∅) (by simpa) (by simp) A f
      (t := 0) ⟨le_rfl,zero_le_one⟩).1.here)
  obtain ⟨L,ln,divide⟩ := normalize_bound (exp_pos (-r.refillCost j)) (zero_le_one.trans hK)
  obtain ⟨B,bn,lip⟩ := exponential_change
    (pow_nonneg (Nat.cast_nonneg (a.R j) : 0 ≤ (a.R j:ℝ)) m)
  let J := L*N
  have jn : 0 ≤ J := mul_nonneg ln nn
  let P := max 1 (max J (2^8*(J*B)))
  have jp : J ≤ P := (le_max_left _ _).trans (le_max_right _ _)
  have pp : 1 ≤ P := le_max_left _ _
  refine ⟨P,pp,?_⟩
  intro C D hx dis z hz f A t ht g
  let X := C ∪ D
  let Z := normalizer r j p z C f.val
  let F := fun u => raw r j p z u C D f.val A
  have hc := sector_sub hx (C := C) Finset.subset_union_left
  have near := (den C hc f X).mono fun u h => h z hz
  have bd : Bound X 8 Z K :=
    bound_of_here (near.mono fun _ h => ⟨_,h⟩) near.self_of_nhds
  have cont : ContinuousAt Z id := (integral n v cold U hu j hi sp gates p hp z hz d
    ((all z hz).pointwise v cold hi hr hz) X hx C Finset.subset_union_left f).1
  have fact (s) : g s = fun u => F s u*(Z u)⁻¹ :=
    coeff_factor cold hc hz four hp
  have low (s) (u) (ne : F s u ≠ 0) : exp (-r.refillCost j) ≤ Z u :=
    raw_lower hc hz four hp ne
  have regular (s) (hs : s ∈ Icc (0:ℝ) 1) :
      Bound X 8 (F s) (loss (a.R j) d |F s id| * |F s id|) :=
    ((all z hz).extend v cold hi hr hz hx dis A f hs).2
  have base : Bound X 8 (g t) J := by
    rw [fact]
    exact divide X (F t) Z cont bd (low t) N ((regular t ht).weaken
      (num _ ⟨abs_nonneg _,env z hz t ht C D hc f.val A⟩))
  have zero (h : g t id = 0) (s) (hs : s ∈ Icc (0:ℝ) 1) : Bound X 8 (g s) 0 := by
    have off : F t id = 0 := by
      by_contra ne
      rw [fact] at h
      exact mul_ne_zero ne (inv_ne_zero ((exp_pos _).trans_le (low t id ne)).ne') h
    have e : F s id = 0 := (raw_change r j p z C D f.val A s t id).trans
      (by change F t id * _ = 0; rw [off,zero_mul])
    have b := regular s hs
    rw [e,abs_zero,mul_zero] at b
    rw [fact]
    simpa only [mul_zero] using divide X (F s) Z cont bd (low s) 0 b
  refine ⟨?_,base.weaken jp,zero,fun s hs => ?_⟩
  · rw [fact]
    exact mul_nonneg (raw_nn v cold ..) (inv_nonneg.mpr ENNReal.toReal_nonneg)
  by_cases off : g t id = 0
  · simp only [sub_eq_add_neg]
    exact ((zero off t ht).add (zero off s hs).neg).weaken
      (by rw [add_zero]; exact mul_nonneg (zero_le_one.trans pp) (abs_nonneg _))
  have on : F t id ≠ 0 := by
    rw [fact] at off
    exact left_ne_zero_of_mul off
  have diff := active_change hr hx dis hz (rates z hz) f.val on
  have small : |t-s| ≤ 1 := abs_le.mpr ⟨by linarith [ht.1,hs.2],by linarith [ht.2,hs.1]⟩
  refine ((base.mul (lip X _ diff (t-s) small)).neg.weaken ?_).congr ?_
  · rw [← mul_assoc J,← mul_assoc]
    exact mul_le_mul_of_nonneg_right ((le_max_right _ _).trans (le_max_right _ _)) (abs_nonneg _)
  exact .of_forall fun u => by
    have e : g s u = g t u * exp ((t-s)*rateChange r j p C D A u) :=
      coefficient_change r j p z C D f.val A t s u
    change -(g t u * (exp ((t-s)*rateChange r j p C D A u)-1)) = g t u - g s u
    rw [e]
    ring

end Orient.Swap.Jet
