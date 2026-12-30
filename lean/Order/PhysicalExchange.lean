import Order.PhysicalSupport
import Order.StripAction
import Order.SeamFibre

noncomputable section
open LJ Filter Real
open scoped Classical ENNReal
namespace Orient.Swap.Str
open Concrete

def secondTarget (r : Run) (j n : ℕ) (p : Period) (ν : Channel) (both : Bool) (e : Seam) :=
  if both then e ∈ r.seams j p ν ∧ e.oldCore = false ∧ e.periodic = true
  else continuing r j n p ν e

def passes (r : Run) (j n : ℕ) (p q : Period) (ν : Channel) (both : Bool) (K c : ℝ) :=
  let R := r.a.R j
  let m := n+1
  let I := strips R m both
  ∃ A C D : ℝ,
    SplitWith r j p q ν (stripPart r j p ν) ∧ 0 ≤ A ∧ 0 ≤ C ∧ 0 ≤ D ∧
    (C+D*A)*(width R m:ℝ)^2 ≤ c/6416*(r.a.Nstar:ℝ)^2*(1+(m:ℝ))^2 ∧
    1+1+4*r.a.margin j ≤ r.a.C/8*(1+(m:ℝ))^7 ∧
    ∀ x y, passSource r j n p ν both x → freshSeam r j p q ν K y →
      let u := plusSeam r j n p q ν both x y
      let v := minusSeam r j n p q ν both x y
      let W := stripLoad r.a j y.field
      Crossed r j p ν m both x y u v ∧
      trialSet r j p ν both both u ∧ secondTarget r j n p ν both v ∧
      16*(∑ i ∈ I, W i^4) ≤ (mesh r.a R m:ℝ)^2*A^4 ∧
      change (stripPart r j p ν ∘ common R) x y u v ≤ C*mass₂ I (x.field-y.field) + 1 ∧
      change (barriers r j p ν) x y u v ≤ D*stripSum r.a j n both x.field y.field + 1

variable {a : Params} {U : Correction} {j n : ℕ} {p q : Period} {ν : Channel}
  {both : Bool} {x y : Seam} {K : ℝ}

private lemma crossed_outputs (c : End.Context a U j p q ν)
    (rs : RefillScale a) (sc : SpokeScale a) (sw : SpokeScale (wider a))
    (sm : Evo.Low.Small a) (fine : Evo.Low.Fine a)
    (ref : End.referenceSeam (run a U) j p q ν) (br : End.bitRange a j)
    (d : a.c ∈ Set.Ioc (0:ℝ) (1/100)) (persist : Persists (run a U) j)
    (hw : 0 < width (a.R j) (n+1)) (hx : passSource (run a U) j n p ν both x)
    (hy : freshSeam (run a U) j p q ν K y)
    (fp : fitField a j ((run a U).spacing j) both both
      (exchange (a.R j) (n+1) both x.field y.field))
    (fq : fitField a j ((run a U).spacing j) (!both) true
      (exchange (a.R j) (n+1) both y.field x.field))
    (mp : middleStrict a j (exchange (a.R j) (n+1) both x.field y.field))
    (mq : middleStrict a j (exchange (a.R j) (n+1) both y.field x.field)) :
    let r := run a U
    let u := plusSeam r j n p q ν both x y
    let v := minusSeam r j n p q ν both x y
    Crossed r j p ν (n+1) both x y u v ∧
      trialSet r j p ν both both u ∧ secondTarget r j n p ν both v := by
  intro r
  obtain ⟨src,ho,ht⟩ := pass_source hx
  cases both
  · obtain ⟨left,right⟩ := first_support c rs sc sw ref br d persist hw hx hy fp fq mp mq
    exact ⟨⟨src.1,hy.1.1,left.1,right.1,ht.symm,hy.2.2.symm,
      ⟨hy.2.1.symm,rfl⟩,⟨ho.symm,rfl⟩,rfl,rfl⟩,left,right⟩
  obtain ⟨left,right⟩ := second_support c sm fine ref br d persist hw hx hy fp fq mp mq
  exact ⟨⟨src.1,hy.1.1,left,right,ht.symm,hy.2.2.symm,
    ⟨ho.symm,rfl⟩,⟨hy.2.1.symm,rfl⟩,rfl,rfl⟩,left,right,rfl,rfl⟩

theorem exchange_support (w : Window) :
    ∀ᶠ a in table w, Numeric a → a.Valid → a.Cold → ∀ U, a.Thin U →
      ∀ j, (run a U).Input j → (run a U).Spaced j → Persists (run a U) j →
      ∀ p : Period, a.radius j ≤ p.L → ∀ ν, 0 < (run a U).Zo j p ν →
      ∀ q, (run a U).reference j q → q.angle = (run a U).fitAngle j p ν →
      ∀ n, n+1 ≤ last a j → 0 < width (a.R j) (n+1) → ∀ both K x y,
      let r := run a U
      let u := plusSeam r j n p q ν both x y
      let v := minusSeam r j n p q ν both x y
      passSource r j n p ν both x → freshSeam r j p q ν K y →
      (∀ i, ‖argument a j i u.field‖ < 1 ∧ ‖argument a j i v.field‖ < 1) →
      Crossed r j p ν (n+1) both x y u v ∧ trialSet r j p ν both both u ∧
        secondTarget r j n p ν both v := by
  filter_upwards [exchange_motion w,End.seam_context w,End.periodic_weight w,spoke_scale w,
    wider_scale w,drift_scale w,refill_scale w,Evo.Low.small_event w,Evo.Low.fine_event w]
    with a motion ctx per sc sw drift rs sm fine
  intro num v cold U hu j hi sp persist p hp ν hz q ref ang n level hw both K x y r left right hx hy ok
  obtain ⟨c,scale⟩ := ctx num v cold U j sp p q hp ref ν ang hz
  obtain ⟨src,xo,xt⟩ := pass_source hx
  obtain ⟨fp,fq⟩ := motion num v cold U j sp n level p ν both x y src xo xt hy.1.1 hy.2.1 hy.2.2
  have hb := v.2.2.2.2.2.2.2.1
  exact crossed_outputs c rs sc sw sm fine (per num v cold U hu j hi sp p q ν ref ang)
    scale.2.1 drift persist hw hx hy fp fq
    (clear_middle_field (X := left.field) rs num hb (fun i => (ok i).1))
    (clear_middle_field (X := right.field) rs num hb (fun i => (ok i).2))

set_option maxHeartbeats 800000 in
theorem physical_exchange (w : Window) {c K : ℝ} (hc : 0 < c) (hk : 0 < K) :
    ∀ᶠ a in table w, Numeric a → a.Valid → a.Cold → ∀ U, a.Thin U →
      ∀ j, (run a U).Input j → (run a U).Spaced j → Persists (run a U) j →
      ∀ p : Period, a.radius j ≤ p.L → ∀ ν, 0 < (run a U).Zo j p ν →
      ∀ q, (run a U).reference j q → q.angle = (run a U).fitAngle j p ν →
      (run a U).Split j p q ν →
      ∀ n, n+1 ≤ last a j → ∀ both, passes (run a U) j n p q ν both K c := by
  obtain ⟨F,hf,se⟩ := smooth_exchange w
  obtain ⟨B,hb,we⟩ := wall_exchange
  filter_upwards [se,we w,exchange_support w,wall_allowance w hc hk hf hb,strip_uniform w,
    allowance w] with a smooth walls supp cost mesh' al
  intro num valid cold U hu j hi sp persist p hp ν hz q ref ang split n level both
  unfold passes
  intro R m I
  have hm := (mesh' num j n level both).1
  have hw := hm.trans_le (mesh_le ..)
  have wp : 0 < (width R m:ℝ) := Nat.cast_pos.mpr hw
  obtain ⟨cut,eff⟩ := smooth num valid cold U hu j hi sp p hp ν hz q ref ang split
  refine ⟨wallFactor K a n,F/(width R m:ℝ)^2,B/(width R m:ℝ)^2,cut,
    by unfold wallFactor; positivity,by positivity,by positivity,?_,?_,?_⟩
  · rw [div_mul_eq_mul_div,← add_div,div_mul_cancel₀ _ (by positivity)]
    exact cost n
  · have small : a.margin j ≤ a.C := by
      have h : 1 ≤ a.β := by linarith [num.big,num.cold]
      have h' := radius_ge num j
      exact (div_le_iff₀ (by have := h.trans h'; positivity : 0 < (a.R j:ℝ)^2)).mpr
        (mul_le_mul_of_nonneg_left (h'.trans (le_self_pow₀ (h.trans h') (by decide)))
          (zero_le_one.trans num.big))
    have big := al.large
    have two : (2:ℝ) ≤ 1+(m:ℝ) := by unfold m; push_cast; linarith [Nat.cast_nonneg (α := ℝ) n]
    have pow := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2) two 7
    change 1+1+4*a.margin j ≤ a.C/8*(1+(m:ℝ))^7
    linarith only [big,small,mul_le_mul_of_nonneg_left pow (zero_le_one.trans num.big)]
  intro x y hx hy u v W
  have bound := walls num valid cold U hu j n level p q ν split K both x y (pass_source hx).1 hy.1
  obtain ⟨swap,left,right⟩ := supp num valid cold U hu j hi sp persist p hp ν hz q ref ang n
    level hw both K x y hx hy bound.1
  exact ⟨swap,left,right,wall_factor hk hm hy.1.2.2,eff n level both x y u v swap,bound.2⟩

end Orient.Swap.Str
