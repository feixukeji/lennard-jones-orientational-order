import Orient.Swap.Loc.Exterior

/-! Scales for the actual geometric refill. `Source` retains a single
nonzero preliminary summand, even if the probability of its bits is zero. -/
noncomputable section
open LJ LJ.Local Set Filter Orient.Concrete
open scoped Classical
namespace Orient.Swap

structure FillSize (a : Params) (j : ℕ) (l : ℝ) : Prop extends BandSize a j l where
  tight : 2*(a.c₁*a.τ) ≤ l*a.τ/4000
  tiny : 1000000*root8 (a.R j) ≤ l*a.τ*a.R j
  cp : 0 < a.c₁*a.τ
  τ : TestScale a
  gap : 4*a.η ≤ l

lemma fill_size (w : Window) : ∀ᶠ a in table w, Numeric a → a.Valid →
    ∀ U j, (run a U).Spaced j → FillSize a j ((run a U).spacing j) := by
  have scale : ∀ᶠ a in table w, (1000000*a.C/a.τ)^8 ≤ a.β ∧ 0 < a.c₁ ∧
      ∀ t ∈ Icc a.tlo a.thi, 8000*a.c₁ ≤ Exp.ell a.w.m a.w.n t := by
    obtain ⟨K,h⟩ := interval w
    let L := max 1 K
    have lp : 0 < L := lt_max_of_lt_left one_pos
    apply table_iff.mpr
    refine .of_forall fun _ => .of_forall fun _ _ _ _ _ _ _ => ?_
    filter_upwards [knobs_large (by decide : 8 < 26) (8000*L)] with x u
    have t : 0 < x 8 := by linarith
    filter_upwards [eventually_ge_atTop ((1000000*x 23/(x 7)⁻¹)^8)] with β hb
    refine fun _ _ => ⟨hb,inv_pos.mpr t,fun y hy => ?_⟩
    change 8000*(x 8)⁻¹ ≤ Exp.ell w.m w.n y
    apply le_of_mul_le_mul_left _ lp
    refine le_trans ?_ ((h L (le_max_right _ _)).pos _ hy)
    field_simp
    linarith
  filter_upwards [scale,band_size w,test_scale w,spacing_gap w] with a h s ts gap
  intro n v U j sp
  let l := (run a U).spacing j
  let r := root8 (a.R j)
  have b := s n v U j sp
  have t := ts.τ.1
  have lp : 0 < l := b.pos
  have cp := n.big
  have e := (sp.1 j le_rfl).1
  refine ⟨b,?_,?_,mul_pos h.2.1 t,ts,gap _ e⟩
  · have le : 8000*a.c₁ ≤ l := h.2.2 _ e
    change _ ≤ l*a.τ/4000
    linarith [mul_le_mul_of_nonneg_right le t.le]
  have p : 1000000*a.C/a.τ ≤ r := le_of_pow_le_pow_left₀ (by decide : 8 ≠ 0)
    (by unfold r root8; positivity) ((h.1.trans (radius_ge n j)).trans_eq (root8_pow _).symm)
  have rp : 1 ≤ r := Real.one_le_rpow
    (by exact_mod_cast (show 1 ≤ a.R j by have := b.big; omega)) (by norm_num)
  have u := (div_le_iff₀ t).mp (p.trans (le_self_pow₀ rp (by decide : 7 ≠ 0)))
  have h' : 1 ≤ a.C*l := n.pos _ e
  have num : 1000000 ≤ l*a.τ*r^7 := by linarith [mul_le_mul_of_nonneg_left u lp.le]
  change 1000000*r ≤ l*a.τ*a.R j
  rw [← show r^8 = a.R j from root8_pow _]
  linarith [mul_le_mul_of_nonneg_right num (zero_le_one.trans rp)]

structure Source (a : Params) (j : ℕ) (l : ℕ → ℝ) (p : Period) (ν : Channel)
    (B : Cloud) (F : Patch) : Prop where
  size : FillSize a j (l j)
  long : 48*K₀ a*a.R j ≤ p.L
  η : 0 < a.η
  good : F ∈ completions a j p ν B true
  on' : centreTerm a l j p ν.2.1 B ν.2.2 ν.1 ν.1 F ≠ 0

def Perturbed (a : Params) (j : ℕ) (l : ℕ → ℝ) (p : Period) (ν : Channel) (F Y : Patch) :=
  (∀ v, 5*a.R j ≤ rad v → Y v = F v) ∧
  ∀ v, ‖Y v - fillPatch (a.R j) (motion (a.R j) (l j) p ν) F v‖ ≤ 1/(a.R j:ℝ)^2

variable {a : Params} {j : ℕ} {l : ℕ → ℝ} {p : Period} {ν : Channel} {B : Cloud}
  {F Y : Patch} {v : Lattice}

def fitted (a : Params) (j : ℕ) (l : ℕ → ℝ) (p : Period) (ν : Channel) :=
  motion (a.R j) (l j) p ν

namespace Source
variable (h : Source a j l p ν B F)
include h

lemma big : 1000 ≤ (a.R j:ℝ) := by exact_mod_cast h.size.big
lemma one : 1 ≤ (a.R j:ℝ) := by linarith [h.big]
lemma rp : 0 < a.R j := by have := h.size.big; omega
lemma root : 1 ≤ root8 (a.R j) := Real.one_le_rpow h.one (by norm_num)
lemma reg : regularity a j F (fitted a j l p ν) ≠ 0 :=
  left_ne_zero_of_mul (right_ne_zero_of_mul h.on')

lemma close (hv : v ∈ patch (a.R j) true) :
    ‖F v-fitted a j l p ν v‖ ≤ 2*root8 (a.R j) := by
  have cp := h.size.τ.small.1
  have r := h.rp
  have z := Finset.prod_ne_zero_iff.mp (left_ne_zero_of_mul
    (left_ne_zero_of_mul (left_ne_zero_of_mul h.reg))) _ (in_extended hv)
  exact (cap_support (by positivity) z).trans
    (mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (by positivity)
      h.size.τ.small.2) (by norm_num))

lemma tiny : 1000000*root8 (a.R j) ≤ l j*a.R j :=
  h.size.tiny.trans (mul_le_mul_of_nonneg_right
    (mul_le_of_le_one_right h.size.pos.le h.size.τ.τ.2) (by positivity))

lemma err_small : 1/(a.R j:ℝ)^2 ≤ l j/10000 := by
  have b : 0 < (a.R j:ℝ) := Nat.cast_pos.mpr h.rp
  rw [div_le_div_iff₀ (by positivity) (by norm_num)]
  linarith [h.tiny,h.root,mul_le_mul_of_nonneg_left (le_self_pow₀ h.one (by decide : 2 ≠ 0))
    h.size.pos.le]

lemma err_unit : 1/(a.R j:ℝ)^2 ≤ 1 := (div_le_one (by have := h.rp; positivity)).mpr
  (one_le_pow₀ h.one)

lemma filled_near (pert : Perturbed a j l p ν F Y) (hv : rad v ≤ 6*a.R j) :
    ‖Y v-fitted a j l p ν v‖ ≤ smallDisp (a.R j) (l j) := by
  have e : ‖fillPatch (a.R j) (fitted a j l p ν) F v - fitted a j l p ν v‖ ≤
      2*root8 (a.R j) := by
    rw [fillPatch,add_sub_cancel_left,norm_smul,Real.norm_eq_abs]
    by_cases b : rad v ≤ 3*a.R j
    · rw [taper_zero h.rp b,abs_zero,zero_mul]; linarith [h.root]
    have t := depth_bounds (a.R j) v
    have u : |taper (a.R j) v| ≤ 1 := by
      rw [taper,abs_of_nonneg (sub_nonneg.mpr (pow_le_one₀ t.1 t.2))]
      exact sub_le_self _ (by positivity)
    exact (mul_le_of_le_one_left (norm_nonneg _) u).trans (h.close
      (in_patch (by omega) (by omega)))
  refine (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans ((add_le_add (pert.2 v) e).trans ?_)
  unfold smallDisp
  linarith [h.err_unit,h.root,h.tiny]

lemma centre_near : ‖ν.1-centre (a.R j) p ν‖ ≤ 2*a.R j :=
  (term_range h.size.τ h.one ⟨h.size.pos,by linarith [h.size.upper,h.size.pos]⟩ h.on').1

lemma long_center {x : Plane} (hv : rad v ≤ 6*a.R j)
    (e : ‖x-fitted a j l p ν v‖ ≤ smallDisp (a.R j) (l j)) :
    ‖x-ν.1‖ + 2*l j ≤ p.L/8 := by
  have a₁ := motion_upper h.size.toBandSize e (by exact_mod_cast hv : (rad v:ℝ) ≤ 6*a.R j)
  have c := h.centre_near
  rw [norm_sub_rev] at c
  have u := h.size.toBandSize.unit
  unfold smallDisp at u
  linarith [h.long,norm_sub_le_norm_sub_add_norm_sub x (centre (a.R j) p ν) ν.1,
    mul_le_mul_of_nonneg_right h.size.upper (Nat.cast_nonneg (α := ℝ) (a.R j)),h.size.pos]

end Source
end Orient.Swap
