import Orient.Swap.Lifts
import Orient.Swap.Mass

/-! (6.4) Forgetting the supplied labels. Counting at one corner of the
period is enough. We pack the *lifted displacements* at this corner, so a
fourth-power packing bound suffices and no choice of a fundamental lift is needed. -/
noncomputable section
open LJ LJ.Local Set Filter Orient.Concrete
open scoped Classical ENNReal
namespace Orient.Swap

variable {a : Params} {j : ℕ} {p : Period} {ν : Channel} {l : ℝ} {X : Cloud}

def Lifts (a : Params) (j : ℕ) (l : ℝ) (p : Period) (ν : Channel) (X : Cloud) :=
  {u : Patch // ∃ D, sewing a j l p ν true true X u D}

def corner (R : ℕ) : Lattice := (-(50:ℤ)*R,-(50:ℤ)*R)
def disp (s : Lifts a j l p ν X) (v : Lattice) := (Real.sqrt a.β)⁻¹ • s.val v

lemma disp_separated (hb : 0 < a.β) (hL : a.η ≤ (torus a j l p ν).L)
    (hs : separated (torus a j l p ν) a.η X) (s t : Lifts a j l p ν X)
    {v : Lattice} (hv : v ∈ ringSet (a.R j)) (hne : s.val v ≠ t.val v) :
    a.η ≤ ‖disp s v - disp t v‖ := by
  let Y := fun (u : Lifts a j l p ν X) => physical a j l p ν u.val v
  let q := torus a j l p ν
  have mem (u : Lifts a j l p ν X) : (q.wrap (Y u),∅) ∈ X := by
    obtain ⟨D,h⟩ := u.property
    have e := h.2.2.2.1
    exact e.symm ▸ Finset.mem_union_left _ (Finset.mem_image.mpr ⟨v,hv,rfl⟩)
  have ne : Y s ≠ Y t := by
    intro e
    have h := add_left_cancel e
    exact hne ((rotP (angle (a.R j) p ν)).injective
      ((smul_right_inj (by positivity : (Real.sqrt a.β)⁻¹ ≠ 0)).mp h))
  have H := wrapped_sep hs hL (mem s) (mem t) ne
  simp only [Y,physical,add_sub_add_left_eq_sub,← smul_sub,← map_sub,norm_smul,
    LinearIsometryEquiv.norm_map] at H
  simpa only [disp,← smul_sub,norm_smul] using H

lemma edge (s : Lifts a j l p ν X)
    {v w : Lattice} (hv : v ∈ ringSet (a.R j)) (hw : w ∈ ringSet (a.R j))
    (e : hex (w-v) = 1) (hb : 0 < a.β) :
    ‖disp s v - disp s w‖ ≤ a.η/4 := by
  obtain ⟨D,h⟩ := s.property
  have H := h.2.2.2.2.2.2 v hv w hw 0 (by simpa using e)
  have b := Real.sqrt_pos.mpr hb
  rw [disp,disp,← smul_sub,norm_smul,Real.norm_of_nonneg (by positivity),
    inv_mul_le_iff₀ b]
  exact H.trans (mul_le_mul_of_nonneg_left (min_le_left _ _) b.le)

lemma corner_sep (hb : 0 < a.β) (hη : 0 < a.η) (hR : 0 < a.R j)
    (hL : a.η ≤ (torus a j l p ν).L) (hs : separated (torus a j l p ν) a.η X)
    (s t : Lifts a j l p ν X) (ne : s ≠ t) :
    a.η ≤ ‖disp s (corner (a.R j)) - disp t (corner (a.R j))‖ := by
  apply disp_separated hb hL hs s t (ring_mem.mpr (by omega))
  intro eq
  have prop : ∀ v ∈ ringSet (a.R j), s.val v = t.val v := by
    refine ring_connected hR (fun v => s.val v = t.val v) ?_ eq
    intro v hv w hw adj ev
    by_contra en
    have h := disp_separated hb hL hs s t hw en
    have d : disp s v = disp t v := by rw [disp,disp,ev]
    have d₁ := edge s hv hw adj hb
    rw [norm_sub_rev,d] at d₁
    have d₂ := edge t hv hw adj hb
    linarith [norm_sub_le_norm_sub_add_norm_sub (disp s w) (disp t v) (disp t w)]
  apply ne
  refine Subtype.ext (funext fun v => ?_)
  by_cases hv : v ∈ ringSet (a.R j)
  · exact prop v hv
  exact (s.property.choose_spec.1 v hv).trans (t.property.choose_spec.1 v hv).symm

lemma disp_le (s : Lifts a j l p ν X) (hb : 0 < a.β) (hR : 0 < a.R j) :
    ‖disp s (corner (a.R j))‖ ≤ a.C*(a.R j:ℝ)^(1/8:ℝ) := by
  have h := s.property.choose_spec.2.2.2.2.2.1 (corner (a.R j)) (ring_mem.mpr (by omega))
  rw [disp,norm_smul,Real.norm_of_nonneg (by positivity),inv_mul_le_iff₀ (Real.sqrt_pos.mpr hb)]
  exact h.trans_eq (by ring)

def Pack (η K : ℝ) : Prop :=
  ∀ {ι : Type} (S : Finset ι) (y : ι → Plane), Local.Sep η y S →
    ∀ z : Plane, ∀ r : ℝ, 0 ≤ r → (∀ i ∈ S, ‖y i - z‖ ≤ r) →
      (S.card : ℝ) ≤ K * (1 + r ^ 2) ^ 2

lemma pack_scale {K : ℝ} (hk : 0 < K) (hc : 1 ≤ a.C) (hr : 1 ≤ (a.R j : ℝ))
    (hm : K*(1+a.C^2)^2 ≤ a.R j) :
    K * (1 + (a.C*(a.R j:ℝ)^(1/8:ℝ)) ^ 2) ^ 2 ≤ a.C * (a.M j:ℝ)^2 := by
  let t := (a.R j:ℝ)^(1/8:ℝ)
  have h1 : 1 ≤ t := Real.one_le_rpow hr (by norm_num)
  have h4 : t^4 ≤ a.R j := by
    rw [show t^4 = (a.R j : ℝ)^((1/8:ℝ)*(4:ℕ)) from
      (Real.rpow_mul_natCast (by positivity) _ _).symm]
    exact (Real.rpow_le_rpow_of_exponent_le hr (by norm_num : (1/8:ℝ)*(4:ℕ) ≤ 1)).trans_eq
      (Real.rpow_one _)
  have hR : (a.R j:ℝ) ≤ a.M j := by
    simp only [Params.M,Nat.cast_mul,Nat.cast_ofNat]
    linarith
  calc
    _ ≤ K * ((1+a.C^2)*t^2)^2 := by gcongr; nlinarith [mul_pow a.C t 2]
    _ = K*(1+a.C^2)^2*t^4 := by ring
    _ ≤ (a.R j:ℝ)*(a.R j:ℝ) := mul_le_mul hm h4 (by positivity) (by positivity)
    _ ≤ a.C*(a.M j:ℝ)^2 := by
      rw [← pow_two]
      exact (pow_le_pow_left₀ (by positivity) hR _).trans (le_mul_of_one_le_left (by positivity) hc)

lemma torus_eq {r : Run} {q : Period} (href : r.reference j q)
    (ha : q.angle = angle (r.a.R j) p ν) :
    torus r.a j (r.spacing j) p ν = q := by
  unfold Run.reference at href
  cases q with
  | mk L θ pos =>
    change L = _ at href
    change θ = _ at ha
    subst L θ
    simp only [torus,ite_eq_left pos]

def PinScale (a : Params) := a.η ≤ 1 ∧ ∃ K, 0 < K ∧ Pack a.η K ∧ K*(1+a.C^2)^2 ≤ a.β

lemma pin_scale (w : Window) : ∀ᶠ a in table w, PinScale a := by
  apply table_iff.mpr
  refine .of_forall fun q => ?_
  filter_upwards [self_mem_nhdsWithin, (ge_mem_nhds (by norm_num : (0:ℝ) < 1)).filter_mono
    nhdsWithin_le_nhds] with η hη e
  obtain ⟨K,hk,_,_,pk⟩ := packing_all (show 0 < η from hη)
  intro L _ Ct _ ct _
  exact .of_forall fun h => (eventually_ge_atTop (K*(1+(h 23)^2)^2)).mono
    fun β hb _ _ => ⟨e,K,hk,pk,hb⟩

set_option maxHeartbeats 700000 in
theorem pin_bound {U : Correction} (n : Numeric a) (c : a.Cold) (v : a.Valid)
    (scale : PinScale a) (sp : (run a U).Spaced j) {q : Period}
    (ref : (run a U).reference j q) (ha : q.angle = (run a U).fitAngle j p ν)
    (hX : separated q a.η X) :
    (run a U).pinMass j p ν X ∈ Icc 0 (a.C * (a.M j:ℝ)^2) := by
  let r := run a U
  have e : torus a j (r.spacing j) p ν = q := torus_eq (r := r) (p := p) (ν := ν) ref ha
  obtain ⟨hη,K,hk,pk,threshold⟩ := scale
  have hL : a.η ≤ q.L := by
    rw [show q.L = a.M j*r.spacing j from ref]
    exact (hη.trans (le_add_of_nonneg_left (Nat.cast_nonneg j))).trans
      (c.2.2.2.2.2.2.2.2.2 j _ (sp.1 j le_rfl).1)
  have hb : 1 ≤ a.β := by linarith [n.cold,n.big]
  have hR : a.β ≤ (a.R j:ℝ) := by
    simp only [Params.R,Nat.cast_mul]
    have he : 1 ≤ (a.B^j : ℕ) := one_le_pow₀ (by have := n.base; omega)
    exact (show a.β ≤ a.β^2 by nlinarith).trans ((Nat.le_ceil _).trans
      (le_mul_of_one_le_right (by positivity) (by exact_mod_cast he)))
  have hr := hb.trans hR
  have hr' : 0 < a.R j := Nat.cast_pos.mp (zero_lt_one.trans_le hr)
  constructor
  · exact tsum_nonneg fun _ => (Real.exp_pos _).le
  change pinMass a r.spacing j p ν X ≤ _
  unfold pinMass
  refine Real.tsum_le_of_sum_le (fun _ => (Real.exp_pos _).le) fun S => ?_
  have sep : Local.Sep a.η (fun s : Lifts a j (r.spacing j) p ν X => disp s (corner (a.R j))) S :=
    fun s _ t _ => corner_sep c.1 v.2.2.1 hr' (e.symm ▸ hL) (e.symm ▸ hX) s t
  have b := pk S _ sep 0 (a.C*(a.R j:ℝ)^(1/8:ℝ))
    (mul_nonneg c.2.1.le (Real.rpow_nonneg (by positivity) _))
    (fun i _ => by rw [sub_zero]; exact disp_le i c.1 hr')
  refine le_trans (b := (S.card:ℝ)) ?_ (b.trans (pack_scale hk n.big hr (threshold.trans hR)))
  simpa using Finset.sum_le_card_nsmul S
    (fun u => Real.exp (-pinEnergy (a.R j) (Run.periodField (a.M j) u.val))) 1
    (fun _ _ => Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by unfold pinEnergy; positivity)))

lemma forget {r : Run} {q : Period} (hη : 0 < r.a.η)
    (h : ∀ X, separated q r.a.η X →
      r.pinMass j p ν X ∈ Icc 0 (r.a.C*(r.a.M j:ℝ)^2)) :
    r.Zot j p q ν ≤ ENNReal.ofReal (r.a.C*(r.a.M j:ℝ)^2)*r.Zbad j q := by
  unfold Run.Zot Run.Zbad
  rw [← mass_scale ENNReal.ofReal_ne_top]
  refine mass_mono fun Y _ => ?_
  by_cases bad : r.bad j q Y
  · simp only [ite_eq_left bad]
    by_cases sep : separated q r.a.η Y
    · rw [mul_comm,ENNReal.ofReal_mul (h Y sep).1]
      exact mul_le_mul_left (ENNReal.ofReal_le_ofReal (h Y sep).2) _
    simp [Run.W,hard_zero hη sep]
  simp [bad]

end Orient.Swap
