import Orient.Rec.Fibre.Observed
import Orient.Rec.Fibre.Contrast

noncomputable section
open LJ LJ.Exp Filter MeasureTheory
open scoped Classical
namespace Orient.Rec.Fibre
open Concrete Code Mesh

def patchBudget (C : ℝ) (a : Params) :=
  16*chargeFactor C*(Gen.spacing a.w.m a.w.n)^2/a.b^2

lemma patch_budget (w : Window) (C : ℝ) :
    ∀ᶠ a in table w, a.analytic ≤ 1/1000 ∧ patchBudget C a ≤ a.geometryBound/(8*67^2) := by
  apply table_iff.mpr
  refine .of_forall fun q => .of_forall fun η L _ Ct _ ct _ => ?_
  filter_upwards [knobs_large (by decide : 2 < 26) 1000,after (by decide : 15 < 26) (fun h =>
    16*chargeFactor C*(Gen.spacing w.m w.n)^2/(h 9)⁻¹^2*(8*67^2))
    (by intro h j hj x; simp [Function.update_of_ne (show 9 ≠ j by omega)])] with h t b
  exact .of_forall fun _ _ _ =>
    ⟨by rw [one_div]; exact inv_anti₀ (by norm_num) t.le,(le_div_iff₀ (by norm_num)).mpr b.le⟩

variable {r : Run} {j : ℕ} {p : Period} {Y : Cloud} {a : Plane × ℕ}

theorem local_of_test (R : Ready r j) {C : ℝ} (hc : 0 < C) (rig : DiscreteRigidity C)
    (budget : patchBudget C r.a ≤ r.a.geometryBound/(8*67^2)) (h : ChargedTest r j p Y a) :
    localCharge r j p Y a := by
  have b := R.valid.2.2.2.2.2.2.2.1
  have v := R.valid.2.2.2.1.trans_le (R.spaced.1 j le_rfl).1.1
  have l : 0 < r.spacing j := ell_pos (hn _) r.a.w.hm (zero_lt_one.trans v)
  have u : r.spacing j ≤ Gen.spacing r.a.w.m r.a.w.n := ell_le (hn _) r.a.w.hm v.le
  let E := patchError r j p Y a.1 a.2
  obtain ⟨P,m,f,t,q⟩ := h
  have ep : 0 ≤ E := by
    obtain ⟨e,_,w⟩ := m
    exact (Finset.sum_nonneg (fun _ _ => sq_nonneg _)).trans w
  have test := test_bound hc rig (by positivity) l m t
  push_cast at test
  have pos : 0 ≤ chargeFactor C := by unfold chargeFactor; positivity
  have w := test.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ l.le u 2) pos) ep)
  have sq := pow_le_pow_left₀ (by positivity) q 2
  rw [mul_pow,Real.sq_sqrt (by positivity)] at sq
  apply le_trans _ (mul_le_mul_of_nonneg_right budget ep)
  rw [patchBudget,div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
  linarith only [w,mul_le_mul_of_nonneg_left sq (show (0:ℝ) ≤ 2^a.2 by positivity)]

def LocalCharges (r : Run) (j : ℕ) (B : Book) :=
  ∀ γ p X, r.admissible j p X →
    let b := B.encode γ j p X
    ∀ Q, OnPiece B r γ j p b Q → ∀ a ∈ b.selected,
      localCharge r j p (b.placed p (∫ z, z ∂Q)) a

theorem local_charges (rig : Rigidity) (charts : Charts) :
    Uniform D fun r B => ∀ j, r.Spaced j → LocalCharges r j B := by
  obtain ⟨C,hC,F⟩ := square_rigidity rig
  intro w
  filter_upwards [context charts w,patch_budget w C] with a c h
  intro ha hv hc U hu j sp γ p X hx b Q hQ t ht
  have g := c ha hv hc U hu j sp
  exact local_of_test g.ready hC F h.2 (g.charge h.1 hx rfl Q hQ t ht)

end Orient.Rec.Fibre
