import Orient.Rec.Scale
import Orient.Rec.Round
import Orient.Rec.Margin

noncomputable section
open LJ LJ.Local Set Filter Topology
open scoped Classical
namespace Orient.Concrete.Code

def Regular (r : Run) (j : ℕ) (p : Period) (X : Cloud) (Q : Cell) :=
  Q ∈ leaves r.a (r.a.M j) p (fixed r j p X) ∧ threshold r.a ≤ side (r.a.M j) Q

lemma fine_enough (w : Window) {q₀ C : ℝ} (h₀ : 0 < q₀) (hc : 0 < C) :
    ∀ᶠ a in table w, 0 < prec a ∧ prec a ≤ 1/1000 ∧ 2*prec a < a.η ∧
      ∀ j, 0 < a.tol j ∧ a.tol j ≤ q₀ ∧ C*Real.sqrt (a.tol j) ≤ prec a / 3 := by
  apply table_iff.mpr
  refine .of_forall fun q => ?_
  filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0:ℝ) < 1)] with η he
  intro L _ Ct _ ct _
  let f := fun h : ℕ → ℝ => η*(h 5)⁻¹/(10000*(10000*(1+h 6)))
  have af := after (by decide : 7 < 26) (fun h => ((3*C)/f h)^2) (by
    intro h l hl x
    simp [f,Function.update_of_ne (show 5 ≠ l by omega),Function.update_of_ne (show 6 ≠ l by omega)])
  filter_upwards [af,knobs_large (by decide : 5 < 26) 1,knobs_large (by decide : 6 < 26) 0,
    knobs_large (by decide : 7 < 26) q₀⁻¹] with h hf h5 h6 h7
  have hη := he.1
  have h5' : 0 < h 5 := by linarith
  have h7' := (inv_pos.mpr h₀).trans h7
  have small : f h < η/1000 := by
    have t := inv_le_one_of_one_le₀ h5.le
    unfold f
    rw [div_lt_iff₀ (by positivity)]
    nlinarith [mul_le_of_le_one_right hη.le t]
  have pf : 0 < f h := by unfold f; positivity
  refine .of_forall fun β t _ => ⟨pf,show f h ≤ 1/1000 by linarith [he.2],
    show 2*f h < η by linarith,fun j => ?_⟩
  let a := sample w q η L Ct ct h β t
  have le : a.tol j ≤ (h 7)⁻¹ := by
    simp only [a,Params.tol,sample,settings]
    linarith [show 0 < (h 7)⁻¹/8*(1/(j+1:ℝ)) by positivity,inv_pos.mpr h7']
  have lo : 0 < a.tol j := by
    simp only [a,Params.tol,sample,settings]
    have hu : 0 ≤ 1-1/(j+1:ℝ) := sub_nonneg.mpr
      ((div_le_one (by positivity)).mpr (by simp))
    positivity
  refine ⟨lo,le.trans (by simpa using inv_anti₀ (inv_pos.mpr h₀) h7.le),?_⟩
  change C * Real.sqrt (a.tol j) ≤ f h / 3
  rw [← le_div_iff₀' hc]
  apply Real.sqrt_le_iff.mpr
  refine ⟨by positivity,le.trans ?_⟩
  have e := inv_anti₀ (by positivity : 0 < ((3*C)/f h)^2) hf.le
  convert e using 1
  field_simp

variable {r : Run} {j : ℕ} {p : Period} {X : Cloud} {Q : Cell}

lemma side_eq (hr : r.reference j p) (Q : Cell) :
    side (r.a.M j) Q * r.spacing j = p.L / 2^Q.1 := by
  rw [hr,side]; ring

lemma local_dist (hx : r.admissible j p X) {x : Plane}
    (h : x ∈ localSet p Q (support p X)) :
    ‖(r.spacing j)⁻¹ • (x-ctr p Q)‖ ≤ 6*side (r.a.M j) Q := by
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr (spacing_pos hx)),
    inv_mul_le_iff₀ (spacing_pos hx)]
  have e := (norm_gauge p _).trans (mul_le_mul_of_nonneg_left h.2 (by norm_num : (0:ℝ) ≤ 2))
  linarith [side_eq hx.1 Q,show 3*p.L/2^Q.1 = 3*(p.L/2^Q.1) by ring]

lemma finite_local (p : Period) (Q : Cell) (S : Config) : (localSet p Q S.val).Finite := by
  apply (S.2 (2*(3*p.L/2^Q.1)+‖ctr p Q‖)).subset
  intro y hy
  refine ⟨hy.1,mem_closedBall_zero_iff.mpr ?_⟩
  have e := norm_add_le (y-ctr p Q) (ctr p Q)
  rw [sub_add_cancel] at e
  linarith [hy.2,norm_gauge p (y-ctr p Q)]

end Orient.Concrete.Code
