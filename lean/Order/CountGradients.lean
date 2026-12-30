import Order.CountExtra
import Order.FinePrice
import Order.FineStep

/-! Count the quantized gradients using the law that attains each
signature's budget. The laws may differ on every member of the family. -/
noncomputable section
open LJ Set Filter MeasureTheory
open scoped Classical
namespace Orient.Rec.Fibre
open Concrete Code

variable {r : Run} {j n : ℕ} {p : Period} {B : Book} {γ C : ℝ}

lemma gradient_budget (w : Window) (C : ℝ) :
    ∀ᶠ a in table w, 256*(128+gradientBudget a C) ≤ a.geometryBound ∧ 8 ≤ a.geometryBound := by
  apply table_iff.mpr
  refine .of_forall fun q => .of_forall fun η L _ Ct _ ct _ => ?_
  have big := after (by decide : 15 < 26)
    (fun h => 256*(128+gradientBudget (sample w q η L Ct ct h 0 0) C)) (by
      intro h j hj x
      simp only [gradientBudget,Code.threshold,sample,settings,Function.update_of_ne
        (show 6 ≠ j by omega)])
  filter_upwards [big,knobs_large (by decide : 15 < 26) 8] with h l t
  exact .of_forall fun _ _ _ => ⟨l.le,t.le⟩

theorem count_gradients (hc : 0 < C) (rig : Mesh.DiscreteRigidity C) (c : Context r j B)
    (mar : StarMargin r.a) (ha : r.a.analytic ≤ 1/1000) (g : 0 < γ) (u : γ < 1)
    (S : Finset Cloud) (adm : ∀ X ∈ S, affordable r B γ j p n X)
    (same : ∀ X ∈ S, ∀ Y ∈ S, outline r j p X = outline r j p Y) :
    Capacity (fun x : S => fineBins r γ j p x.val) (fun _ => gradientBudget r.a C*n) := by
  rcases S.eq_empty_or_nonempty with e|⟨Z,hz⟩
  · intro T _
    have f : T = ∅ := Finset.eq_empty_iff_forall_notMem.mpr
      (fun x _ => (Finset.nonempty_iff_ne_empty.mp ⟨_,x.property⟩) e)
    simp [f]
  let V := vertices r j p Z
  have hx (x : S) := (adm x.val x.property).1
  have eq (x : S) : V = vertices r j p x.val :=
    (Prod.mk.inj (Prod.mk.inj (Prod.mk.inj (Prod.mk.inj
      (Prod.mk.inj (same Z hz x.val x.property)).1).1).2).2).1
  let b (x : S) := encode r γ j p x.val
  choose μ hμ pay using fun x : S => (adm x.val x.property).2
  let Y (x : S) := (b x).placed p (∫ z, z ∂μ x)
  let E (x : S) := nodeFee r j p x.val (Y x) C
  refine capacity_bins c g u Subtype.val V E hx eq ?_ ?_ ?_
  · intro x Q _
    have pos : 0 ≤ ∑ A ∈ neighbours p (vertices r j p x.val) Q, localError r j p (Y x) A :=
      Finset.sum_nonneg fun _ _ => localError_nonneg ..
    exact le_trans (le_add_of_nonneg_left (by norm_num : (0:ℝ) ≤ 10000))
      (le_add_of_nonneg_right (mul_nonneg (by positivity) pos))
  · intro x Q q nr
    rw [eq x] at q nr ⊢
    exact fine_step hc rig c mar ha (hx x) q nr (congrFun (congrFun (congrFun
      (congrFun c.enc γ) j) p) x.val) g u (μ x) (hμ x)
  intro x
  rw [eq x]
  exact gradient_price hc c.ready (hx x) g u (μ x) (pay x)

theorem alphabet_bound : Uniform D fun r _ => ∀ j, r.Spaced j → AlphabetBound r j := by
  obtain ⟨C,hc,rig⟩ := Mesh.square_rigidity rigidity
  intro w
  filter_upwards [alphabet_partition w,context Rigid.charts w,star_margin w,
    patch_budget w C,gradient_budget w C] with a part ctx mar hp bg
  intro h v cold U hu j sp γ g u p n T m
  have c := ctx h v cold U hu j sp
  have t : 0 ≤ Code.threshold a := by linarith [show 10000 ≤ Code.threshold a from c.ready.threshold]
  have pos : 0 ≤ gradientBudget a C := by unfold gradientBudget; positivity
  have l : 0 ≤ a.geometryBound := by linarith [bg.2]
  apply double_count l
  rcases part h v cold U hu j sp γ g u p n T m with b|⟨S,adm,same,inj,z⟩
  · exact b.trans (le_mul_of_one_le_right (by positivity) (one_le_pow₀ (by norm_num)))
  have d := count_gradients hc rig c mar hp.1 g u S (fun X hx => (adm X hx).1) same
  exact z.trans (mul_le_mul_of_nonneg_left
    (extra_count c g u S (fun X hx => (adm X hx).1) same inj d bg.1 pos) (by positivity))

theorem word_length : Uniform D fun r B => ∀ j, r.Spaced j → Length r j B := by
  intro w
  filter_upwards [alphabet_bound w,gradient_budget w 1] with a h t
  exact fun m v c U hu j sp => length_of_alphabet rfl t.2 (h m v c U hu j sp)

end Orient.Rec.Fibre
