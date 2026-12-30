import Order.PhysicalOperator

/-! Each occurrence of a physical test gets one intrinsic index. The
matching holds for functions of the whole lifted configuration, so it
is independent of further conditioning and of the selected deletions. -/
noncomputable section
open LJ Real Finset Filter MeasureTheory
open scoped Classical ENNReal
namespace Orient.Vib.Pinned
open Concrete Rec.Fibre

variable {b : Record} {p : Period} {Q : Measure b.Space} {r : Run} {j : ℕ} {B : Book} {γ : ℝ}

lemma fee_sum (val : r.a.Valid) (sp : r.Spaced j) (int : Interior r.a)
    (enc : Encoding r j B) (lo : 0 < γ) (hi : γ < 1)
    (piece : b.lift ∈ B.piece r γ j p b) (onP : OnPiece B r γ j p b Q)
    (G : Net b p (∫ x, x ∂Q) (r.spacing j) r.a.analytic)
    (hq : r.a.analytic ≤ 1/2000) (tc : TightCoverage r.a.analytic) (ge : 1024 ≤ r.a.deepFactor)
    (F : (b.Space → ℝ≥0∞) → ℕ) :
    let I := testsAt r j p b (∫ x, x ∂Q)
    (∑ d ∈ I, F (testFee r j p b d)) = ∑ d ∈ I, F (G.physicalFee r.a d) := by
  intro I
  obtain ⟨_,card,pin,fixed,_⟩ := Net.graph_fibre enc lo hi piece onP
  have hl : 0 < r.spacing j := Code.spacing_pos piece.choose_spec.1
  unfold I testsAt
  rw [sum_filter,sum_filter,Fintype.sum_prod_type,Fintype.sum_prod_type]
  refine sum_congr rfl fun i _ => ?_
  rw [Fintype.sum_sigma,Fintype.sum_sigma]
  refine sum_congr rfl fun k _ => ?_
  by_cases hd : deep r j p b (∫ x, x ∂Q) i k.val
  · simp only [ite_eq_left hd]
    have chart := G.chart_of_depth (i := i) (m := 2^k.val) hl (by linarith only [hq])
      tc fixed pin (one_le_pow₀ (by decide)) (fun z hz => by
        rw [Nat.cast_pow,Nat.cast_ofNat]
        exact le_trans (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right ge (by positivity)) hl.le) (hd.2 z hz))
    obtain ⟨a,h⟩ := Net.align_wall val sp int enc lo hi piece onP G hq card hd chart
    exact family_align (s := 2^k.val) (one_le_pow₀ (by decide))
      (fun x => Code.moved p b x ∘ testSource r p b i k.val) (G.physicalPatch i) a h
      (fun X => wall (√(2^k.val)*frob X / r.a.b)) F
  simp only [ite_eq_right hd]

theorem wall_order : Uniform D fun r B => ∀ j, r.Input j →
    ∀ γ : ℝ, 0 < γ → γ < 1 → ∀ p (b : Record) Q,
    b.lift ∈ B.piece r γ j p b → OnPiece B r γ j p b Q →
    let y := ∫ x, x ∂Q
    let L := B.walls r j p b y
    let I := testsAt r j p b y
    ∀ G : Net b p y (r.spacing j) r.a.analytic,
      ∃ e : Fin L.length ≃ ↥I, ∀ i, L.get i = G.physicalFee r.a (e i).val := by
  intro w
  filter_upwards [lemma42 w,free_uniform w,interior Rigid.charts w,analytic_precision w,
    tight_range w,deep_range w] with a code free int small tc ge
  intro num val cold U hu j inp γ lo hi p b Q piece onP y L I G
  have sp := (free num val cold U hu j inp).2
  exact list_equiv_sum L I (G.physicalFee a) fun F =>
    (wall_catalogue a U j p b y F).trans
      (fee_sum val sp int (code num val cold U hu j sp) lo hi piece onP G small tc ge F)

end Orient.Vib.Pinned
