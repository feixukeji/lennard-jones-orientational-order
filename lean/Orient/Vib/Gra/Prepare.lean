import Orient.Vib.Gra.Deep
import Orient.Vib.Gra.Discs
import Orient.Vib.Gra.Actual
import Orient.Vib.Gra.Twist
import Orient.Design.Calibration

/-! Data that can be prepared directly on an encoded fibre before
constructing the two energies. -/
noncomputable section
open MeasureTheory Filter Set Orient.Concrete
open scoped ENNReal
namespace Orient.Vib

lemma relative_range (w : Window) :
    ∀ᶠ a in table w, a.ε < 1 ∧ 2*a.ε/(1-a.ε) ≤ a.pairTol := by
  apply table_iff.mpr
  refine .of_forall fun _ => .of_forall fun _ _ _ _ _ _ _ => ?_
  have k := after (by decide : 5 < 26) (fun h => 1+2*h 3)
    (by intro h j hj x; simp [Function.update_of_ne (by omega : 3 ≠ j)])
  filter_upwards [k,knobs_large (by decide : 3 < 26) 1] with h he hp
  refine .of_forall fun _ _ _ => ?_
  change (h 5)⁻¹ < 1 ∧ 2*(h 5)⁻¹/(1-(h 5)⁻¹) ≤ (h 3)⁻¹
  have u : 1 < h 5 := by linarith
  have x := inv_lt_one_of_one_lt₀ u
  have y : 0 < h 3 := by linarith
  have z : 0 < h 5 := by linarith
  refine ⟨x,(div_le_iff₀ (sub_pos.mpr x)).mpr ?_⟩
  field_simp
  linarith

structure Prepared (r : Run) (B : Book) (j : ℕ) (γ : ℝ) (p : Period)
    (b : Record) (Q : Measure b.Space) (f : Fans b p (∫ x, x ∂Q) (r.spacing j)) : Prop where
  margin : Margin r.a (r.spacing j)
  area : Occupied b p (∫ x, x ∂Q) (r.spacing j) r.a.analytic f
  atlas : Atlas b p (∫ x, x ∂Q) (r.spacing j)
  labels : Fans.Labels (b := b) (p := p) (y := ∫ x, x ∂Q)
  initial : ∃ g : MovingFrame f, g.twist = f.rotation g.angle ∧
    ∀ v, (g.path v).energy ≤
      4998*deviation p (r.spacing j) r.a.analytic (b.placed p (∫ x, x ∂Q))
  relative : ∀ x ∈ B.piece r γ j p b, b.rel p r.a.pairTol (∫ z, z ∂Q) x
  roots : Root.Approximation r B γ j p b (∫ z, z ∂Q)
  deep : Root.DeepApproximation r B γ j p b (∫ z, z ∂Q)
  walls : ∀ A : Frames b, ∀ i, Nonempty (ActualWall b A r.a.β Q
    ((B.walls r j p b (∫ x, x ∂Q)).get i))

theorem prepare {a : Params} {U : Correction} {j : ℕ} {γ : ℝ} {p : Period}
    {b : Record} {Q : Measure b.Space}
    (v : a.Valid) (cold : a.Cold) (margin : Margin a ((D.run a U).spacing j))
    (av : Available a) (input : (D.run a U).Input j) (spaced : (D.run a U).Spaced j)
    (coverage : DiscCoverage a.analytic) (buffer : 2 ≤ a.buffer)
    (bound : a.ε < 1 ∧ 2*a.ε/(1-a.ε) ≤ a.pairTol)
    (enc : Encoding (D.run a U) j (D.book a U)) (hγ : 0 < γ) (hγ' : γ < 1)
    (piece : b.lift ∈ (D.book a U).piece (D.run a U) γ j p b)
    (onP : OnPiece (D.book a U) (D.run a U) γ j p b Q)
    {f : Fans b p (∫ x, x ∂Q) ((D.run a U).spacing j)}
    (occ : Occupied b p (∫ x, x ∂Q) ((D.run a U).spacing j) a.analytic f) :
    Prepared (D.run a U) (D.book a U) j γ p b Q f := by
  have rel := record_relative enc hγ hγ' piece onP (by exact v.2.2.2.2.2.2.2.2.1.le) bound.1
  have close : ∀ x ∈ (D.book a U).piece (D.run a U) γ j p b,
      b.rel p a.pairTol (∫ z, z ∂Q) x := fun x hx i j z =>
    (rel x hx i j z).trans (mul_le_mul_of_nonneg_right bound.2 (norm_nonneg _))
  have roots := Root.record_rank v input spaced av enc hγ hγ' piece onP close margin
  have deep := Root.deep_approximation v input enc hγ hγ' piece onP roots
  obtain ⟨X,hX,e⟩ := piece
  change (D.book a U).encode γ j p X = b at e
  have g := (enc γ hγ hγ' p).2 X hX
  rw [e] at g
  obtain ⟨_,_,_,fixed,_,card,_,_,_,mean⟩ := g
  have labels := Fans.labels margin.eta ((mean Q onP).2.1.trans card.symm) (mean Q onP).1
  have pos : 0 < (D.run a U).spacing j := by linarith [margin.gap,margin.eta]
  have span : 13/10 ≤ (a.buffer:ℝ) := by
    have : (2:ℝ) ≤ a.buffer := by exact_mod_cast buffer
    linarith
  have stars := free_buffer pos (mul_le_mul_of_nonneg_right span pos.le) (mean Q onP).2.2.2.1
  have atlas := free_atlas coverage pos fixed (fun i => (stars i).1)
  refine ⟨margin,occ,atlas,labels,occ.initial_frame labels,close,roots,deep,?_⟩
  exact fun A i => actual_walls (U := U) (j := j) (p := p) (y := ∫ x, x ∂Q)
    v.2.2.2.2.2.2.2.1 cold.1 A Q (List.get_mem _ i)

end Orient.Vib
