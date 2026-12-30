import Orient.Vib.Gra.Count
import Orient.Vib.Gra.Mean

/-! Uniform root expansion at the mean and on every compatible lift,
including further conditioning. -/
noncomputable section
open MeasureTheory Finset Orient.Concrete
namespace Orient.Vib.Root

variable {r : Run} {B : Book} {j : ℕ} {γ : ℝ} {p : Period} {b : Record}
    {Q : Measure b.Space}

lemma on_dirac {x : b.Space} (h : x ∈ B.piece r γ j p b) :
    OnPiece B r γ j p b (Measure.dirac x) := by
  refine ⟨inferInstance,integrable_dirac (by finiteness),?_⟩
  simpa using h

lemma rank_count {η t R : ℝ} {y : b.Space} (hη : 0 < η) (ht : 1 ≤ t)
    (span : p.L ≤ R*t) (sep : separated p η (b.placed p y))
    (card : (b.placed p y).card = b.fixed+b.free) :
    (b.fixed:ℝ)+b.free ≤ (8*R/η+5)^2*t^2 := by
  apply (placed_count hη sep card).trans
  rw [← mul_pow]
  have h := p.pos
  apply pow_le_pow_left₀ (by positivity)
  have u := mul_le_mul_of_nonneg_right ht hη.le
  field_simp
  linarith

def Approximation (r : Run) (B : Book) (γ : ℝ) (j : ℕ) (p : Period)
    (b : Record) (y : b.Space) :=
  ∀ t R : ℝ, 1 ≤ t → 8*t ≤ p.L → p.L ≤ R*t →
    let C := (8*R/r.a.η+5)^2
    ∃ v : Labels b → Labels b → Lattice, (∀ i, v i i = 0) ∧
      (∀ i j, sepDist p (b.pos y j) (b.pos y i) < 2*t →
        ‖copyAt b p y v i j-b.pos y i‖ < 2*t) ∧
      ∀ x : b.Space, x = y ∨ x ∈ B.piece r γ j p b →
        |r.U j p (b.placed p x)-planeSum p (r.U j) b x v t| ≤
          r.a.budget j*C*(64*C+1)/t^2

theorem record_rank (v : r.a.Valid) (input : r.Input j) (spaced : r.Spaced j)
    (av : Available r.a) (enc : Encoding r j B) (hγ : 0 < γ) (hγ' : γ < 1)
    (piece : b.lift ∈ B.piece r γ j p b) (onP : OnPiece B r γ j p b Q)
    (close : ∀ x ∈ B.piece r γ j p b, b.rel p r.a.pairTol (∫ z, z ∂Q) x)
    (m : Margin r.a (r.spacing j)) :
    Approximation r B γ j p b (∫ z, z ∂Q) := by
  let y := ∫ z, z ∂Q
  obtain ⟨X,hX,eq⟩ := piece
  change B.encode γ j p X = b at eq
  have e := (enc γ hγ hγ' p).2 X hX
  rw [eq] at e
  obtain ⟨_,_,_,_,_,card,_,_,_,mean⟩ := e
  have sy := (mean Q onP).1
  have cy := (mean Q onP).2.1.trans card.symm
  have hd := (budget_le v.2.2.2.2.2.2.2.2.2.2.1 j).1
  intro t R ht hr span C
  have tp := zero_lt_one.trans_le ht
  have size := rank_count m.eta ht span sy cy
  obtain ⟨w,h0,hc,hw⟩ := localize (input.1 j le_rfl) (minL_le av spaced hX.1) hr
    hd tp y
  refine ⟨w,h0,hc,fun x hx => ?_⟩
  have info : b.rel p (1/4) y x ∧ separated p r.a.η (b.placed p x) ∧
      (b.placed p x).card = b.fixed+b.free := by
    rcases hx with hx|hx
    · rw [hx]
      exact ⟨fun i j u => by simp only [y,sub_self,norm_zero]; positivity,sy,cy⟩
    have q := mean (Measure.dirac x) (on_dirac hx)
    simp only [integral_dirac] at q
    exact ⟨fun i j u => (close x hx i j u).trans
      (mul_le_mul_of_nonneg_right (by linarith [m.small]) (norm_nonneg _)),
      q.1,q.2.1.trans card.symm⟩
  apply (hw x info.1 info.2.1 info.2.2).trans
  have c : 0 ≤ C := sq_nonneg _
  have a := total_cost (N := b.fixed+b.free) hd tp c (by rw [Nat.cast_add]; exact size)
  rw [Nat.cast_add] at a
  exact a

end Orient.Vib.Root
