import Order.DeepFactors
import Orient.Evo.Low.Labelled
import Orient.Rec.Increment

/-! A pointwise estimate for the sum over colours. We can use a
minimizer of the previous exit costs at the given free coordinates.
Only a finite minimum is involved. -/
noncomputable section
open LJ Real Filter Finset MeasureTheory
open scoped Classical ENNReal
namespace Orient.Rec
open Concrete Code

def colourWeight (B : Book) (r : Run) (γ : ℝ) (j : ℕ) (p : Period) (b : Record) (x : b.Space) :=
  ∑ σ ∈ colours B r γ j p b x, r.W j p (paintRecord b p x σ)

def exits (r : Run) (j : ℕ) (p : Period) (X : Cloud) :=
  ∑ i ∈ range j, r.exitRate i p X

variable {r : Run} {j : ℕ} {p : Period} {B : Book} {b : Record} {γ : ℝ} {x y : b.Space}

lemma colour_nonneg (B : Book) (r : Run) (γ : ℝ) (j : ℕ) (p : Period) (b : Record) (x : b.Space) :
    0 ≤ colourWeight B r γ j p b x :=
  sum_nonneg fun _ h => (mem_filter.mp h).2.1.2.2.1.le

lemma colour_ne (enc : Encoding r j B) (lo : 0 < γ) (hi : γ < 1) (he : 0 < r.a.η) :
    0 < colourWeight B r γ j p b x ↔ x ∈ B.piece r γ j p b := by
  constructor
  · intro pos
    obtain ⟨σ,mem,_⟩ := exists_ne_zero_of_sum_ne_zero pos.ne'
    exact ⟨paintRecord b p x σ,(mem_filter.mp mem).2⟩
  intro mem
  have fill := (colour_geometry enc lo hi he mem).2.2
  obtain ⟨Y,hY,eY⟩ := mem
  obtain ⟨σ,hσ,_⟩ := fill _ hY eY
  exact sum_pos (fun _ h => (mem_filter.mp h).2.1.2.2.1) ⟨σ,hσ⟩

lemma colour_upper (enc : Encoding r j B) (lo : 0 < γ) (hi : γ < 1)
    (gates : Gates r j) (hp : r.a.minL j ≤ p.L) (he : 0 < r.a.η)
    (eq : B.encode = encode r)
    (change : ∀ X, r.admissible j p X →
      |r.U j p X-r.zeroBit j p X| ≤ (selections r j p X).card)
    (walls : DeepWalls B r γ j p b y) (mem : x ∈ B.piece r γ j p b)
    (exit : ℝ) (paid : ∀ σ ∈ colours B r γ j p b x, exit ≤ exits r j p (paintRecord b p x σ)) :
    let L := B.walls r j p b y
    log (colourWeight B r γ j p b x) + exit + (∑ i : Fin L.length, (L.get i x).toReal) ≤
      r.a.β*r.a.μ*(b.fixed+b.free:ℕ) + r.smooth j p (b.placed p x) + b.selected.card := by
  intro L
  let M := r.a.β*r.a.μ*(b.fixed+b.free:ℕ) + r.smooth j p (b.placed p x) + b.selected.card
  let X := paintRecord b (n := r.a.topBit j+1) p x
  have step (σ) (h : σ ∈ colours B r γ j p b x) :
      r.W j p (X σ) ≤ exp (M-exit)*r.bits j p (X σ) (X σ) := by
    obtain ⟨adm,e⟩ := (mem_filter.mp h).2
    have info := (enc γ lo hi p).2 _ adm
    rw [e] at info
    have count : b.fixed + b.free = (X σ).card := info.2.2.2.2.2.1
    rw [eq] at e
    have sel : selections r j p (X σ) = b.selected := congrArg Record.selected e
    have delta : |r.U j p (X σ) - r.U j p (b.placed p x)| ≤ b.selected.card := by
      have cost := change _ adm
      rw [Run.zeroBit,paint_zero,sel] at cost
      exact cost
    have pts : points (X σ) = points (b.placed p x) := Subtype.ext (paint_points σ)
    have bits := (Evo.bits_unit gates hp (X := X σ) ⟨adm.2.2.2.2,adm.2.2.2.1⟩).1
    rw [Run.W]
    apply mul_le_mul_of_nonneg_right _ bits
    refine (mul_le_of_le_one_right (exp_pos _).le (Evo.hard_unit ..).2).trans
      (exp_le_exp.mpr ?_)
    change r.a.β*r.a.μ*(X σ).card - exits r j p (X σ) + r.smooth j p (X σ) ≤ M-exit
    unfold M Run.smooth
    rw [pts,count]
    exact (by linarith only [(abs_le.mp delta).2,show exit ≤ exits r j p (X σ) from paid _ h])
  have sum := (sum_le_sum step)
  rw [← mul_sum] at sum
  have bits := (deep_factors enc lo hi gates hp he walls mem).2
  have upper : colourWeight B r γ j p b x ≤
      exp (M-exit-(∑ i : Fin L.length, (L.get i x).toReal)) := by
    rw [sub_eq_add_neg (M-exit),exp_add]
    exact sum.trans (mul_le_mul_of_nonneg_left bits (exp_pos _).le)
  have bound := (log_le_iff_le_exp ((colour_ne enc lo hi he).mpr mem)).mpr upper
  change _ ≤ M
  linarith only [bound]

theorem colour_minimum : Uniform D fun r B => ∀ j, r.Input j → r.Spaced j → Gates r j →
    ∀ p (b : Record) (γ : ℝ), 0 < γ → γ < 1 → ∀ x ∈ B.piece r γ j p b,
    ∃ X, r.admissible j p X ∧ B.encode γ j p X = {b with lift := x} ∧
    ∀ y, DeepWalls B r γ j p b y →
    let L := B.walls r j p b y
    (∀ i : Fin L.length, L.get i x ≠ ⊤) ∧
    log (colourWeight B r γ j p b x) + exits r j p X + (∑ i : Fin L.length, (L.get i x).toReal) ≤
      r.a.β*r.a.μ*(b.fixed+b.free:ℕ) + r.smooth j p (b.placed p x) + b.selected.card := by
  intro w
  filter_upwards [lemma42 w,zero_correction w,available w] with a code delta av
  intro num val cold U hu j inp sp gates p b γ lo hi x mem
  let r := D.run a U
  let B := D.book a U
  have enc := code num val cold U hu j sp
  have hp := Evo.reference_minL av sp mem.choose_spec.1.1
  have fill := (colour_geometry enc lo hi val.2.2.1 mem).2.2
  obtain ⟨σ,hσ,_⟩ := fill _ mem.choose_spec.1 mem.choose_spec.2
  obtain ⟨τ,ht,least⟩ := (colours B r γ j p b x).exists_min_image
    (fun v => exits r j p (paintRecord b p x v)) ⟨σ,hσ⟩
  refine ⟨_,(mem_filter.mp ht).2.1,(mem_filter.mp ht).2.2,fun y walls =>
    ⟨(deep_factors enc lo hi gates hp val.2.2.1 walls mem).1,?_⟩⟩
  exact colour_upper enc lo hi gates hp val.2.2.1 rfl (delta num val cold U hu j inp sp p)
    walls mem _ least

end Orient.Rec
