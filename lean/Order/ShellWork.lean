import Order.PairSlots

noncomputable section
open LJ Real Finset MeasureTheory Filter
open scoped Classical
namespace Orient.Vib.Pinned
open Concrete

def jumpSize {b : Record} (S : Shell b) (u : b.Space) :=
  ∑ e ∈ S.pairs, ‖jump b e.1 e.2 u‖^2

theorem shell_work (w : Window) :
    ∃ K > 0, ∀ᶠ a in table w, ∀ T ≥ (1:ℝ), ∀ {b : Record} {p : Period} {y : b.Space}
      {S : Shell b}, S.valid p y T →
      ContDiff ℝ 2 (S.energy a p y) ∧ ∀ u,
        |S.energy a p y u| ≤ K/T^8 * jumpSize S u ∧ ∀ v,
        (fderiv ℝ (S.energy a p y) u v)^2 ≤
          (K/T^8 * jumpSize S u) * (K/T^8 * jumpSize S v) := by
  obtain ⟨B, hB, base⟩ := Mod.pair_base w one_pos
  obtain ⟨_, _, variation⟩ := shell_variation w
  refine ⟨B/2, by positivity, ?_⟩
  filter_upwards [base, variation] with a bound smooth
  intro T hT b p y S valid
  have sm := (smooth hT valid).1
  let Z := S.displacement p y
  let J (e : b.Label × b.Label) := jump b e.1 e.2
  have jet (e) (he : e ∈ S.pairs) := bound (Z e) (hT.trans (valid e he).2.1.1)
  have weighted (f g : b.Label × b.Label → ℝ) (hg : ∀ e, 0 ≤ g e)
      (hf : ∀ e ∈ S.pairs, |f e| ≤ B/‖Z e‖^8 * g e) :
      |(∑ e ∈ S.pairs, S.weight e.1 e.2 * f e)/2| ≤ B/2/T^8 * ∑ e ∈ S.pairs, g e := by
    rw [abs_div, abs_of_pos (by norm_num : (0:ℝ) < 2), div_right_comm,
      div_mul_eq_mul_div, mul_sum]
    apply div_le_div_of_nonneg_right _ (by norm_num)
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun e he => ?_)
    have wt := (valid e he).1
    rw [abs_mul, abs_of_nonneg wt.1]
    refine (mul_le_of_le_one_left (abs_nonneg _) wt.2).trans ((hf e he).trans ?_)
    have pos := zero_lt_one.trans_le hT
    exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left hB.le (pow_pos pos 8)
      (pow_le_pow_left₀ pos.le (valid e he).2.1.1 8)) (hg e)
  refine ⟨sm, fun u => ⟨?_, fun v => ?_⟩⟩
  · exact weighted (fun e => pair a (Z e) (J e u)) (fun e => ‖J e u‖^2)
      (fun _ => sq_nonneg _) (fun e he => (jet e he).2.1 _)
  have each (e) (he : e ∈ S.pairs) :
      Mod.Line (fun t : ℝ => pair a (Z e) (J e (u+t • v)))
        (fderiv ℝ (pair a (Z e)) (J e u) (J e v))
        (Mod.D₂ (pair a (Z e)) (J e u) (J e v) (J e v)) := by
    simp only [J, jump_linear]
    exact Mod.Line.along (jet e he).1.contDiffAt _
  have first : fderiv ℝ (S.energy a p y) u v =
      (∑ e ∈ S.pairs, S.weight e.1 e.2 * fderiv ℝ (pair a (Z e)) (J e u) (J e v))/2 := by
    have total := Mod.Line.sum (s := S.pairs) fun e he => (each e he).scale (S.weight e.1 e.2)
    rw [← (Mod.Line.along (sm.contDiffAt (x := u)) v).first.deriv]
    unfold Shell.energy
    simpa only [J, Z, div_eq_inv_mul] using (total.scale (2:ℝ)⁻¹).first.deriv
  have force : |fderiv ℝ (S.energy a p y) u v| ≤
      B/2/T^8 * ∑ e ∈ S.pairs, ‖J e u‖ * ‖J e v‖ := by
    rw [first]
    refine weighted (fun e => fderiv ℝ (pair a (Z e)) (J e u) (J e v))
      (fun e => ‖J e u‖ * ‖J e v‖) (fun _ => by positivity) fun e he => ?_
    rw [← mul_assoc]
    exact (jet e he).2.2.1 _ _
  have cs : (∑ e ∈ S.pairs, ‖J e u‖ * ‖J e v‖)^2 ≤ jumpSize S u * jumpSize S v :=
    sum_mul_sq_le_sq_mul_sq S.pairs (fun e => ‖J e u‖) (fun e => ‖J e v‖)
  rw [← sq_abs]
  refine (pow_le_pow_left₀ (abs_nonneg _) force 2).trans ?_
  rw [mul_pow]
  exact (mul_le_mul_of_nonneg_left cs (sq_nonneg _)).trans_eq (by ring)

end Orient.Vib.Pinned
