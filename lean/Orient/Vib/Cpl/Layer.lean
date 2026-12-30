import Orient.Vib.Cpl.Box
import Orient.Vib.Cpl.Cutoff

/-! Assumptions on one annulus. No datum in `Layer` depends on a coupling.
The depth j corresponds to a gap comparable to r / 2^j. Long interactions
on the two sides need not coincide. -/
noncomputable section
open MeasureTheory Finset
namespace Orient.Vib.Cpl

variable {d e k : ℕ} (U : Law d k) (V : Law e k)

structure Majorants (B : ℝ) where
  left : Vec d → ℝ
  right : Vec e → ℝ
  fst : Budget U.P left B
  snd : Budget V.P right B

variable {U V}

def Majorants.val {B : ℝ} (q : Majorants U V B) (z : Sample d e) :=
  q.left z.1 + q.right z.2

lemma Majorants.bound {B : ℝ} (q : Majorants U V B) {J : Plan d e}
    (hj : Coupled U.P V.P J) : Budget J q.val (2*B) :=
  (Budget.marginals hj q.fst q.snd).mono (by linarith)

variable (U V)

/-- The directions `u` are the coordinates with the cutoff-weighted
mean removed at small mass, and the coordinates themselves at large mass.
`part` resolves these directions into differences of averages, starting
with the average term. The only geometric estimates on the resolution are
the two square bounds `fine`, `coarse` and the single-direction dual bound. -/
structure Layer (C r m : ℝ) (j : ℕ) (S T : Box k) where
  n : ℕ
  count : n ≤ C*r^2
  u : Fin n → Vec k
  tilt : Fin n → ℝ
  ζ : Fin n → ℝ
  unit : ∀ i, ζ i ^ 2 ≤ 1
  levels : ℕ
  part : ℕ → Fin n → Vec k
  expand : ∀ i, u i = ∑ l ∈ range levels, part l i
  dual : ∀ l ∈ range levels, ∀ i, U.dual C (part l i) ∧ V.dual C (part l i)
  fine : ∀ z, ∀ l ∈ range levels, energy U V (part l) z ≤
    (1/4:ℝ)^l * (C*r^2*T.total U V r m z)
  coarse : ∀ z, ∀ l ∈ range levels, energy U V (part l) z ≤
    (C*r^2*T.total U V r m z) / factor r m ^ 4
  walls : Majorants U V (C*r^2)
  long : Majorants U V (C*64^j*decay r (factor r m))
  scale : ℝ
  scale_pos : 0 < scale
  agree : ∀ z, Nonempty (Match scale m (weight r m) (4^j/r^2)
    (S.total U V r m z) (walls.val z) (long.val z) ζ
    (fun i => W U V (u i) z) (fun i => drive U V (u i) (tilt i) z))

variable {U V} {C r m : ℝ} {j : ℕ} {S T : Box k} {J : Plan d e}

def losses (C : ℝ) := 16*C^2 + 25*C + 5*(10*C + 80*C*quartic C) + 2*C

lemma losses_pos (hc : 0 < C) : 0 < losses C := by
  unfold losses quartic; positivity

private lemma mixed {w a y : ℝ} (hw : 0 ≤ w) (ha : 0 ≤ a) (hy : 0 < y) (l : ℕ)
    (fine : w ≤ (1/4:ℝ)^l*a) (coarse : w ≤ a/y^4) :
    w ≤ (1/2:ℝ)^l * (a/y^2) := by
  apply le_of_sq_le_sq _ (by positivity)
  refine (sq w).le.trans ((mul_le_mul fine coarse hw (by positivity)).trans_eq ?_)
  rw [mul_pow, pow_right_comm (1/2:ℝ),show (1/2:ℝ)^2 = 1/4 by norm_num]
  ring

namespace Layer
variable (L : Layer U V C r m j S T)

def details (z : Sample d e) :=
  fourths L.levels (fun l i => W U V (L.part l i) z)

lemma details_bound (bl : BrascampLieb) (hj : Coupled U.P V.P J) (hc : 0 < C) :
    Budget J L.details (80*(C*r^2)*quartic C) := by
  have p : 0 ≤ quartic C := by unfold quartic; positivity
  exact (fourths_budget bl hj hc.le L.part L.dual).mono (by gcongr; exact L.count)

lemma pointwise (hc : 0 < C) (hr : 0 < r) {a : ℝ} (ha : 0 < a) (z : Sample d e) :
    S.total U V r m z ≤ L.scale*test U V L.u L.tilt L.ζ z +
    (4^j/r^2) * (25*a*(C*r^2*T.total U V r m z / factor r m ^ 2) +
      5*(1/a)^12*(5*L.walls.val z + L.details z)) + L.long.val z := by
  obtain ⟨w⟩ := L.agree z
  have p := factor_ge r m
  have q : 0 < factor r m := by linarith
  have e := Box.total_nn (U := U) (V := V) (S := T) (m := m) hr z
  have b := multiplier ha (by positivity : 0 ≤ C*r^2*T.total U V r m z / factor r m ^ 2)
    L.levels w.H (fun i => W U V (L.u i) z) (fun l i => W U V (L.part l i) z) w.nonneg
    (fun i => by simp only [L.expand i,W,Couple.delta,map_sum,sum_inner,sum_sub_distrib])
    (fun l hl => mixed (by positivity) (by positivity) q l (L.fine z l hl) (L.coarse z l hl))
  refine (w.bound (weight_pos hr m) L.unit).trans ?_
  unfold test details
  apply add_le_add _ le_rfl
  apply add_le_add le_rfl
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact b.trans (by gcongr; exact w.moment)

include L

lemma expected (bl : BrascampLieb) (hj : Sync U V J) (hc : 0 < C) (hr : 0 < r)
    {a : ℝ} (ha : 0 < a) :
    (∫ z, S.total U V r m z ∂J) ≤
      (4^j/r^2) * (25*a*(C*r^2*(∫ z, T.total U V r m z ∂J) / factor r m ^ 2) +
        5*(1/a)^12*(5*(2*(C*r^2)) + 80*(C*r^2)*quartic C)) +
      2*(C*64^j*decay r (factor r m)) := by
  have s := stationary_test hj L.u L.tilt L.ζ
  have h : Budget J (test U V L.u L.tilt L.ζ) 0 := ⟨s.1,s.2.le⟩
  have f : Budget J (T.total U V r m) (∫ z, T.total U V r m z ∂J) :=
    ⟨Box.total_int hj.1 _ _ _,le_rfl⟩
  have g := (((L.walls.bound hj.1).mul (by norm_num : (0:ℝ) ≤ 5)).add
    (L.details_bound bl hj.1 hc)).mul (by positivity : 0 ≤ 5*(1/a)^12)
  have D := ((f.mul (by positivity : 0 ≤ C*r^2)).mul
    (by positivity : 0 ≤ (factor r m ^ 2)⁻¹)).mul (by positivity : 0 ≤ 25*a)
  have E := ((h.mul L.scale_pos.le).add ((D.add g).mul (by positivity : 0 ≤ (4:ℝ)^j/r^2))).add
    (L.long.bound hj.1)
  simp only [mul_zero,zero_add,← div_eq_inv_mul] at E
  exact (E.major (Box.total_int hj.1 _ _ _) (L.pointwise hc hr ha)).2

lemma step (bl : BrascampLieb) (hj : Sync U V J) (hc : 0 < C) (hr : 0 < r) :
    Step (losses C) r (factor r m) j (∫ z, S.total U V r m z ∂J)
      (∫ z, T.total U V r m z ∂J) := by
  intro t ht
  have hy : 0 < factor r m := lt_of_lt_of_le zero_lt_one (factor_ge _ _)
  have z := decay_pos hr hy
  have p : 0 ≤ quartic C := by unfold quartic; positivity
  let b := ∫ z, T.total U V r m z ∂J
  have bn : 0 ≤ b := integral_nonneg (Box.total_nn hr)
  refine (L.expected bl hj hc hr (div_pos hy ht)).trans ?_
  calc
    _ = 25*C*4^j/(t*factor r m)*b +
        (5*(10*C + 80*C*quartic C)*(4^j*t^12/factor r m^12) +
          2*C*(64^j*decay r (factor r m))) := by
      unfold b
      field_simp
      ring
    _ ≤ _ := by
      rw [mul_add (losses C)]
      have l₁ : 25*C ≤ losses C := by unfold losses; nlinarith
      have l₂ : 5*(10*C + 80*C*quartic C) ≤ losses C := by unfold losses; nlinarith
      have l₃ : 2*C ≤ losses C := by unfold losses; nlinarith
      gcongr

end Layer
end Orient.Vib.Cpl
