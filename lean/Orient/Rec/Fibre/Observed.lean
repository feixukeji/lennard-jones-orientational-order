import Orient.Rec.Fibre.MeanPatch

noncomputable section
open LJ LJ.Local Set Filter MeasureTheory
open scoped Classical
namespace Orient.Rec.Fibre
open Concrete Code

variable {r : Run} {j k : ℕ} {p : Period} {X : Cloud} {x : Plane} {b : Record}
  {γ : ℝ} {B : Book} {y : b.Space}

theorem measured_signal (R : Ready r j) (hx : r.admissible j p X) (m : (x,k) ∈ selections r j p X)
    (ha : r.a.analytic ≤ 1/1000) (d : Discrete r j B γ p X b)
    (sel : b.selected = selections r j p X) (rel : b.rel p r.a.ε b.lift y) :
    Measured (r.spacing j) (2^k) (moved p b y ∘ observed r j p X x k)
      (patchError r j p (b.placed p y) x k) := by
  let P := observed r j p X x k
  let T := moved p b y
  let s : ℕ := 2^k
  let L := r.spacing j
  have hl : 0 < L := spacing_pos hx
  have ep := R.int.2.1
  have fr := R.frozen hx k
  have g := observed_frame R hx m
  obtain ⟨pl,_,_,sz⟩ := selected_data R hx m
  have pin : x ∈ b.K := (d.sel.2.1 _ (sel.symm ▸ m)).1
  have a : P 0 = x := pl.1
  have fixed : T (P 0) = x := by rw [a]; exact moved_fixed d R.valid hx pin y
  obtain ⟨mT,eT⟩ := moves d R.valid hx rel
  have mem (i) (hi : i ∈ ball (4*s)) := g.mem _ (in_ball.mpr (Nat.le_succ_of_le (in_ball.mp hi)))
  have e (i) (hi : i ∈ ball (4*s)) : ‖T (P i)-x‖ ≤ 9*((s:ℝ)*L) := by
    have t : (hex i:ℝ) ≤ 4*s := by exact_mod_cast in_ball.mp hi
    have v := g.distance fr.positive _ (in_ball.mpr (Nat.le_succ_of_le (in_ball.mp hi)))
    have u : ‖P i-P 0‖ ≤ 8.1*((s:ℝ)*L) := by
      change ‖P i-P 0‖ ≤ _ at v
      have h : spacingAt r j k ≤ 1.001*L := fr.bounds.2
      exact v.trans (by linarith [mul_le_mul h t (Nat.cast_nonneg _) (by positivity),
        show 0 ≤ (s:ℝ)*L by positivity])
    have z := eT _ (mem i hi) _ (mem 0 (zero_mem _))
    change ‖(T (P i)-T (P 0))-(P i-P 0)‖ ≤ r.a.ε*‖P i-P 0‖ at z
    rw [fixed] at z
    linarith [(abs_le.mp (abs_norm_sub_norm_le _ _ |>.trans z)).2,
      mul_le_mul_of_nonneg_right ep (norm_nonneg (P i-P 0)),show 0 ≤ (s:ℝ)*L by positivity]
  have sp : 0 < (s:ℝ)*L := by unfold s; positivity
  apply measured hl ha (fun i hi => mT (g.mem _ hi)) _ _ (fixed_domain hx (selected_fixed m)) rfl
  · intro i hi
    have t := e i hi
    unfold s L at t sp
    push_cast at t sp
    dsimp only [Function.comp_apply]
    change ‖T (P i)-x‖ < _
    linarith
  · intro i hi
    exact drift_spokes (T := T) fr ep (g.spokes _ hi) fun l =>
      eT _ (g.mem _ (step_mem hi l)) _ (mem i hi)
  intro i hi j hj eq
  have bound : 100*((s:ℝ)*L) ≤ p.L := by
    rw [hx.1,← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by unfold s; exact_mod_cast sz) hl.le
  have close : ‖T (P i)-T (P j)‖ ≤ p.L/4 :=
    (norm_sub_le_norm_sub_add_norm_sub _ x _).trans
      (by rw [norm_sub_rev x]; linarith [e i hi,e j hj])
  have w : T (P i) = T (P j) := close_lifts eq close
  have z := eT _ (mem _ hi) _ (mem _ hj)
  change ‖(T (P i)-T (P j))-(P i-P j)‖ ≤ r.a.ε*‖P i-P j‖ at z
  rw [w,sub_self,zero_sub,norm_neg] at z
  have t : P i = P j := by
    by_contra ne
    exact z.not_gt (mul_lt_of_lt_one_left (norm_sub_pos_iff.mpr ne) (by linarith))
  exact pl.2.1 (in_ball.mpr (Nat.le_succ_of_le (in_ball.mp hi)))
    (in_ball.mpr (Nat.le_succ_of_le (in_ball.mp hj))) t

def ChargedTest (r : Run) (j : ℕ) (p : Period) (Y : Cloud) (a : Plane × ℕ) :=
  ∃ P, Measured (r.spacing j) (2^a.2) P (patchError r j p Y a.1 a.2) ∧
    ∃ f ∈ tests (2^a.2), r.a.b/4 ≤ Real.sqrt (2^a.2)*frob (f P)

lemma Context.charge (c : Context r j B) (ha : r.a.analytic ≤ 1/1000) (hx : r.admissible j p X)
    (src : B.encode γ j p X = b) (Q : Measure b.Space) (hQ : OnPiece B r γ j p b Q)
    (a) (m : a ∈ b.selected) :
    ChargedTest r j p (b.placed p (∫ z, z ∂Q)) a := by
  have t := c.relative γ p X hx
  have d := c.disc γ p X hx
  rw [src] at t d
  have e : b.selected = selections r j p X := by rw [← src,c.enc]; rfl
  rw [e] at m
  have := hQ.1
  exact ⟨_,measured_signal c.ready hx (x := a.1) (k := a.2) m ha d e
    (Record.rel_mean hQ.2.1 (hQ.2.2.mono t)),c.signals hx src Q hQ m⟩

end Orient.Rec.Fibre
