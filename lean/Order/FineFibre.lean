import Order.ForwardMean

noncomputable section
open LJ LJ.Local Set MeasureTheory
open scoped Classical
namespace Orient.Rec.Fibre
open Concrete Code

variable {r : Run} {j : ℕ} {p : Period} {X : Cloud} {Q : Cell}
  {γ : ℝ} {B : Book} {b : Record}

private lemma fine_window (c : Context r j B) (hx : r.admissible j p X)
    (q : Q ∈ vertices r j p X) {v : Lattice}
    (hv : v ∈ ball (4*fineSide (side (r.a.M j) Q))) :
    origin r j p X Q + v ∈ (candidates r j p X Q).image Prod.fst := by
  let u := side (r.a.M j) Q
  have hu : 10000 ≤ u := c.ready.threshold.trans (vertex_reg q).2
  have hs : (fineSide u : ℝ) ≤ u/100 := Nat.floor_le (by linarith)
  have radius : hd v ≤ 4*fineSide u := by
    rw [← show hex v = hd v by unfold hex rad hd; rw [max_assoc]]
    exact in_ball.mp hv
  have upper := norm_ev_le_hd v
  unfold ev at upper
  rw [triPoint_smul,norm_smul,Real.norm_of_nonneg aLJ_pos.le] at upper
  have step := (le_of_mul_le_mul_left upper aLJ_pos).trans (Nat.cast_le.mpr radius)
  push_cast at step
  have dist : ‖triPoint 1 (origin r j p X Q + v) - drawn r j p X Q‖ ≤
      2 + 4*(fineSide u : ℝ) := by
    refine (norm_sub_le_norm_sub_add_norm_sub _ (triPoint 1 (origin r j p X Q)) _).trans ?_
    rw [triPoint_sub,add_sub_cancel_left,add_comm]
    exact add_le_add (origin_dist _ _ _ _ _) step
  apply (predicted_iff c.ready hx (c.pred _ _ hx) (c.prec _ _ hx).small q).mpr
  refine (gauge_bound _ _).trans ?_
  rw [predictedOffset,LinearIsometryEquiv.norm_map]
  change (4/3)*‖triPoint 1 (origin r j p X Q + v) - drawn r j p X Q‖ ≤ 0.5625*u
  linarith only [dist,hs,hu]

private lemma grad_on_window {P T : Patch} {o : Lattice} {s : ℕ}
    (same : ∀ v ∈ ball (4*s), P (o+v) = T (o+v)) : grad P s o = grad T s o := by
  have e := grad_shift (s := s) (X := fun v => P (o+v)) (Y := fun v => T (o+v))
    (z := 0) (fun v hv => by rw [add_zero]; exact same v hv)
    (v := 0) (by simp) le_rfl (by simp) le_rfl (by omega : s ≤ 2*s)
  simpa only [grad,Concrete.cell,zero_add,add_assoc] using e

-- Both the origin and the gradient bin are part of the common leaf data.
private lemma fine_bin (c : Context r j B) (q : Q ∈ vertices r j p X)
    {Y : Cloud} {z : b.Space} (L : Linked r γ j p X Y b z) :
    let u := side (r.a.M j) Q
    bin (γ/u) (fine r j p X Q) =
      bin (γ/u) (grad (current r j p X Q b z) (fineSide u) (origin r j p X Q)) := by
  intro u
  have hs := (c.prec _ _ L.pair.left).small
  have occ : Q ∈ occupied r j p X := by
    rwa [occupied_eq c.ready L.pair.left L.pair.px hs]
  obtain ⟨qy,e⟩ := equal_leafData L.pair.sig occ
  rw [occupied_eq c.ready L.pair.right L.pair.py hs] at qy
  unfold leafData at e
  obtain ⟨pred,bins⟩ := Prod.mk.inj e
  refine bins.trans (congrArg (bin (γ/u)) ?_)
  change grad (forward r j p Q Y) (fineSide u) (origin r j p Y Q) = _
  rw [show origin r j p Y Q = origin r j p X Q by unfold origin drawn; rw [pred]]
  apply grad_on_window
  intro v hv
  obtain ⟨⟨i,x⟩,mx,hi⟩ := Finset.mem_image.mp (fine_window c L.pair.left q hv)
  change i = _ at hi
  subst i
  obtain ⟨a,ea⟩ := candidate_index (vertex_reg q) mx
  obtain ⟨d,ed⟩ := candidate_index (vertex_reg qy) (L.candidate (vertex_reg q).1 mx)
  rw [forward_value L.pair.py qy d ed,current,Function.comp_apply,forward_value L.pair.px q a ea]

private lemma fine_bin_distance {d : ℝ} (hd : 0 < d) {A B : Plane × Plane}
    (e : bin d A = bin d B) : ‖A-B‖ ≤ 2*d := by
  have coord {x y : Plane} (eq : Code.round d x = Code.round d y) : ‖x-y‖ ≤ 2*d := by
    apply le_of_sq_le_sq _ (by positivity)
    linarith only [norm_sq_lt_of_cellIdx_eq hd (u := x) (v := y) eq,sq_nonneg d]
  rw [Prod.norm_def,Prod.fst_sub,Prod.snd_sub]
  exact max_le (coord (Prod.mk.inj e).1) (coord (Prod.mk.inj e).2)

theorem fine_fibre (c : Context r j B) (hx : r.admissible j p X)
    (q : Q ∈ vertices r j p X) (src : B.encode γ j p X = b)
    (g : 0 < γ) (μ : Measure b.Space) (hμ : OnPiece B r γ j p b μ) :
    let u := side (r.a.M j) Q
    let P := current r j p X Q b (∫ x, x ∂μ)
    u * ‖fine r j p X Q - grad P (fineSide u) (origin r j p X Q)‖ ≤ 2*γ := by
  intro u P
  have inst : IsProbabilityMeasure μ := hμ.1
  have hu : 0 < u := (show (0:ℝ) < 10000 by norm_num).trans_le
    (c.ready.threshold.trans (vertex_reg q).2)
  let G := fun z => grad (current r j p X Q b z) (fineSide u) (origin r j p X Q)
  have avg : Avg μ (∫ x, x ∂μ) G := Avg.gradient (P := current r j p X Q b)
    (Avg.placed hμ.2.1 p (forward r j p Q X)) _ _
  have ae : ∀ᵐ z ∂μ, ‖fine r j p X Q - G z‖ ≤ 2*(γ/u) := by
    filter_upwards [hμ.2.2] with z hz
    obtain ⟨Y,hy,dst⟩ := hz
    exact fine_bin_distance (div_pos g hu) (fine_bin c q (c.linked hx src hy dst))
  have bound := norm_integral_le_of_norm_le_const ae
  rw [integral_sub (integrable_const _) avg.1,integral_const,probReal_univ,one_smul,avg.2,
    mul_one] at bound
  refine (mul_le_mul_of_nonneg_left bound hu.le).trans_eq ?_
  field_simp

end Orient.Rec.Fibre
