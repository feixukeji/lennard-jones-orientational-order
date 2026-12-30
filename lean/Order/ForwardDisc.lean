import Order.Winding

/-! The part of a forward chart that is needed to compare the two
averages at either end of a tree edge. -/
noncomputable section
open LJ LJ.Local Set
open scoped Classical
namespace Orient.Rec.Fibre
open Concrete Code

variable {r : Run} {j : ℕ} {p : Period} {X : Cloud} {Q : Cell}
  {v : Lattice} {x : Plane}

def drawn (r : Run) (j : ℕ) (p : Period) (X : Cloud) (Q : Cell) :=
  predict r.a (side (r.a.M j) Q) (prediction r j p Q X) 0
def origin (r : Run) (j : ℕ) (p : Period) (X : Cloud) (Q : Cell) :=
  centreIndex (drawn r j p X Q)

lemma origin_dist (r : Run) (j : ℕ) (p : Period) (X : Cloud) (Q : Cell) :
    ‖triPoint 1 (origin r j p X Q)-drawn r j p X Q‖ ≤ 2 := by
  let z := drawn r j p X Q
  let u := z 0 - z 1 / Real.sqrt 3
  let w := 2*z 1/Real.sqrt 3
  have e : z 0 = u+w/2 := by unfold u w; ring
  have f : z 1 = Real.sqrt 3/2*w := by unfold w; field_simp
  have a : |⌊u⌋+(⌊w⌋:ℝ)/2-z 0| ≤ 3/2 := by
    rw [abs_le]; constructor <;> linarith [Int.floor_le u,Int.floor_le w,
      Int.lt_floor_add_one u,Int.lt_floor_add_one w]
  have b : |Real.sqrt 3/2*⌊w⌋-z 1| ≤ 1 := by
    have h : Real.sqrt 3 ≤ 2 := Real.sqrt_le_iff.mpr (by norm_num)
    rw [abs_le]; constructor <;> nlinarith [Int.floor_le w,Int.lt_floor_add_one w,Real.sqrt_nonneg 3]
  have i := pow_le_pow_left₀ (abs_nonneg _) a 2
  have k := pow_le_pow_left₀ (abs_nonneg _) b 2
  rw [sq_abs] at i k
  change ‖triPoint 1 (⌊u⌋,⌊w⌋)-z‖ ≤ 2
  apply le_of_sq_le_sq _ (by norm_num)
  simp [norm_sq_coord,triPoint]
  linarith

lemma forward_value (pr : Predictions r j p X) (q : Q ∈ vertices r j p X)
    (m : x ∈ localSet p Q (support p X)) (e : Code.atlas r j p Q X x = v) :
    forward r j p Q X v = x := by
  have a : ∃ t ∈ localSet p Q (support p X), Code.atlas r j p Q X t = v := ⟨_,m,e⟩
  dsimp only [forward]
  rw [dite_eq_left a]
  exact (prediction_ok pr (vertex_reg q) ⟨_,m⟩).1 a.choose_spec.1 m (a.choose_spec.2.trans e.symm)

lemma forward_mem (R : Ready r j) (hx : r.admissible j p X) (pr : Predictions r j p X)
    (hs : prec r.a ≤ 1/1000) (q : Q ∈ vertices r j p X)
    (near : ‖triPoint 1 v-drawn r j p X Q‖ ≤ 1.5*side (r.a.M j) Q) :
    let x := forward r j p Q X v
    x ∈ localSet p Q (support p X) ∧ Code.atlas r j p Q X x = v ∧
      ‖x-ctr p Q‖ ≤ 1.52*width p Q := by
  have d : ‖predictedOffset r.a (side (r.a.M j) Q) (prediction r j p Q X) v‖ ≤
      1.5*side (r.a.M j) Q := by
    rw [predictedOffset,LinearIsometryEquiv.norm_map]; exact near
  obtain ⟨x,m,e⟩ := image_disc R hx pr hs q d
  dsimp only
  rw [forward_value pr q m e]
  refine ⟨m,e,?_⟩
  have u := image_close pr q m
  rw [e,norm_sub_rev] at u
  have h := (norm_le_norm_sub_add _ _).trans (add_le_add u d)
  rw [norm_smul,Real.norm_of_nonneg (inv_pos.mpr (spacing_pos hx)).le,
    inv_mul_le_iff₀ (spacing_pos hx)] at h
  have t := width_pos p Q
  unfold width at t ⊢
  linarith only [h,mul_le_mul_of_nonneg_right hs t.le,t,
    side_eq hx.1 Q,congrArg (fun x => prec r.a*x) (side_eq hx.1 Q)]

lemma forward_star (R : Ready r j) (hx : r.admissible j p X) (pr : Predictions r j p X)
    (hs : prec r.a ≤ 1/1000) (q : Q ∈ vertices r j p X)
    (bound : ‖triPoint 1 v-drawn r j p X Q‖ ≤ 1.4*side (r.a.M j) Q) :
    let P := forward r j p Q X
    P v ∈ localSet p Q (support p X) ∧ Code.atlas r j p Q X (P v) = v ∧
      ‖P v-ctr p Q‖ ≤ 1.52*width p Q ∧
      (∀ i, fan P v i ∈ support p X) ∧
      Spokes (r.spacing j) (P v) (fan P v) 0.003 := by
  intro P
  have hu := R.threshold.trans (vertex_reg q).2
  have a := forward_mem R hx pr hs q (v := v) (by linarith)
  have b (i : Fin 6) := forward_mem R hx pr hs q (v := v+eu i) (by
    refine (norm_sub_le_norm_sub_add_norm_sub _ (triPoint 1 v) _).trans ?_
    rw [triPoint_sub,add_sub_cancel_left]
    change ‖Rigid.T (eu i)‖ + _ ≤ _
    rw [Rigid.unit_norm]; linarith)
  have sl := leaf_slice R hx pr (vertex_reg q) a.1
  have full (y) (m : y ∈ support p X) (d : near (r.spacing j) (P v) y) :
      y ∈ localSet p Q (support p X) := by
    have f : ‖P v-ctr p Q‖ ≤ 1.52*width p Q := a.2.2
    apply local_mem hx m
    exact (norm_sub_le_norm_sub_add_norm_sub _ (P v) _).trans
      (by linarith [vertex_width R hx q,d.2,spacing_pos hx])
  have c := sl.cyclic a.1 full (f := fan P v) (fun i => (b i).1)
    (fun i => (b i).2.1.trans (by rw [a.2.1]))
  have d := R.frozen hx 0
  exact ⟨a.1,a.2.1,a.2.2,fun i => (b i).1.1,
    spokes_of_err sl.pos d.lo.le (by linarith [sl.small]) c.2⟩

end Orient.Rec.Fibre
