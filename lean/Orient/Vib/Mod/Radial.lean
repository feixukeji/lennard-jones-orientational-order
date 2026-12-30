import Orient.Vib.Mod.Line
import Orient.Vib.Fin.Growth

/-! Hessian bounds for the quadratic continuation of a Euclidean wall.
Use both a deterministic bound at fixed join and the random majorant
`strength` whose moments are uniform in the join. -/
noncomputable section
open Filter Set Topology Orient.Vib.FinVol
open scoped RealInnerProductSpace
namespace Orient.Vib.Mod

lemma Line.comp {f : ℝ → ℝ} {d h : ℝ} (p : Line f d h) {g : ℝ → ℝ}
    (q : ContDiff ℝ 2 g) :
    Line (fun t => g (f t)) (deriv g (f 0)*d)
      (deriv (deriv g) (f 0)*d^2 + deriv g (f 0)*h) := by
  have u := q.differentiable (by norm_num)
  have v := ((contDiff_succ_iff_deriv (n := 1)).mp q).2.2.differentiable_one
  refine ⟨p.near.mono fun t ht => (u _).comp t ht,
    (u _).hasDerivAt.comp 0 p.first,?_⟩
  have b := ((v _).hasDerivAt.comp 0 p.first).mul p.second
  rw [p.first.deriv,mul_assoc _ d d,← sq] at b
  exact b.congr_of_eventuallyEq
    (p.near.mono fun t ht => ((u _).hasDerivAt.comp t ht.hasDerivAt).deriv)

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

lemma square_line (x v : E) : Line (fun t : ℝ => ‖x+t • v‖^2) (2*⟪x,v⟫) (2*‖v‖^2) := by
  have a (t : ℝ) := (Line.affine x v t).norm_sq
  refine ⟨.of_forall fun _ => (a _).differentiableAt,by simpa using a 0,?_⟩
  have b := ((Line.affine x v 0).inner ℝ (hasDerivAt_const (0:ℝ) v)).const_mul 2
  simp only [inner_zero_right,zero_add,real_inner_self_eq_norm_sq] at b
  exact b.congr_of_eventuallyEq (.of_forall fun t => (a t).deriv)

lemma radius_line {x : E} (hx : x ≠ 0) (v : E) :
    ∃ d h, Line (fun t : ℝ => ‖x+t • v‖) d h ∧ 0 ≤ h ∧ d^2 + ‖x‖*h = ‖v‖^2 := by
  have a : ContDiffAt ℝ 2 (fun u : E => ‖u‖) x := contDiffAt_id.norm ℝ hx
  let d := fderiv ℝ (fun u : E => ‖u‖) x v
  let h := D₂ (fun u : E => ‖u‖) x v v
  have p : Line (fun t : ℝ => ‖x+t • v‖) d h := Line.along a v
  have q := p.mul p
  simp only [← sq,zero_smul,add_zero] at q
  have f := q.first.unique (square_line x v).first
  have g := q.second.unique (square_line x v).second
  have e : d^2 + ‖x‖*h = ‖v‖^2 := by linarith
  refine ⟨d,h,p,?_,e⟩
  have i : d*‖x‖ = ⟪x,v⟫ := by linarith
  have j := abs_real_inner_le_norm x v
  rw [← i,abs_mul,abs_of_nonneg (norm_nonneg _),mul_comm |d|] at j
  have w := norm_pos_iff.mpr hx
  have u := pow_le_pow_left₀ (abs_nonneg d) (le_of_mul_le_mul_left j w) 2
  rw [sq_abs] at u
  exact nonneg_of_mul_nonneg_right (by linarith : 0 ≤ ‖x‖*h) w

variable {c B : ℝ}

lemma radial_upper (hc : c ∈ Ioo (3/4:ℝ) 1)
    (h : ∀ r, deriv (deriv (Radial.cut c)) r ∈ Icc 0 B) {r : ℝ} (hr : 0 < r) :
    0 ≤ deriv (Radial.cut c) r ∧ deriv (Radial.cut c) r ≤ B*r ∧
      deriv (Radial.cut c) r ≤ 2*Radial.strength c r*r := by
  have a := Radial.monotone hc.2 |>.deriv_nonneg (x := r)
  have b (s : ℝ) (hs : s ≤ 1/2) : deriv (Radial.cut c) s = 0 := by
    rw [(Radial.cut_deriv hc.2 _).deriv,Radial.force,ite_eq_left (by linarith [hc.1]),
      Radial.flat_first hs]
  refine ⟨a,?_,?_⟩
  · have d := ((contDiff_succ_iff_deriv (n := 1)).mp (Radial.smooth hc.2)).2.2
    obtain ⟨u,_,he⟩ := exists_deriv_eq_slope (deriv (Radial.cut c)) hr
      d.continuous.continuousOn d.differentiable_one.differentiableOn
    have e := (h u).2
    rw [he,b 0 (by norm_num),sub_zero,sub_zero] at e
    exact (div_le_iff₀ hr).mp e
  rcases le_or_gt r (1/2) with t|t
  · rw [b _ t]; exact mul_nonneg (mul_nonneg (by norm_num) (Radial.positive hc.2 _)) hr.le
  unfold Radial.strength
  nlinarith [(h r).1]

def penalty (c : ℝ) (x : E) := Radial.cut c ‖x‖

lemma penalty_smooth (hc : c ∈ Ioo (3/4:ℝ) 1) : ContDiff ℝ 2 (penalty c (E := E)) := by
  rw [contDiff_iff_contDiffAt]
  intro x
  by_cases hx : x = 0
  · subst x
    apply (contDiffAt_const (c := (0:ℝ))).congr_of_eventuallyEq
    filter_upwards [continuous_norm.continuousAt.eventually (gt_mem_nhds
      (show ‖(0:E)‖ < 1/2 by simp))] with y hy
    rw [penalty,Radial.cut,ite_eq_left (by linarith [hc.1]),Radial.flat hy.le]
  exact (Radial.smooth hc.2).contDiffAt.comp x (contDiffAt_id.norm ℝ hx)

lemma penalty_hessian (hc : c ∈ Ioo (3/4:ℝ) 1)
    (h : ∀ r, deriv (deriv (Radial.cut c)) r ∈ Icc 0 B) (x v : E) :
    D₂ (penalty c) x v v ∈ Icc 0 (B*‖v‖^2) ∧
    D₂ (penalty c) x v v ≤ 2*Radial.strength c ‖x‖*‖v‖^2 := by
  have a := Line.along ((penalty_smooth hc).contDiffAt (x := x)) v
  have hb := (h 0).1.trans (h 0).2
  have hs := Radial.positive hc.2 ‖x‖
  by_cases hx : x = 0
  · have w : (fun t : ℝ => penalty c (x+t • v)) =ᶠ[𝓝 0] fun _ => 0 := by
      filter_upwards [(Line.affine x v 0).continuousAt.norm.eventually
        (gt_mem_nhds (show ‖x+(0:ℝ) • v‖ < 1/2 by simp [hx]))] with t ht
      rw [penalty,Radial.cut,ite_eq_left (by linarith [hc.1]),Radial.flat ht.le]
    rw [a.second.unique ((Line.const 0).congr w).second]
    exact ⟨⟨le_rfl,by positivity⟩,by positivity⟩
  obtain ⟨d,k,p,hk,e⟩ := radius_line hx v
  obtain ⟨y,b,u⟩ := radial_upper hc h (norm_pos_iff.mpr hx)
  have f := p.comp (Radial.smooth hc.2)
  simp only [zero_smul,add_zero] at f
  rw [a.second.unique f.second,← e]
  have r := h ‖x‖
  refine ⟨⟨add_nonneg (mul_nonneg r.1 (sq_nonneg _)) (mul_nonneg y hk),?_⟩,?_⟩
  · rw [mul_add,← mul_assoc B]
    exact add_le_add (mul_le_mul_of_nonneg_right r.2 (sq_nonneg _)) (mul_le_mul_of_nonneg_right b hk)
  rw [mul_add,← mul_assoc _ ‖x‖]
  exact add_le_add (mul_le_mul_of_nonneg_right (by unfold Radial.strength; linarith [r.1])
    (sq_nonneg _)) (mul_le_mul_of_nonneg_right u hk)

end Orient.Vib.Mod
