import Orient.Swap.Loc.Range

/-! Area of the part of a periodic disc in the fundamental domain. -/
noncomputable section
open LJ LJ.Local Set MeasureTheory
open scoped Classical ENNReal
namespace Orient.Swap

variable {p : Period} {d : ℝ} {x z : Plane}

lemma close_symm (h : Close p z d x) : Close p x d z := by
  obtain ⟨v,hv⟩ := h
  refine ⟨-v,?_⟩
  rw [shift_neg,← sub_eq_add_neg,sub_right_comm,← sub_add_eq_sub_sub,norm_sub_rev]
  exact hv

lemma close_triangle {w : Plane} {b : ℝ} (h : Close p z d x) (k : Close p x b w) :
    Close p z (b+d) w := by
  obtain ⟨v,hv⟩ := h
  obtain ⟨u,hu⟩ := k
  refine ⟨u+v,?_⟩
  rw [shift_add,← add_assoc]
  refine (norm_sub_le_norm_sub_add_norm_sub _ (x+p.shift v) _).trans (add_le_add ?_ hv)
  rwa [add_sub_add_right_eq_sub]

lemma close_meas (p : Period) (z : Plane) (d : ℝ) : MeasurableSet {x | Close p z d x} := by
  rw [show {x | Close p z d x} = ⋃ v, {x | ‖x+p.shift v-z‖ ≤ d} by
    ext; simp [Close]]
  exact MeasurableSet.iUnion fun v => (isClosed_le (by fun_prop) continuous_const).measurableSet

lemma domain_finite (p : Period) : volume p.domain < ⊤ :=
  (measure_mono (domain_ball p)).trans_lt measure_closedBall_lt_top

lemma domain_size (h : x ∈ p.domain) : ‖x‖ ≤ 2*p.L := by
  have a := p.pos
  have b (v : Lattice) (e : (v.1:ℝ)^2+v.1*(v.2:ℝ)+(v.2:ℝ)^2 = 1) :
      ‖p.shift v‖ ≤ p.L := by
    apply le_of_sq_le_sq _ a.le
    rw [Period.shift,LinearIsometryEquiv.norm_map,norm_triPoint_sq,hexNat_cast,e,mul_one]
  exact (mem_closedBall_zero_iff.mp (domain_ball p h)).trans
    (by linarith [b (1,0) (by norm_num),b (0,1) (by norm_num)])

def copies (p : Period) := {v : Lattice // ‖p.shift v‖ ≤ 5*p.L}

lemma copies_card (p : Period) (s : Finset (copies p)) : s.card ≤ 121 := by
  have lp := p.pos
  have sep : Sep p.L (fun u : copies p => p.shift u.val) s := by
    intro u _ v _ h
    rw [← shift_sub]
    exact shift_large p (sub_ne_zero.mpr (fun e => h (Subtype.ext e)))
  have t := card_le_disc lp (by positivity : 0 ≤ 5*p.L) s _ sep 0
    (fun u _ => by rw [sub_zero]; exact u.property)
  have e : (1+2*(5*p.L)/p.L)^2 = 121 := by field_simp; norm_num
  exact_mod_cast t.trans_eq e

theorem close_area (hz : z ∈ p.domain) (hd : 0 ≤ d) (hd' : d ≤ p.L) :
    volume.real (p.domain ∩ {x | Close p z d x}) ≤ 121*(d^2*Real.pi) := by
  let _ := fintypeOfFinsetCardLe 121 (copies_card p)
  let B := fun v : copies p => Metric.closedBall (z-p.shift v.val) d
  have b : volume (⋃ v, B v) ≠ ⊤ := by
    simpa using (measure_biUnion_lt_top (μ := volume) (f := B) (finite_univ)
      (fun _ _ => measure_closedBall_lt_top)).ne
  have sub : p.domain ∩ {x | Close p z d x} ⊆ ⋃ v, B v := by
    rintro x ⟨hx,v,hv⟩
    have large : ‖p.shift v‖ ≤ 5*p.L := by
      have u := norm_sub_le (x+p.shift v-z) (x-z)
      rw [sub_sub_sub_cancel_right,add_sub_cancel_left] at u
      linarith [domain_size hx,domain_size hz,norm_sub_le x z]
    refine mem_iUnion.mpr ⟨⟨v,large⟩,Metric.mem_closedBall.mpr ?_⟩
    rw [dist_eq_norm,sub_sub_eq_add_sub]
    exact hv
  refine (measureReal_mono sub b).trans ((measureReal_iUnion_fintype_le B).trans ?_)
  have c : ((Finset.univ : Finset (copies p)).card:ℝ) ≤ 121 := by
    exact_mod_cast copies_card p Finset.univ
  simp only [B,measureReal_def,EuclideanSpace.volume_closedBall_fin_two,ENNReal.toReal_mul,
    ENNReal.toReal_pow,ENNReal.toReal_ofReal hd,ENNReal.toReal_ofReal Real.pi_pos.le,
    Finset.sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right c (by positivity)

end Orient.Swap
