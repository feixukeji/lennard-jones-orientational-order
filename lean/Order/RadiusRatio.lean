import Order.ShieldLine

noncomputable section
open LJ Real Filter Topology
namespace Orient.Vib.Mod

lemma radius_ratio {x y u v : Plane} {r D : ℝ}
    (hr : 0 < r) (hx : 0 < ‖x‖) (lo : r*‖x‖ ≤ ‖y‖) (hi : ‖y‖ ≤ 2*(r*‖x‖))
    (hd : 0 < D) (hu : ‖u‖ ≤ D*‖x‖) (hv : ‖v‖ ≤ D*(r*‖x‖)) :
    ∃ d e, Line (fun t : ℝ => ‖y+t • v‖/(r*‖x+t • u‖)-1) d e ∧
      |d| ≤ 3*D ∧ |e| ≤ 9*D^2 := by
  have radial (z w : Plane) {s : ℝ} (hs : 0 < s) (le : s ≤ ‖z‖) (speed : ‖w‖ ≤ D*s) :
      ∃ a b, Line (fun t : ℝ => ‖z+t • w‖) a b ∧ |a| ≤ D*s ∧ |b| ≤ D^2*s := by
    obtain ⟨a,b,line,hb,eq⟩ := radius_line (norm_pos_iff.mp (hs.trans_le le)) w
    have sq := pow_le_pow_left₀ (norm_nonneg _) speed 2
    refine ⟨a,b,line,?_,?_⟩
    · apply le_of_sq_le_sq _ (mul_pos hd hs).le
      rw [sq_abs]
      linarith only [eq,sq,mul_nonneg (norm_nonneg z) hb]
    rw [abs_of_nonneg hb]
    apply le_of_mul_le_mul_left _ hs
    linarith only [eq,sq,sq_nonneg a,mul_le_mul_of_nonneg_right le hb]
  have hp := mul_pos hr hx
  obtain ⟨a,b,lx,ha,hb⟩ := radial x u hx le_rfl hu
  obtain ⟨c,k,ly,hc,hk⟩ := radial y v hp lo hv
  have da : |r*a| ≤ D*(r*‖x‖) := by
    rw [abs_mul,abs_of_pos hr,mul_left_comm D]
    exact mul_le_mul_of_nonneg_left ha hr.le
  have db : |r*b| ≤ D^2*(r*‖x‖) := by
    rw [abs_mul,abs_of_pos hr,mul_left_comm (D^2)]
    exact mul_le_mul_of_nonneg_left hb hr.le
  let f (t : ℝ) := ‖y+t • v‖/(r*‖x+t • u‖)
  have smooth (z w : Plane) (hz : 0 < ‖z‖) :
      ContDiffAt ℝ 2 (fun t : ℝ => ‖z+t • w‖) 0 :=
    (contDiffAt_const.add (contDiffAt_id.smul contDiffAt_const)).norm ℝ
      (by simpa using norm_pos_iff.mp hz)
  have den : ContDiffAt ℝ 2 (fun t : ℝ => r*‖x+t • u‖) 0 :=
    contDiffAt_const.mul (smooth x u hx)
  have pos : 0 < r*‖x+(0:ℝ) • u‖ := by simpa only [zero_smul,add_zero] using hp
  have reg : ContDiffAt ℝ 2 f 0 := (smooth y v (hp.trans_le lo)).div den pos.ne'
  obtain ⟨d,e,line⟩ : ∃ d e, Line f d e := by
    have jet := Line.along reg (1:ℝ)
    simp only [smul_eq_mul,mul_one,zero_add] at jet
    exact ⟨_,_,jet⟩
  have same : (fun t : ℝ => f t * (r*‖x+t • u‖)) =ᶠ[𝓝 0] (fun t => ‖y+t • v‖) := by
    filter_upwards [den.continuousAt.eventually (lt_mem_nhds pos)] with t ht
    exact div_mul_cancel₀ _ ht.ne'
  have prod := line.mul (lx.scale r)
  have first := prod.first.unique (ly.congr same).first
  have second := prod.second.unique (ly.congr same).second
  simp only [zero_smul,add_zero] at first second
  have ratio : |f 0| ≤ 2 := by
    simp only [f,zero_smul,add_zero,abs_div,abs_of_nonneg (norm_nonneg _),abs_of_pos hp]
    exact (div_le_iff₀ hp).mpr hi
  have slope : |d| ≤ 3*D := by
    apply le_of_mul_le_mul_right _ hp
    calc
      _ = |c - f 0*(r*a)| := by rw [← eq_sub_of_add_eq first,abs_mul,abs_of_pos hp]
      _ ≤ |c| + |f 0| * |r*a| := by rw [← abs_mul]; exact abs_sub _ _
      _ ≤ D*(r*‖x‖) + 2*(D*(r*‖x‖)) :=
        add_le_add hc (mul_le_mul ratio da (abs_nonneg _) (by norm_num))
      _ = _ := by ring
  refine ⟨d,e,by simpa only [sub_zero] using line.sub (Line.const 1),slope,?_⟩
  apply le_of_mul_le_mul_right _ hp
  have cross : |2*d*(r*a)| ≤ 2*(3*D)*(D*(r*‖x‖)) := by
    rw [abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)]
    exact mul_le_mul (mul_le_mul_of_nonneg_left slope (by norm_num)) da (abs_nonneg _)
      (by positivity)
  have last : |f 0*(r*b)| ≤ 2*(D^2*(r*‖x‖)) := by
    rw [abs_mul]
    exact mul_le_mul ratio db (abs_nonneg _) (by norm_num)
  calc
    _ = |k - f 0*(r*b) - 2*d*(r*a)| := by
      rw [← eq_sub_of_add_eq (eq_sub_of_add_eq second),abs_mul,abs_of_pos hp]
    _ ≤ |k| + |f 0*(r*b)| + |2*d*(r*a)| :=
      (abs_sub _ _).trans (add_le_add (abs_sub _ _) le_rfl)
    _ ≤ D^2*(r*‖x‖) + 2*(D^2*(r*‖x‖)) + 2*(3*D)*(D*(r*‖x‖)) :=
      add_le_add (add_le_add hk last) cross
    _ = _ := by ring

end Orient.Vib.Mod
