import Orient.PerLim
import SunHu.EvoLift

open LJ LJ.Local MeasureTheory
namespace Orient.Period

theorem fundamental_window (p : Period) :
    ∃ d : SunHu.Evo.Period, d.W.carrier = p.domain ∧ d.area = p.area ∧ d.extend = p.lift := by
  let f : (ℤ × ℤ) →+ Plane :=
    { toFun := p.shift, map_zero' := p.shift_zero, map_add' := p.shift_add }
  obtain ⟨R, hR⟩ := p.bounded_domain.subset_closedBall 0
  let W : SunHu.Window := ⟨p.domain, p.measurable_domain, R, hR⟩
  have hvol : volume p.domain = ENNReal.ofReal p.area := by
    rw [p.domain_eq, (rotP p.angle).symm.measurePreserving.measure_preimage
      (measurableSet_fdom _).nullMeasurableSet, volume_fdom_eq p.pos]
    rfl
  have hpos : 0 < p.area := cv_pos p.pos
  have tile (x : Plane) : ∃! g : f.range, (g : Plane) + x ∈ p.domain := by
    have mem (v : ℤ × ℤ) : p.shift v + x ∈ p.domain ↔ v = -p.index x := by
      rw [add_comm, ← sub_neg_eq_add, ← p.shift_neg, p.mem_domain_iff, neg_eq_iff_eq_neg]
    refine ⟨f.rangeRestrict (-p.index x), (mem _).mpr rfl, ?_⟩
    rintro ⟨_, v, rfl⟩ hv
    exact Subtype.ext (congrArg p.shift ((mem v).mp hv))
  have fin (r : ℝ) : {g : f.range | ‖(g : Plane)‖ ≤ r}.Finite := by
    have h : {v | ‖p.shift v‖ ≤ r}.Finite := by
      simpa only [shift, LinearIsometryEquiv.norm_map, add_zero, mem_closedBall_zero_iff] using
        finite_lattice p.pos (A := Metric.closedBall 0 r) Metric.isBounded_closedBall 0
    apply (h.image f.rangeRestrict).subset
    rintro ⟨_, v, rfl⟩ hv
    exact ⟨v, hv, rfl⟩
  let d : SunHu.Evo.Period :=
    { Γ := f.range
      countable := (Set.countable_range f).to_subtype
      W := W
      vol := hvol.symm ▸ ENNReal.ofReal_pos.mpr hpos
      tile := tile
      finite := fin }
  refine ⟨d, rfl, ?_, ?_⟩
  · change volume.real p.domain = p.area
    rw [measureReal_def, hvol, ENNReal.toReal_ofReal hpos.le]
  · funext S
    apply Config.ext'
    ext z
    constructor
    · rintro ⟨x, hx, ⟨_, v, rfl⟩, e⟩
      exact Set.mem_iUnion₂.mpr ⟨x, (W.mem_points S x).mp hx, v, e⟩
    · intro hz
      obtain ⟨x, hx, v, e⟩ := Set.mem_iUnion₂.mp hz
      exact ⟨x, (W.mem_points S x).mpr hx, f.rangeRestrict v, e⟩

end Orient.Period
