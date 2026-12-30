import Orient.Evo.Low.Labelled

/-! No slack in `FreeEnergy` is required: moving the ideal pin on a grid
recovers the counting and conditioning factors. -/
noncomputable section
open MeasureTheory LJ LJ.Local Set Filter
open scoped Classical ENNReal
namespace Orient.Evo
open Concrete

/-- The portion of the §7 conditioning used for the periodic lower bound.
The energy comparison includes physical translations of the entire sample. -/
def CrystalEvent (r : Run) (j : ℕ) (p : Period) :=
  ∃ (E : Set (Field (r.a.M j))) (root : Index r j) (parent : Index r j → Index r j),
    (∀ i, ∃ k : ℕ, parent^[k] i = root) ∧
    r.ideal j ≤ 2 * ∫⁻ u, E.indicator (crystal r j) u ∧
    ∀ u ∈ E, r.complete j (r.spacing j) (r.a.M j) u ≠ ⊤ →
      (∀ i, ‖u i‖ < Real.sqrt r.a.β * (p.L/4)) ∧
      (∀ i, ‖u i-u (parent i)‖ ≤ Real.sqrt r.a.β * (r.a.η/3)) ∧
      ∀ x : Plane, ‖x‖ ≤ Real.sqrt r.a.β * (p.L/4) →
        let X := physical p (positions r.a.β p.angle (nominal r j p) (fun i => u i + x))
        separated p r.a.η X ∧ Real.exp (crystalLog r j u - 1) ≤ r.W j p X

private lemma recover {N M : ℕ} {C : ℝ} {s : ℝ≥0∞} {F : Field M → ℝ≥0∞}
    (b : PinBound N C) (h : s ≤ 2 * ∫⁻ u, F u) :
    s * (ENNReal.ofReal C * (M:ℝ≥0∞)^2) ≤
      ∫⁻ u, ∑ i : Grid (N*M), F (minus u (offset i)) := by
  have e : (2:ℝ≥0∞) * ENNReal.ofReal C ≤ (N:ℝ≥0∞)^2 := by
    have w := ENNReal.ofReal_le_ofReal b.2.1
    rw [ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 2),ENNReal.ofReal_pow (by positivity),
      ENNReal.ofReal_natCast] at w
    norm_num at w
    exact w
  refine (mul_le_mul_of_nonneg_right h (by positivity)).trans ?_
  apply le_trans _ (translation_mass (N*M) F)
  rw [Nat.cast_mul,mul_pow]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right e (by positivity)) (by positivity))
  exact le_of_eq (by ac_rfl)

variable {r : Run} {j : ℕ} {p : Period}

theorem mass_of_crystal {N : ℕ} {C : ℝ} (b : PinBound N C) (a : Numeric r.a) (c : r.a.Cold)
    (s : r.Spaced j) (f : FreeEnergy r j) (ref : r.reference j p)
    (l : 8*N*r.a.C ≤ Real.sqrt r.a.β) (ev : CrystalEvent r j p) : LabelledMass r j p := by
  obtain ⟨E,root,parent,reach,half,g⟩ := ev
  let M := r.a.M j
  let F := E.indicator (crystal r j)
  let G := fun u : Field M => ∑ i : Grid (N*M), F (minus u (offset i))
  have hr : 0 < r.a.R j := by
    by_contra! h
    have m : 0 < r.a.M j := Nat.zero_lt_of_lt root.1.isLt
    unfold Params.M at m
    omega
  have mass := recover b (f.2.2.2.1.trans half)
  refine ⟨G,ENNReal.ofReal C,root,parent,(ENNReal.ofReal_pos.mpr b.1).ne',
    ENNReal.ofReal_ne_top,reach,mass,fun u h => ?_⟩
  let X := physical p (positions r.a.β p.angle (nominal r j p) u)
  let A := ENNReal.ofReal (r.a.β^Fintype.card (Index r j))
  let w := fun i : Grid (N*M) => 3*Real.exp (-(pinEnergy (r.a.R j) (minus u (offset i))))
  have local_bound (i : Grid (N*M)) (hi : F (minus u (offset i)) ≠ 0) :
      separated p r.a.η X ∧
      (∀ k, ‖u k‖ < Real.sqrt r.a.β * (p.L/2)) ∧
      (∀ k, ‖u k-u (parent k)‖ ≤ Real.sqrt r.a.β * (r.a.η/3)) ∧
      A * F (minus u (offset i)) ≤ ENNReal.ofReal (w i) * ENNReal.ofReal (r.W j p X) := by
    let v := minus u (offset i)
    have mem : v ∈ E := by
      by_contra n
      exact hi (indicator_of_notMem n _)
    have fin : r.complete j (r.spacing j) M v ≠ ⊤ := by
      intro e
      apply hi
      change E.indicator (crystal r j) v = 0
      rw [indicator_of_mem mem]
      unfold M at e
      simp [crystal,e]
    obtain ⟨short,edge,agree⟩ := g v mem fin
    have d := radius_grid a s ref l i
    have q := agree (offset i) d
    dsimp only at q
    rw [show (fun k => v k + offset i) = u by funext k; exact sub_add_cancel _ _] at q
    refine ⟨q.1,fun k => ?_,fun k => ?_,?_⟩
    · have t := (norm_add_le (v k) (offset i)).trans_lt (add_lt_add_of_lt_of_le (short k) d)
      rw [show v k + offset i = u k from sub_add_cancel _ _] at t
      linarith
    · simpa only [v,minus,sub_sub_sub_cancel_right] using edge k
    · change A * E.indicator (crystal r j) v ≤ _
      rw [indicator_of_mem mem]
      exact pinned_weight c.1 v q.2
  obtain ⟨i,_,hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  obtain ⟨sep,short,edge,_⟩ := local_bound i hi
  refine ⟨sep,short,edge,?_⟩
  have sum : ∑ i, ENNReal.ofReal (w i) ≤ ENNReal.ofReal C := by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => show 0 ≤ w i by unfold w; positivity)]
    exact ENNReal.ofReal_le_ofReal (b.2.2 _ _ (pin_nonempty _ hr) u)
  refine le_trans ?_ (mul_le_mul_of_nonneg_right sum (by positivity))
  unfold G
  rw [Finset.mul_sum,Finset.sum_mul]
  refine Finset.sum_le_sum fun k _ => ?_
  by_cases e : F (minus u (offset k)) = 0
  · rw [e,mul_zero]; exact bot_le
  exact (local_bound k e).2.2.2

theorem partitionLower_of_event (h : BrascampLieb → Uniform D fun r _ =>
    ∀ j, r.Input j → r.Spaced j → Gates r j → FreeEnergy r j →
      ∀ p, r.reference j p → CrystalEvent r j p) : PartitionLower D := by
  intro bl w
  obtain ⟨N,C,b⟩ := pin_bound
  filter_upwards [partition_finite w,h bl w,grid_fits w N] with a z e l
  intro ha v c U hu j i s g f p hp
  exact lower_of_mass c.1 v.2.2.1 (z ha v c U hu j i s g p hp).2
    (mass_of_crystal b ha c s f hp l (e ha v c U hu j i s g f p hp))

end Orient.Evo
